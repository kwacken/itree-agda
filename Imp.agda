{-# OPTIONS --sized-types #-}

module Imp where

open import Data.String
open import Data.Unit hiding (_≟_)
open import Level
open import Size
open import Function hiding (force)
open import Data.Nat  hiding (_≟_)
open import Data.Bool  hiding (_≟_)
open import Data.Sum
open import Relation.Nullary

open import Effect
open import ITree.Base

open import Algebraic.Monad
open import Algebraic.Iterable

open RawIterable {{...}} hiding (rawMonad)
open RawMonad {{...}}

private
  variable
    i : Size

record Value : Set where
  constructor V
  field
    num : ℕ

infix 99 `_

data Expr : Set where
  `_   : String → Expr
  Lit  : Value  → Expr
  _`+_ : (e₁ e₂ : Expr) → Expr
  _`-_ : (e₁ e₂ : Expr) → Expr
  _`*_ : (e₁ e₂ : Expr) → Expr

infixr 0 _⇒_
infixr 1 `while_then_
infixr 2 `if_then_else_
infix  5 _≔_

data Stmt : Set where
  _≔_  : String → Expr → Stmt
  _⇒_ : Stmt → Stmt → Stmt
  `if_then_else_ : Expr → Stmt → Stmt → Stmt
  `while_then_     : Expr → Stmt → Stmt
  `skip : Stmt

data ImpState : Signature 0ℓ where
  GetVar : String → ImpState Value
  SetVar : String → Value → ImpState ⊤


module _ where

  denote-expr : Expr → ITree i ImpState Value
  denote-expr (` x)      = trigger (GetVar x)
  denote-expr (Lit x)    = return x
  denote-expr (e₁ `+ e₂) = do
                    V l ← denote-expr e₁
                    V r ← denote-expr e₂
                    return $ V (l + r)
  denote-expr (e₁ `- e₂) = do
                    V l ← denote-expr e₁
                    V r ← denote-expr e₂
                    return $ V (l ∸ r)
  denote-expr (e₁ `* e₂) = do
                    V l ← denote-expr e₁
                    V r ← denote-expr e₂
                    return $ V (l * r)


  is-true : Value → Bool
  is-true (V zero) = false
  is-true (V (suc _)) = true

  while : (step : ITree i ImpState (⊤ ⊎ ⊤)) → ITree i ImpState ⊤
  while step = iterate (const step) tt

  denote-stmt : Stmt → ITree i ImpState ⊤
  denote-stmt (s₁ ⇒ s₂)              = denote-stmt s₁ >> denote-stmt s₂
  denote-stmt `skip                   = return tt
  denote-stmt (x ≔ e)                 = denote-expr e >>= trigger ∘ SetVar x
  denote-stmt (`if x then s₁ else s₂) = do
                                   c ← denote-expr x
                                   if is-true c
                                     then denote-stmt s₁
                                     else denote-stmt s₂
  denote-stmt (`while x then s)       = while do
                                          c ← denote-expr x
                                          if is-true c
                                            then (denote-stmt s >> continue tt)
                                            else break tt

open import Data.String.Properties renaming (≈-decSetoid to VarSetoid)
open import Effect.Map
open import Algebraic.Core

MapEvent = MapE VarSetoid Value

module _ where
  open import Data.Maybe hiding (_>>=_)

  lookup-def : String → Value → ITree i MapEvent Value
  lookup-def k v = (trigger (Lookup k)) >>= λ
                 { (just x) → return x
                 ; nothing  → return v
                 }

  h-imp-state : ImpState ↝ ITree i MapEvent
  h-imp-state (GetVar v)   = lookup-def v (V 0)
  h-imp-state (SetVar v x) = trigger (Insert v x)

open import Data.Maybe using (Maybe; just; nothing)

Env = String → Maybe Value

update : String → Maybe Value → Env → Env
update k mv env k′ = if does (k′ ≟ k) then mv else env k′

open import Algebraic.State

open import ITree.Interpret
open import Data.Product

handle-map : MapEvent ↝ StateT Env (ITree ∞ (λ _ → ⊤))
runStateT (handle-map (Insert k v)) env = Pure (tt , update k (just v) env)
runStateT (handle-map (Lookup k))   env = Pure (env k , env)
runStateT (handle-map (Remove k))   env = Pure (tt , update k nothing env)

interp-map : ITree ∞ MapEvent ↝ StateT Env (ITree ∞ (const ⊤))
interp-map = interpret handle-map

interp-imp : ITree ∞ ImpState ↝ StateT Env (ITree ∞ (const ⊤))
interp-imp = interp-map ∘ interpret h-imp-state

`fact : Value → Stmt
`fact n = "input"  ≔ Lit n
       ⇒ "output" ≔ Lit (V 1)
       ⇒ `while ` "input" then (
            "output" ≔ ` "output" `* ` "input"
         ⇒ "input" ≔ ` "input" `- Lit (V 1))
