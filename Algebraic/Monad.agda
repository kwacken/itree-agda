{-# OPTIONS --safe #-}

module Algebraic.Monad where

open import Relation.Binary.PropositionalEquality as Eq using (_≡_)
open import Level
open import Function hiding (Morphism)

open import Algebraic.Core
open import Algebraic.Applicative

private
  variable
    a b c : Level
    A : Set a
    B : Set b
    C : Set c

record RawMonad {e : LFun} (M : Πℓ e) : Setω where
  infixl 1 _>>=_ _>>_ _>=>_
  infixr 1 _=<<_ _<=<_

  field
    return : A → M A
    _=<<_  : (A → M B) → M A → M B

  instance
    rawApplicative : RawApplicative M
    rawApplicative = record
      { pure = return
      ; _⊛_ = λ mf ma → (λ f → return ∘ f =<< ma) =<< mf
      }

  _>>=_ : M A → (A → M B) → M B
  m >>= k = k =<< m

  _>>_ : M A → M B → M B
  m₁ >> m₂ = m₁ >>= const m₂

  _>=>_ : (A → M B) → (B → M C) → (A → M C)
  f >=> g = (g =<<_) ∘ f

  _<=<_ : (B → M C) → (A → M B) → (A → M C)
  g <=< f = f >=> g

  pure : (A → B) → (A → M B)
  pure = return ∘_

  join : M (M A) → M A
  join = _>>= id
