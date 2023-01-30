module Algebraic.State where

open import Data.Sum
open import Data.Product hiding (map)
open import Level
open import Function

open import Algebraic.Core
open import Algebraic.Monad
open import Algebraic.Iterable

record RawStateT {s} (S : Set s)
                 {e} (M : Πℓ  e)
                 {a} (A : Set a): Set (s ⊔ e (s ⊔ a)) where
  field
    runStateT : S → M (A × S)

open RawStateT public

StateT : ∀ {s} (S : Set s) {e} (M : Πℓ e)
      → Π⟨ a ⟩ ↠ s ⊔ e (s ⊔ a)
StateT = RawStateT

State : ∀ {s} (S : Set s) → Πℓ (_⊔_ s)
State S = StateT S λ x → x

module _ {s} {S : Set s} where
  open RawIterable {{...}} hiding (rawMonad)
  open RawMonad {{...}}

  instance
    rawMonad : ∀ {e} → {M : Πℓ e} → ⦃ RawMonad M ⦄
             → RawMonad (StateT S M)
    runStateT (RawMonad.return rawMonad a) s = return (a , s)
    runStateT ((rawMonad RawMonad.=<< k) m) s = do
                                     (a , s′) ← runStateT m s
                                     runStateT (k a) s′

    rawIterable : ∀ {e} → {M : Πℓ e} → ⦃ RawIterable M ⦄
                → RawIterable (StateT S M)
    runStateT (RawIterable.iterate rawIterable step a) s =
      for a , s each uncurry λ a s → do
        (c , s′) ← runStateT (step a) s
        case c (continue ∘ (_, s′)) (break ∘ (_, s′))

