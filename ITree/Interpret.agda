{-# OPTIONS --sized-types #-}

open import Effect

module ITree.Interpret where

open import ITree.Base

open import Size
open import Level
open import Relation.Binary
open import Codata.Sized.Thunk
open import Function hiding (force)
open import Relation.Binary.PropositionalEquality as Eq using (_≡_)

open import Algebraic.Core
open import Algebraic.Monad
open import Algebraic.Iterable

--open import ITree.Bisimulation E
--open import ITree.Bisimulation.Properties E

open import Data.Sum
open import Codata.Sized.Thunk

interpret : ∀ {c} {E : Signature c}
         → ∀ {e} {M : Πℓ e} → ⦃ iter : RawIterable M ⦄
         → (E ↝ M)
         → (ITree ∞ E ↝ M)
interpret handler = iterate λ
  { (Pure v)    → break v
  ; (Step next) → continue (next .force)
  ; (Bind e k)  → handler e >>= continue ∘ k
  }
  where open RawIterable {{...}}
        open RawMonad    {{...}}
