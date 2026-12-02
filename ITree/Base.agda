{-# OPTIONS --sized-types  #-}

open import Effect

module ITree.Base where

open import Level
open import Size
open import Codata.Sized.Thunk
open import Function hiding (force)
open import Data.Sum

open import Algebraic.Core
open import Algebraic.Monad
open import Algebraic.Iterable

private
  variable
    a b c  : Level
    A : Set a
    B : Set b
    C : Set c

--------------------------------------------------------------------------------
-- ITree
--------------------------------------------------------------------------------

data ITreeS {e} (E : Signature e) {r} (R : Set r) (i : Size) : Set (r ⊔ suc e) where
  Pure : (v : R) → ITreeS E R i
  Step : (next : Thunk (ITreeS E R) i) → ITreeS E R i
  -- TODO Need to generalize the level of this constructor somehow
  Bind : {A : Set e} (e : E A) → (k : A → ITreeS E R i) → ITreeS E R i

ITree : ∀ (i : Size) {e} (E : Signature e) → Πℓ (_⊔ suc e)
ITree i E R = ITreeS E R i

-- KTree : Set a → Set b → Size → Set _
-- KTree A B i = A → ITree B i

--------------------------------------------------------------------------------
-- Monadic operations
--------------------------------------------------------------------------------

module _ {e} {E : Signature e} where

  trigger : ∀ {i} {A : Set e} → E A → ITree i E A
  trigger e = Bind e Pure

  instance
    rawMonad : ∀ {i} → RawMonad (ITree i E)
    rawMonad {i} = record
      { return = return
      ; _=<<_  = _=<<_
      }
      where
        return : ∀ {i} → A → ITree i E A
        return = Pure

        _=<<_ : ∀ {i} → (A → ITree i E B) → ITree i E A → ITree i E B
        k =<< Pure x    = k x
        k =<< Step next = Step λ where .force → k =<< force next
        k =<< Bind e k′ = Bind e $ (k =<<_) ∘ k′

    rawIterable : ∀ {i} → RawIterable (ITree i E)
    RawIterable.iterate (rawIterable {i}) = iterate i
      where
        open RawMonad {{...}}
        iterate : ∀ i → (A → ITree i E (A ⊎ B)) → A → ITree i E B
        iterate i body a = [ (λ x → Step λ where .force {j} → iterate j body x) , return ]′ =<< body a
