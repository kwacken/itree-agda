open import Relation.Binary

module Effect.Map {c ℓ v} (K : DecSetoid c ℓ) (V : Set v) where

open import Level
open import Data.Maybe
open import Data.Unit

open import Effect
open import Algebraic.State

open DecSetoid K

data MapE : Signature (c ⊔ v) where
  Insert : Carrier → V → MapE ⊤
  Lookup : Carrier → MapE (Maybe V)
  Remove : Carrier → MapE ⊤


-- ∀ {E} → ⦃ MapE -< E ⦄ : Carrier → V → itree E unit = embed Insert


