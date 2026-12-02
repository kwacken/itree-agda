{-# OPTIONS --sized-types  #-}

module ITree.Bisimulation where

open import Level
open import Size
open import Codata.Sized.Thunk
open import Function hiding (force)
open import Relation.Binary
open import Relation.Binary.PropositionalEquality as Eq using (_≡_)

open import ITree.Base
open import Effect

private
  variable
    i     : Size
    a b c : Level
    A     : Set a
    B     : Set b
    C     : Set c

--------------------------------------------------------------------------------
-- Strong

module _ {e} (E : Signature e) where
  data Strong {a b r} {A : Set a} {B : Set b} (R : REL A B r) i : REL (ITree ∞ E A) (ITree ∞ E B) (a ⊔ b ⊔ suc e ⊔ r) where
    ≅-pure : ∀ {a b}
          → (r : R a b)
          → Strong R i (Pure a) (Pure b)
    ≅-step : ∀ {t₁ t₂}
          → (r : Thunk^R (Strong R) i t₁ t₂)
          → Strong R i (Step t₁) (Step t₂)
    ≅-bind : (e : E C)
          → (k₁ : C → ITree ∞ E A) (k₂ : C → ITree ∞ E B)
          → (r : ∀ v → Thunk^R (Strong R) i (λ where .force → k₁ v) (λ where .force → k₂ v))
          → Strong R i (Bind e k₁) (Bind e k₂)


  data Weak {a b r} {A : Set a} {B : Set b} (R : REL A B r) i : REL (ITree ∞ E A) (ITree ∞ E B) (a ⊔ b ⊔ suc e ⊔ r) where
    ≈-pure  : ∀ {a b} → (r : R a b) → Weak R i (Pure a) (Pure b)
    ≈-step  : ∀ {t₁  t₂} → (r : Thunk^R (Weak R) i t₁ t₂) → Weak R i (Step t₁) (Step t₂)
    ≈-stepₗ : ∀ {t₁ ot₂} → (r : Weak R i (force t₁) ot₂)  → Weak R i (Step t₁)      ot₂
    ≈-stepᵣ : ∀ {ot₁ t₂} → (r : Weak R i ot₁ (force t₂))  → Weak R i      ot₁  (Step t₂)
    ≈-bind  : ∀ (e : E C) → (k₁ : C → ITree ∞ E A) (k₂ : C → ITree ∞ E B)
            → (r : ∀ v → Thunk^R (Weak R) i (record { force = k₁ v }) (record { force = k₂ v }))
            → Weak R i (Bind e k₁) (Bind e k₂)

module _ {e} {E : Signature e} where
  infix 4 _⊢_≅[_]_ _≅[_]_
  infix 4 _⊢_≅_ _≅_

  infix 4 _⊢_≈[_]_ _≈[_]_
  infix 4 _⊢_≈_ _≈_

  _⊢_≅[_]_ : ∀ {r} → Size → ITree ∞ E A → REL A B r → ITree ∞ E B → Set _
  i ⊢ x ≅[ R ] y = Strong E R i x y

  _≅[_]_ : ∀ {i : Size} {r} → ITree ∞ E A → REL A B r → ITree ∞ E B → Set _
  _≅[_]_ {i = i} x R y = Strong E R i x y

  _⊢_≅_ : ∀ Size → Rel (ITree ∞ E A) _
  _⊢_≅_ i = Strong E _≡_ i

  _≅_ : ∀ {i : Size} → Rel (ITree ∞ E A) _
  _≅_ {i = i} = Strong E _≡_ i

  _⊢_≈[_]_ : ∀ {r} → Size → ITree ∞ E A → REL A B r → ITree ∞ E B → Set _
  i ⊢ x ≈[ R ] y = Weak E R i x y

  _≈[_]_ : ∀ {r} {i : Size} → ITree ∞ E A → REL A B r → ITree ∞ E B → Set _
  _≈[_]_ {i = i} x R y = Weak E R i x y

  _⊢_≈_ : Size → Rel (ITree ∞ E A) _
  _⊢_≈_ i = Weak E _≡_ i

  _≈_ : {i : Size} → Rel (ITree ∞ E A) _
  _≈_ {i = i} = Weak E _≡_ i

  -- _⊢_≈̂_ : (i : Size) → KTree A B ∞ → KTree A B ∞ → Set _
  -- _⊢_≈̂_ i t₁ t₂ = ∀ a → i ⊢ t₁ a ≈ t₂ a

  -- _≈̂_ : ∀ {i : Size} → KTree A B ∞ → KTree A B ∞ → Set _
  -- _≈̂_ {i = i} t₁ t₂ = ∀ a → i ⊢ t₁ a ≈ t₂ a

  -- _⊢_≅̂_ : Size → KTree A B ∞ → KTree A B ∞ → Set _
  -- _⊢_≅̂_ i t₁ t₂ = ∀ a → i ⊢ t₁ a ≅ t₂ a

  -- _≅̂_ : ∀ {i : Size} → KTree A B ∞ → KTree A B ∞ → Set _
  -- _≅̂_ {i = i} t₁ t₂ = ∀ a → i ⊢ t₁ a ≅ t₂ a
