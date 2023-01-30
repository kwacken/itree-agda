module Algebraic.Level where

open import Relation.Binary.PropositionalEquality as Eq using (_≡_)
open import Level renaming (suc to lsuc; _⊔_ to _⊔ℓ_)
open import Function
open import Data.Product
open import Data.Vec
open import Data.Unit
open import Data.Nat hiding (_⊔_)

data 𝕃 : Set where
  zeroℓ : 𝕃
  sucℓ  : 𝕃 → 𝕃

⟦_⟧ : 𝕃 → Level
⟦ zeroℓ ⟧  = 0ℓ
⟦ sucℓ ℓ ⟧ = lsuc ⟦ ℓ ⟧

_⊔_ : 𝕃 → 𝕃 → 𝕃
zeroℓ ⊔ ℓ₂ = ℓ₂
sucℓ ℓ₁ ⊔ ℓ₂ = sucℓ (ℓ₁ ⊔ ℓ₂)

𝕋 : (ℓ : 𝕃) → Set (lsuc ⟦ ℓ ⟧)
𝕋 ℓ = Set ⟦ ℓ ⟧

Levels = Vec 𝕃

⨆ : ∀ n → Levels n → 𝕃
⨆ ℕ.zero [] = zeroℓ
⨆ (suc n) (ℓ ∷ ℓs) = ℓ ⊔ ⨆ n ℓs

Sets : ∀ n (ls : Levels n) → Set (lsuc ⟦ ⨆ n ls ⟧)
Sets ℕ.zero [] = Lift _ ⊤
Sets (suc n) (ℓ ∷ ℓs) = Set ⟦ ℓ ⟧ × Sets n {!!}

--open import Function
-- The Set functor is:

-- on-obj : (ℓ : Level) → Set (suc ℓ)
-- on-obj ℓ = Set ℓ

-- on-morph : (f : Level → Level) → {ℓ : Level} → Set (suc ((f ℓ) ⊔ ℓ))
-- on-morph f {ℓ} = Set ℓ → Set (f ℓ)

-- infix 4 _≤_
-- data _≤_ (ℓ : Level) : (ℓ′ : Level) → Set (suc (suc ℓ)) where
--   z≤z : ℓ ≤ ℓ
--   z≤s : ℓ ≤ (suc ℓ)
--   s≤s : ∀ {ℓ′} → ℓ ≤ ℓ′ → ℓ ≤ suc ℓ′

-- data _≈ℓ_ {ℓ} (A : Set ℓ): ∀ {ℓ′} → Set ℓ′ → Set (suc ℓ) where
--   instance same : ∀ {B : Set ℓ} → A ≈ℓ B

-- subsumption : ∀ {ℓ₁ ℓ₂ : Level}
--            → (lte : ℓ₁ ≤ ℓ₂)
--            → Set ℓ₁
--            → Set ℓ₂
-- subsumption z≤z B       = B
-- subsumption z≤s B       = Lift _ B
-- subsumption (s≤s lte) B = Lift _ (subsumption lte B)


-- lift-lemma : ∀ {ℓ₁ ℓ₂ : Level}
--           → (lte : ℓ₁ ≤ ℓ₂)
--           → (B : Set ℓ₁)
--           → (A : Set ℓ₂)
--           → A ≈ℓ (subsumption lte B)
-- lift-lemma z≤z _ _ = same
-- lift-lemma z≤s _ _ = same
-- lift-lemma (s≤s _) _ _ = same

-- record SetFunctor : Setω where
--   field
--     obj : (ℓ : Level) → Set ℓ
--     mor : ∀ {ℓ₁ ℓ₂ : Level}
--        → ℓ₁ ≤ ℓ₂
--        → (Set ℓ₁ → Set ℓ₂)

-- record Type : Setω where
--   field
--     ℓ : Level
--     A : Set ℓ

-- record Function : Setω where
--   field
--     ℓ₁ ℓ₂ : Level
--     morph : ℓ₁ ≤ ℓ₂
--     F : Set ℓ₁ → Set ℓ₂

-- record LevelEndofunctor : Setω where
--   field
--     f   : Level → Level
--     mono : ∀ {ℓ₁ ℓ₂} → ℓ₁ ≤ ℓ₂ → f ℓ₁ ≤ f ℓ₂
--     homo : ∀ {ℓ₁ ℓ₂} →  f ℓ₁ ⊔ f ℓ₂ ≡ f (ℓ₁ ⊔ ℓ₂)

-- -- A "functor" is a natural transformation between:
-- --   The Set functor     (Level → Set)   Set
-- -- and
-- --   A level endofunctor (Level → Level) f
-- --   composed with Set   (Level → Set)   Set ∘ f
-- record Functor : Setω where
--   field
--     endo : LevelEndofunctor
--     η    : ∀ {ℓ} → Set ℓ → Set (LevelEndofunctor.f endo ℓ)
--     -- fact : ∀ {ℓ₁ ℓ₂ : Level}
--     --      → (lte : ℓ₁ ≤ ℓ₂)
--     --      → ∀ (A : Set ℓ₁)
--     --      → Set {!!} Lift (η A) ≈ η (Lift A)

-- -- idFunctor : Functor
-- -- LevelEndofunctor.f (Functor.endo idFunctor) = λ x → x
-- -- LevelEndofunctor.max (Functor.endo idFunctor) = λ ℓ₁ ℓ₂ → Eq.refl
-- -- Functor.η idFunctor = λ z → z

-- -- setFunctor : ∀ (f : Level → Level) → Functor
-- -- LevelEndofunctor.f (Functor.endo (setFunctor f)) = f
-- -- LevelEndofunctor.max (Functor.endo (setFunctor f)) = {!!}
-- -- Functor.η (setFunctor f) = λ { A → {!Lift (f (levelOf A)) A!} }

-- asType : ∀ {ℓ} → Set ℓ → Type
-- asType {ℓ} A = record { ℓ = ℓ ; A = A }

-- data ⊤ {ℓ} : Set ℓ where
--   tt : ⊤

-- fromLevel : Level → Type
-- fromLevel ℓ = record { ℓ = ℓ ; A = ⊤ }

-- infix 4 _≣_
-- data _≣_ {A : Setω} (x : A) : A → Setω where
--   instance refl : x ≣ x

-- preserves : ∀ {ℓ} (F : Type → Type) → (A : Set ℓ) → F (asType A) ≣ F (record { ℓ = ℓ ; A = A })
-- preserves _ _ = refl

-- ugh : (F : Type → Type) → Level → Level
-- ugh F ℓ = Type.ℓ (F (fromLevel ℓ))

-- lemma : ∀ {ℓ} (A : Set ℓ) → Type.A (fromLevel ℓ) ≈ℓ Type.A (asType A)
-- lemma A = same

-- lemma' : ∀ (F : Type → Type) (T : Type) → Type.A (F T) ≈ℓ Type.A (F T)
-- lemma' F T = same

-- data _≡ω_ {A : Setω} (x : A) : A → Setω where
--   refl : x ≡ω x

-- cong : ∀ {a b} {A : Set a} {B : Set b} (f : A → B)
--       → ∀ {x y} → x ≡ y → f x ≡ f y
-- cong f Eq.refl = Eq.refl

-- cong↑ω : ∀ {a} {A : Set a} {B : Setω} (f : A → B)
--       → ∀ {x y} → x ≡ y → f x ≡ω f y
-- cong↑ω f Eq.refl = refl

-- cong↓ω : ∀ {b} {A : Setω} {B : Set b} (f : A → B)
--       → ∀ {x y} → x ≡ω y → f x ≡ f y
-- cong↓ω f refl = Eq.refl

-- congω : ∀ {A B : Setω} (f : A → B)
--     → ∀ {x y} → x ≡ω y → f x ≡ω f y
-- congω F refl = refl

-- _≡ℓ_ : Type → Type → Set
-- a ≡ℓ b = (Type.ℓ a) ≡ (Type.ℓ b)

-- f (record { ℓ = Type.ℓ y ; A = A }) ≡ℓ f y

-- FUCK : ∀ (f : Type → Type) → ∀ {x y} → x ≡ℓ y → f x ≡ℓ f y
-- FUCK f {record { ℓ = .(Type.ℓ _) ; A = A }} Eq.refl = let z = cong↓ω (λ x → Type.ℓ (f x)) in {!!}

-- lemma'' : ∀ (F : Type → Type) (T : Type) → Type.ℓ (F (fromLevel (Type.ℓ T))) ≡ Type.ℓ (F T)
-- lemma'' F T = {!!}
--   where
--     proof : (F (fromLevel (Type.ℓ T))) ≡ω (F T)
--     proof = congω F {!!}

-- -- ⊤ @ Type.ℓ (F (fromLevel ℓ))
-- --

-- idk : ∀ ℓ → (F : Type → Type)
--    → (A : Set (Type.ℓ (F (fromLevel ℓ))))
--    → (B : Set ℓ)
--    → A ≈ℓ Type.A (F (asType B))
-- idk ℓ F A B = {!!}


-- Type→Type⇒Functor : (Type → Type) → Functor
-- LevelEndofunctor.f (Functor.endo (Type→Type⇒Functor F)) = λ ℓ → Type.ℓ (F (fromLevel ℓ))
-- LevelEndofunctor.mono (Functor.endo (Type→Type⇒Functor F)) = {!!}
-- LevelEndofunctor.homo (Functor.endo (Type→Type⇒Functor F)) = {!!}
-- Functor.η (Type→Type⇒Functor F) = λ A → {!!}

-- -- Functor⇒Type→Type : Functor → (Type → Type)
-- -- Type.ℓ (Functor⇒Type→Type F record { ℓ = ℓ ; A = A }) = Functor.f F ℓ
-- -- Type.A (Functor⇒Type→Type F record { ℓ = ℓ ; A = A }) = Functor.F F A

-- data Nat₀ : on-obj 0ℓ where
--   Z₀ : Nat₀
--   S₀ : Nat₀ → Nat₀

-- data Nat₁ : Set (suc 0ℓ) where
--   Z₁ : Nat₁
--   S₁ : Nat₁ → Nat₁


-- nat0Type : Type
-- Type.ℓ nat0Type = 0ℓ
-- Type.A nat0Type = Nat₀

-- nat1Type : Type
-- Type.ℓ nat1Type = suc 0ℓ
-- Type.A nat1Type = Nat₁



-- --bijection from (i : Level) → Set
-- --FUNCTOR
-- --(Set : Level → Type)
-- --(Set : (Level → Level) → (Type → Type))
-- --Set is a functor


