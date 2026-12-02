{-# OPTIONS --sized-types  #-}

module ITree.Bisimulation.Properties where

open import Level
open import Size
open import Codata.Sized.Thunk
open import Function hiding (force)
open import Relation.Binary
open import Relation.Binary.PropositionalEquality as Eq using (_≡_)


open import ITree
open import ITree.Bisimulation
open import Effect

private
  variable
    a b c : Level
    A     : Set a
    B     : Set b
    C     : Set c

--------------------------------------------------------------------------------
-- Relation Properties

module _ {e} {E : Signature e} where
  Strong⇒Weak : ∀ {i} {p q} {P : REL A B p} {Q : REL A B q}
              → P ⇒ Q
              → Strong E P i ⇒ Weak E Q i
  Strong⇒Weak H (≅-pure r)         = ≈-pure (H r)
  Strong⇒Weak H (≅-step r)         = ≈-step λ where .force → Strong⇒Weak H (force r)
  Strong⇒Weak H (≅-bind e k₁ k₂ r) = ≈-bind e k₁ k₂ (λ v → λ where .force → Strong⇒Weak H $ force (r v))

  Strong-mono : ∀ {i} {p q} {P : REL A B p} {Q : REL A B q}
             → P ⇒ Q
             → Strong E P i ⇒ Strong E Q i
  Strong-mono H (≅-pure r)         = ≅-pure (H r)
  Strong-mono H (≅-step r)         = ≅-step λ where .force → Strong-mono H (force r)
  Strong-mono H (≅-bind e k₁ k₂ r) = ≅-bind e k₁ k₂ (λ v → λ where .force → Strong-mono H $ force (r v))

  Weak-mono : ∀ {i} {p q} {P : REL A B p} {Q : REL A B q}
           → P ⇒ Q
           → Weak E P i ⇒ Weak E Q i
  Weak-mono H (≈-pure r)         = ≈-pure (H r)
  Weak-mono H (≈-step r)         = ≈-step (λ where .force → Weak-mono H (force r))
  Weak-mono H (≈-stepₗ t)        = ≈-stepₗ (Weak-mono H t)
  Weak-mono H (≈-stepᵣ t)        = ≈-stepᵣ (Weak-mono H t)
  Weak-mono H (≈-bind e k₁ k₂ r) = ≈-bind e k₁ k₂ λ v → λ where .force → Weak-mono H $ force (r v)

--------------------------------------------------------------------------------
-- Strong

  module _ {r} {R : Rel A r} where
    ≅-refl : ∀ {i} → Reflexive R → Reflexive (Strong E R i)
    ≅-refl refl^R {Pure x}   = ≅-pure refl^R
    ≅-refl refl^R {Step x}   = ≅-step (λ where .force → ≅-refl refl^R)
    ≅-refl refl^R {Bind e k} = ≅-bind e k k (λ v → λ where .force → ≅-refl refl^R)

  module _ {p q} {P : REL A B p} {Q : REL B A q} where
    ≅-sym : ∀ {i} → Sym P Q → Sym (Strong E P i) (Strong E Q i)
    ≅-sym sym^PQ (≅-pure rel) = ≅-pure (sym^PQ rel)
    ≅-sym sym^PQ (≅-step rel) = ≅-step (λ where .force → ≅-sym sym^PQ (force rel))
    ≅-sym sym^PQ (≅-bind e k₁ k₂ rel) =
      ≅-bind e k₂ k₁ λ v → λ where .force → ≅-sym sym^PQ (force (rel v))

  module _ {p q r} {P : REL A B p} {Q : REL B C q} {R : REL A C r} where
    ≅-trans : ∀ {i} → Trans P Q R → Trans (Strong E P i) (Strong E Q i) (Strong E R i)
    ≅-trans trans^PQR (≅-pure rel) (≅-pure rel′) = ≅-pure (trans^PQR rel rel′)
    ≅-trans trans^PQR (≅-step rel) (≅-step rel′) =
      ≅-step (λ where .force → ≅-trans trans^PQR (force rel) (force rel′))
    ≅-trans trans^PQR (≅-bind e k₁ k₂ rel) (≅-bind .e .k₂ k₃ rel₁) =
      ≅-bind e k₁ k₃ λ v →
        λ where .force → ≅-trans trans^PQR (force (rel v)) (force (rel₁ v))


  module _ {r} {R : Rel A r} where
    ≅-isEquivalence : ∀ {i} → IsEquivalence R → IsEquivalence (Strong E R i)
    ≅-isEquivalence equiv^R = record
      { refl  = ≅-refl  (IsEquivalence.refl  equiv^R)
      ; sym   = ≅-sym   (IsEquivalence.sym   equiv^R)
      ; trans = ≅-trans (IsEquivalence.trans equiv^R)
      }

--------------------------------------------------------------------------------
-- Weak

  module _ {r} {R : Rel A r} where
    ≈-refl : ∀ {i} → Reflexive R → Reflexive (Weak E R i)
    ≈-refl refl^R {Pure x}   = ≈-pure refl^R
    ≈-refl refl^R {Step x}   = ≈-step (λ where .force → ≈-refl refl^R)
    ≈-refl refl^R {Bind e k} = ≈-bind e k k (λ v → λ where .force → ≈-refl refl^R)

  module _ {p q} {P : REL A B p} {Q : REL B A q} where
    ≈-sym : ∀ {i} → Sym P Q → Sym (Weak E P i) (Weak E Q i)
    ≈-sym sym^PQ (≈-pure r) = ≈-pure (sym^PQ r)
    ≈-sym sym^PQ (≈-step r) = ≈-step (λ where .force → ≈-sym sym^PQ (force r))
    ≈-sym sym^PQ (≈-stepₗ x) = ≈-stepᵣ (≈-sym sym^PQ x)
    ≈-sym sym^PQ (≈-stepᵣ x) = ≈-stepₗ (≈-sym sym^PQ x)
    ≈-sym sym^PQ (≈-bind e k₁ k₂ r) =
     ≈-bind e k₂ k₁ λ v → λ where .force → ≈-sym sym^PQ (force (r v))

  ≈-step-idem : ∀ {i} → (t : ITree ∞ E A) → i ⊢ Step (λ where .force → t) ≈ t
  ≈-step-idem t = ≈-stepₗ (≈-refl Eq.refl)

  open import Algebraic.Monad
  open RawMonad {{...}}

  ≈-step-comm : ∀ {i} {a} {A : Set a} {b} {B : Set b}
             → (t : ITree ∞ E A) (k : A → ITree ∞ E B)
             → i ⊢ Step (λ where .force → t) >>= k ≈ Step (λ where .force → t >>= k)
  ≈-step-comm t k = ≈-step λ where .force → ≈-refl Eq.refl

  ≈-bind-comm : ∀ {i} {e : E A} {b} {B : Set b} {c} {C : Set c}
             → (k : A → ITree ∞ E B) (k′ : B → ITree ∞ E C)
             → i ⊢ Bind e k >>= k′ ≈ Bind e λ y → k y >>= k′
  ≈-bind-comm {e = e} k k′ = ≈-bind e (k >=> k′) (k >=> k′)
                                   λ v → λ where .force → ≈-refl Eq.refl

module _ {a b} (S : Setoid a b) where
  ≅-setoid : ∀ {e} → Signature e → Size → Setoid _ _
  ≅-setoid E i = record
    { Carrier = ITree ∞ E (Setoid.Carrier S)
    ; _≈_ = Strong E (Setoid._≈_ S) i
    ; isEquivalence = ≅-isEquivalence {i = i} (Setoid.isEquivalence S)
    }

module ≅-Reasoning {a} {A : Set a} {e} {E : Signature e} {i} where
  open IsEquivalence (≅-isEquivalence {E = E} {A = A} Eq.isEquivalence) public
  open import Relation.Binary.Reasoning.Setoid (≅-setoid (Eq.setoid A) E i) public
