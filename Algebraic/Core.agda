{-# OPTIONS --safe #-}

module Algebraic.Core where

open import Level

LFun = Level → Level

Πℓ : LFun → Setω
Πℓ f = ∀ {ℓ} → Set ℓ → Set (f ℓ)

infix 2 Πℓ-syntax

Πℓ-syntax : LFun → Setω
Πℓ-syntax = Πℓ

syntax Πℓ-syntax (λ x → ℓ) = Π⟨ x ⟩ ↠ ℓ

infixr 1 _↝_

_↝_ : ∀ {e f} → Πℓ e → Πℓ f → Setω
E ↝ F = ∀ {x} {X : Set x} → E X → F X


