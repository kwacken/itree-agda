{-# OPTIONS --safe #-}

module Algebraic.Functor where

open import Relation.Binary.PropositionalEquality as Eq using (_≡_)
open import Level
open import Function hiding (Morphism)

open import Algebraic.Core

private
  variable
    a b : Level
    A : Set a
    B : Set b

record RawFunctor {e : LFun} (F : Πℓ e) : Setω where
  infixl 4 _<$>_ _<$_
  infixl 1 _<&>_

  field
    _<$>_ : (A → B) → F A → F B

  _<$_ : A → F B → F A
  x <$ y = const x <$> y

  _<&>_ : F A → (A → B) → F B
  _<&>_ = flip _<$>_

idF : RawFunctor id
idF = record { _<$>_ = _$_ }

record Morphism {e₁ e₂ : LFun} {F₁ : Πℓ e₁} {F₂ : Πℓ e₂}
                (fun₁ : RawFunctor F₁)
                (fun₂ : RawFunctor F₂) : Setω where
  open RawFunctor
  field
    op     : F₁ A → F₂ A
    op-<$> : (f : A → B) (a : F₁ A) →
             op (fun₁ ._<$>_ f a) ≡ fun₂ ._<$>_ f (op a)

-- record IsFunctor {e : LFun} {F : Πℓ e} (RF : RawFunctor F) : Setω where
--   open RawFunctor F
--   field
--     id-pres : ∀ x → id <$> x ≈ id x
