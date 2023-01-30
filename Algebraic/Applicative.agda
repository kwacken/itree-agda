{-# OPTIONS --safe #-}

module Algebraic.Applicative where

open import Relation.Binary.PropositionalEquality as Eq using (_≡_)
open import Level
open import Function hiding (Morphism)
open import Data.Product hiding (zip)

open import Algebraic.Core
open import Algebraic.Functor

private
  variable
    a b c : Level
    A : Set a
    B : Set b
    C : Set c

record RawApplicative {e : LFun} (F : Πℓ e) : Setω where
  infixl 4 _⊛_ _<⊛_ _⊛>_
  infix  4 _⊗_

  field
    pure : A → F A
    _⊛_  : F (A → B) → F A → F B

  instance
    rawFunctor : RawFunctor F
    rawFunctor = record { _<$>_ = λ g x → pure g ⊛ x }

  open RawFunctor rawFunctor

  _<⊛_ : F A → F B → F A
  x <⊛ y = const <$> x ⊛ y

  _⊛>_ : F A → F B → F B
  x ⊛> y = constᵣ <$> x ⊛ y

  _⊗_ : F A → F B → F (A × B)
  x ⊗ y = (_,_) <$> x ⊛ y

  zipWith : (A → B → C) → F A → F B → F C
  zipWith f x y = f <$> x ⊛ y

  zip : F A → F B → F (A × B)
  zip = zipWith _,_
