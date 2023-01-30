{-# OPTIONS --safe #-}

module Algebraic.Iterable where

open import Relation.Binary.PropositionalEquality as Eq using (_≡_)
open import Level
open import Function hiding (Morphism)
open import Data.Sum

open import Algebraic.Core
open import Algebraic.Monad

private
  variable
    a b c : Level
    A : Set a
    B : Set b
    C : Set c

record RawIterable {e : LFun} (M : Πℓ e) : Setω where
  field
    iterate  : (A → M (A ⊎ B)) → A → M B
    overlap ⦃ rawMonad ⦄ : RawMonad M

  open RawMonad rawMonad

  -- TODO Make this play nice with do
  infixr 0 for_each_

  for_each_ : A → (A → M (A ⊎ B)) → M B
  for a each b = iterate b a

  continue : A → M (A ⊎ B)
  continue = return ∘ inj₁

  break : B → M (A ⊎ B)
  break = return ∘ inj₂

  case : A ⊎ B → (A → M C) → (B → M C) → M C
  case s f g = [ f , g ]′ s


