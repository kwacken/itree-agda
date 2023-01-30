{-# OPTIONS --safe #-}

module Effect.Core where

open import Level
open import Function
open import Data.Sum
open import Relation.Binary

open import Algebraic.Core

Signature : Level → Setω
Signature ℓ = Πℓ (const ℓ)


