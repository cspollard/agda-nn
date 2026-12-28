{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- The training loss and the number of outputs together (UAT.md, B13).
-- Each proof has the type of the same name in Stats.Pairs.FinalStatements:
--
--   least-loss        k outputs and an error ε per datum allow a KL of
--                     (2ε)² on every pair
--   joined-final      a loss within κ of the least, with
--                     64 ((2ε)² + κ) < c η² m, gives Final (C_J (2η))
--   grid-final, histogram-final
--                     k = (1 + m)ᵈ and ε = L h
--
-- Route.  The head on the pool of a pair that is linear in it has
-- log-weights within 2ε of the true ones, so kl-square bounds its KL.
-- The mean loss is then at most (2ε)² + κ, and loss-final applies.  qbs's
-- Inference.Grid gives the embedders of the last two, as in
-- Stats.Pairs.Rates.
------------------------------------------------------------------------

open import QBS.Classical using (LEM₁; lemOf)

module Stats.Pairs.FinalRates (lem₁ : LEM₁) where

open import Data.Fin.Base using (Fin)
open import Data.Nat.Base using (ℕ; suc)
open import Data.Product.Base using (_,_; proj₁; proj₂)

open import QBS.Core
open import QBS.Analysis.Lebesgue using (module Lebesgue)
open import QBS.Analysis.SgLinAlg using (module SgLinAlg)
open import QBS.Analysis.SignedOmega using (module Bounded)
open import QBS.Analysis.SignedOrder using (module SignedOrder)
open import QBS.Continuous.ExpWeight using (module ExpWeight)
open import QBS.Continuous.Sample using (S)
open import QBS.Continuous.SFinite using (module SFinite)
open import QBS.Continuous.SignedOrderTotal using (module SignedOrderTotal)
open import QBS.Continuous.SignedTest using (module SignedTest)
open import QBS.Inference.EmbeddingSizeStatements using (module EmbeddingSizeStatements)
open import QBS.Inference.Grid using (module Grid)
open import QBS.Inference.GridStatements using (module GridStatements)
open import QBS.Reals.EmbeddingSize using (module EmbeddingSizeReals)
open import QBS.Reals.SignedInstance using (module SignedInstance)

open Bounded (Lebesgue.A (lemOf lem₁)) using (Sg; _≃_; _+S_; _*S_; -S_; 0S; signedRing)
open SgLinAlg signedRing using (Vec; _·_) renaming (Σ-+ to ΣS-+; Σ-cong to ΣS-cong)
open SignedOrder (Lebesgue.A (lemOf lem₁)) using (_≤S_; ≤S-resp; +S-mono-≤; ≤S-refl)
open SFinite (lemOf lem₁) using (module C; XW; ∫ᴹ)
open SignedOrderTotal lem₁ using (≤S⇒≯S)
open ExpWeight lem₁ using (atSg)
open SignedTest lem₁ using (SgT; FinT)
open EmbeddingSizeStatements lem₁ using (at; weightsAt)
open Grid lem₁ using (grid-separated; grid-histogram)
open GridStatements lem₁ using (SeparatedWith)
open EmbeddingSizeReals lem₁ using (isNaturalExp)
open SignedInstance lem₁ using (isArchimedean)
  renaming (isOrderedHeytingField to F; isPseudoOrderedLattice to L)
open QBS using () renaming (∣_∣ to Pt)

open import Data.Real.Abstract.Field.Structures using (module IsOrderedHeytingField)
open IsOrderedHeytingField F using (_-_; isCommutativeRing) renaming (_≤_ to _≤F_; refl to refl-S;
  sym to sym-S; trans to trans-S; +-cong to +S-cong; ≤-respʳ-≈ to ≤F-respʳ; ≤-respˡ-≈ to ≤F-respˡ)
open import Data.Real.Abstract.Field.Properties F using (+-mono-≤; square-nonneg; 0≤+0≤)
open import Data.Real.Abstract.Field.Abs F L using (∣_∣; ∣∣≤-intro)
open import Data.Real.Abstract.Exp.Cosh isNaturalExp isArchimedean using (cosh-square)

open import Algebra.Bundles using (CommutativeRing)
open import Level using () renaming (suc to lsuc; zero to 0ℓ)

open import UAT.Pairs.FinalAlgebra F L isNaturalExp using (kl-square; cosh-four)
open import UAT.Pairs.StableStatements F L using (Filled)

open import Stats.Pairs.TrainedStatements lem₁ using (Box; tωᴾ)
open import Stats.Pairs.FinalStatements lem₁
open import Stats.Pairs.Final lem₁ using (loss-final)

private
  CR : CommutativeRing (lsuc 0ℓ) (lsuc 0ℓ)
  CR = record { isCommutativeRing = isCommutativeRing }

open import Data.Real.Abstract.Solver.Ring CR using (solve; _:+_; :-_; _:=_; con)
open import Data.Integer.Base using (+_)

private
  to-diff : ∀ {x y e : Sg} → x ≤S (y +S e) → (x - y) ≤F e
  to-diff {x} {y} {e} le =
    ≤F-respˡ (solve 2 (λ x y → x :+ (:- y) := x :+ (:- y)) refl-S x y)
      (≤F-respʳ (solve 2 (λ y e → (y :+ e) :+ (:- y) := e) refl-S y e) (+-mono-≤ (-S y) (≤S⇒≯S le)))

  abs-diff : ∀ {x t e : Sg} → x ≤S (t +S e) → t ≤S (x +S e) → ∣ x - (t +S 0S) ∣ ≤F e
  abs-diff {x} {t} p q = ∣∣≤-intro
    (≤F-respˡ (solve 2 (λ x t → x :+ (:- t) := x :+ (:- (t :+ con (+ 0)))) refl-S x t) (to-diff p))
    (≤F-respˡ (solve 2 (λ x t → t :+ (:- x) := :- (x :+ (:- (t :+ con (+ 0))))) refl-S x t) (to-diff q))

module _ {δ} {Θ : QBS S} {D : Set δ} (s : D → SgT Θ) (fin : ∀ x → FinT (s x))
         {n : ℕ} (θs : Fin n → Pt Θ) (α : Fin n → Sg) where

  least-loss : LeastLoss s fin θs α
  least-loss k ε (tω , w , fw , a , fa , sep) = tω , g , bound
    where
    aθ : Fin n → Sg
    aθ i = atSg a fa (θs i)

    W : Fin n → Vec k
    W i = weightsAt s fin w a fw fa (θs i)

    g : Vec k → Fin n → Sg
    g z i = (aθ i +S aθ i) +S (W i · z)

    bound : PairKL s fin θs α tω g ((ε +S ε) *S (ε +S ε))
    bound y₁ y₂ u v na nb = kl-square (cosh-four cosh-square) _ _ u v 0S (ε +S ε) na nb close
      where
      close : ∀ i → ∣ (α i +S (at s fin y₁ (θs i) +S at s fin y₂ (θs i))) -
                       ((α i +S g (λ j → tω y₁ j +S tω y₂ j) i) +S 0S) ∣ ≤F (ε +S ε)
      close i = abs-diff upper lower
        where
        t : D → Sg
        t y = (aθ i +S 0S) +S (W i · tω y)

        dot : (W i · (λ j → tω y₁ j +S tω y₂ j)) ≃ ((W i · tω y₁) +S (W i · tω y₂))
        dot = trans-S (ΣS-cong k (λ j → IsOrderedHeytingField.distribˡ F (W i j) (tω y₁ j) (tω y₂ j)))
                (ΣS-+ k (λ j → W i j *S tω y₁ j) (λ j → W i j *S tω y₂ j))

        total : (α i +S (t y₁ +S t y₂)) ≃ (α i +S g (λ j → tω y₁ j +S tω y₂ j) i)
        total = +S-cong refl-S (trans-S
          (solve 3 (λ a p q → ((a :+ con (+ 0)) :+ p) :+ ((a :+ con (+ 0)) :+ q) := (a :+ a) :+ (p :+ q)) refl-S
             (aθ i) (W i · tω y₁) (W i · tω y₂))
          (+S-cong refl-S (sym-S dot)))

        shift : ∀ p q → (α i +S ((p +S ε) +S (q +S ε))) ≃ ((α i +S (p +S q)) +S (ε +S ε))
        shift p q = solve 4 (λ c p q e → c :+ ((p :+ e) :+ (q :+ e)) := (c :+ (p :+ q)) :+ (e :+ e)) refl-S
          (α i) p q ε

        upper : (α i +S (at s fin y₁ (θs i) +S at s fin y₂ (θs i))) ≤S
                  ((α i +S g (λ j → tω y₁ j +S tω y₂ j) i) +S (ε +S ε))
        upper = ≤S-resp refl-S (trans-S (shift (t y₁) (t y₂)) (+S-cong total refl-S))
          (+S-mono-≤ (≤S-refl {α i}) (+S-mono-≤ (proj₁ (sep y₁ (θs i))) (proj₁ (sep y₂ (θs i)))))

        lower : (α i +S g (λ j → tω y₁ j +S tω y₂ j) i) ≤S
                  ((α i +S (at s fin y₁ (θs i) +S at s fin y₂ (θs i))) +S (ε +S ε))
        lower = ≤S-resp total (shift (at s fin y₁ (θs i)) (at s fin y₂ (θs i)))
          (+S-mono-≤ (≤S-refl {α i}) (+S-mono-≤ (proj₂ (sep y₁ (θs i))) (proj₂ (sep y₂ (θs i)))))

module _ {δ} {Θ : QBS S} {D : Set δ} (s : D → SgT Θ) (fin : ∀ x → FinT (s x))
         {n : ℕ} (θs : Fin n → Pt Θ) (α : Fin n → Sg)
         {N : ℕ} {𝒳 𝒵 : QBS S} (sets : Pt 𝒳 → Fin N → D) (T : Hom S 𝒳 𝒵) (P : C.Pre (XW 𝒳))
         (d′ : ℕ) (tω : D → Vec (suc d′)) (θ₀ : Pt Θ)
         (h : Vec (suc d′) → SgT Θ) (hfin : ∀ z → FinT (h z))
         (𝒫 : QBS S) (x₁ x₂ : Pt 𝒫 → D)
         (Aᵗ Bᵗ : Fin n → SgT 𝒫) (finA : ∀ i → FinT (Aᵗ i)) (finB : ∀ i → FinT (Bᵗ i))
         (Q : C.Pre (XW 𝒫)) where

  joined-final : JoinedFinal s fin θs α sets T P d′ tω θ₀ h hfin 𝒫 x₁ x₂ Aᵗ Bᵗ finA finB Q
  joined-final k ε sep c η m κ kl training 0≤κ near strict =
    loss-final s fin θs α sets T P d′ tω θ₀ h hfin 𝒫 x₁ x₂ Aᵗ Bᵗ finA finB Q c η m
      (((ε +S ε) *S (ε +S ε)) +S κ) kl training
      (0≤+0≤ (square-nonneg (ε +S ε)) 0≤κ , near _ (least-loss s fin θs α k ε sep))
      strict

  grid-final : GridFinal s fin θs α sets T P d′ tω θ₀ h hfin 𝒫 x₁ x₂ Aᵗ Bᵗ finA finB Q
  grid-final cᵗ fc cube L′ lip m mesh is-mesh =
    joined-final _ _ (grid-separated s fin θ₀ cᵗ fc cube L′ lip m mesh is-mesh)

histogram-final : ∀ {Θ : QBS S} {D : Set₁} (s : D → SgT Θ) (fin : ∀ x → FinT (s x))
         {n : ℕ} (θs : Fin n → Pt Θ) (α : Fin n → Sg)
         {N : ℕ} {𝒳 𝒵 : QBS S} (sets : Pt 𝒳 → Fin N → D) (T : Hom S 𝒳 𝒵) (P : C.Pre (XW 𝒳))
         (d′ : ℕ) (tω : D → Vec (suc d′)) (θ₀ : Pt Θ)
         (h : Vec (suc d′) → SgT Θ) (hfin : ∀ z → FinT (h z))
         (𝒫 : QBS S) (x₁ x₂ : Pt 𝒫 → D)
         (Aᵗ Bᵗ : Fin n → SgT 𝒫) (finA : ∀ i → FinT (Aᵗ i)) (finB : ∀ i → FinT (Bᵗ i))
         (Q : C.Pre (XW 𝒫)) →
         HistogramFinal s fin θs α sets T P d′ tω θ₀ h hfin 𝒫 x₁ x₂ Aᵗ Bᵗ finA finB Q
histogram-final s fin θs α sets T P d′ tω θ₀ h hfin 𝒫 x₁ x₂ Aᵗ Bᵗ finA finB Q c cube L′ lip m mesh is-mesh
                c′ η m′ κ kl training 0≤κ near strict coords l u box joined J short =
  joined-final s fin θs α sets T P d′ tω θ₀ h hfin 𝒫 x₁ x₂ Aᵗ Bᵗ finA finB Q _ _
    (grid-histogram s fin (point (Box.fill box)) c cube L′ lip m mesh is-mesh)
    c′ η m′ κ kl training 0≤κ near strict coords l u box joined J short
  where
  -- a datum, sent to the lower corner of the box
  point : Filled d′ (tωᴾ s fin d′ tω θ₀) (λ x → at s fin x θ₀ +S (-S at s fin x θ₀)) l u → _
  point fill = Filled.section fill l
