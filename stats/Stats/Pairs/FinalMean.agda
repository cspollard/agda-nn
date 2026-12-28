{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- The bound at size N (UAT.md, B13), for s Separated by the embedder.
-- Each proof has the type of the same name in Stats.Pairs.FinalStatements:
--
--   separated-loss    E KL(p ‖ r) ≤ (N ε)² × mass
--   separated-final   E KL(p ‖ q) ≤ (N ε)² + κN
--
-- Route.  The linear head at the pool z has log-weights
-- α i + N a(θs i) + Σⱼ wⱼ(θs i) zᵗⱼ z, a finite test on 𝒵.  Normalised,
-- it is a head q of the pool.  At every data set the log-joint J is within
-- N ε of it, up to the sum of b, so kl-square bounds KL(p ‖ q) by
-- (N ε)².  Its mean is at least E KL(p ‖ r) by best-head, and split-law
-- adds what a head q′ loses against r.
------------------------------------------------------------------------

open import QBS.Classical using (LEM₁; lemOf)

module Stats.Pairs.FinalMean (lem₁ : LEM₁) where

open import Data.Fin.Base using (Fin)
open import Data.Nat.Base using (ℕ)
open import Data.Product.Base using (_,_; proj₁; proj₂)
open import Function.Bundles using (_⟨$⟩_)

open import QBS.Core
open import QBS.Analysis.ExpFamAlg using (module ExpFamAlg)
open import QBS.Analysis.Lebesgue using (module Lebesgue)
open import QBS.Analysis.Omega using (module OmegaSemiring)
open import QBS.Analysis.SgLinAlg using (module SgLinAlg)
open import QBS.Analysis.Signed using (SubSemiring)
open import QBS.Analysis.SignedOmega using (module Bounded)
open import QBS.Analysis.SignedOrder using (module SignedOrder)
open import QBS.Continuous.ExpWeight using (module ExpWeight)
open import QBS.Continuous.Product using (module Product)
open import QBS.Continuous.Sample using (S)
open import QBS.Continuous.SFinite using (module SFinite)
open import QBS.Continuous.SFiniteReweight using (module SFiniteReweight)
open import QBS.Continuous.SignedOrderTotal using (module SignedOrderTotal)
open import QBS.Continuous.SignedTest using (module SignedTest)
open import QBS.Continuous.SupTest using (module SupTest)
open import QBS.Continuous.Weights using (module Weights)
open import QBS.Inference.EmbeddingSizeAux using (module EmbeddingSizeAux)
open import QBS.Inference.EmbeddingSizeStatements using (module EmbeddingSizeStatements)
open import QBS.Reals.EmbeddingSize using (module EmbeddingSizeReals)
open import QBS.Reals.SignedInstance using (module SignedInstance)

open Lebesgue (lemOf lem₁) using (A)
open OmegaSemiring A using (_≈_; _≤_; _+_; _*_; 0#; 1#; refl; sym; trans; +-cong; *-identityʳ; ≤-trans;
  ≤-reflexive; +-mono)
open Bounded A using (Sg; _≃_; _+S_; _*S_; -S_; 0S; finite; signedRing)
open SubSemiring finite using (Is-1)
open SignedOrder A using (_≤S_; ≃⇒≤S; ≤S-trans; ≤S-resp; +S-mono-≤; ≤S-refl)
open SgLinAlg signedRing using (Vec; _·_) renaming (Σ to ΣS; Σ-cong to ΣS-cong; Σ-+ to ΣS-+)
open ExpFamAlg signedRing using (sumV; scaleA; ·-sumV)
open Weights (lemOf lem₁) using (WQ; constW)
open SFinite (lemOf lem₁) using (module C; XW; ∫ᴹ; ∫ᴹ-cong)
open SFiniteReweight (lemOf lem₁) using (mulH)
open Product (lemOf lem₁) using (cmul)
open SupTest (lemOf lem₁) using (∫ᴹ-monoX)
open SignedTest lem₁ using (SgT; FinT; FinTs)
open ExpWeight lem₁ using (atSg)
open SignedOrderTotal lem₁ using (≤S-stable; ≤S⇒≯S)
open EmbeddingSizeAux lem₁ using (Σ-mono-≤)
open EmbeddingSizeStatements lem₁ using (at; Separated; weightsAt)
open EmbeddingSizeReals lem₁ using (isNaturalExp)
open SignedInstance lem₁ using (isArchimedean)
  renaming (isOrderedHeytingField to F; isPseudoOrderedLattice to L)
open Hom using (map)
open QBS using () renaming (∣_∣ to Pt)

open import Data.Real.Abstract.Field.Structures using (module IsOrderedHeytingField)
open IsOrderedHeytingField F using (_-_; isCommutativeRing) renaming (_≤_ to _≤F_; refl to refl-S; sym to sym-S;
  trans to trans-S; +-assoc to assoc; +-cong to +S-cong; -‿cong to -S-cong; *-cong to *S-cong; ≤-respʳ-≈ to ≤F-respʳ)
open import Data.Real.Abstract.Field.Properties F using (+-mono-≤; square-nonneg; 0≤+0≤)
open import Data.Real.Abstract.Field.Abs F L using (∣_∣; ∣∣≤-intro)
open import Data.Real.Abstract.Exp.Cosh isNaturalExp isArchimedean using (cosh-square)

open import Algebra.Bundles using (CommutativeRing)
open import Level using () renaming (suc to lsuc; zero to 0ℓ)

open import UAT.Pairs.FinalAlgebra F L isNaturalExp using (kl-normalised; cosh-four)
import UAT.Pairs.SplitStatements F L isNaturalExp as Alg

open import Stats.Pairs.AverageFreeBase lem₁ using (FT; val; _⊕ᵗ_; _⊗ᵗ_; κᵗ; Σᵗ; val-+; val-*; val-κ; val-Σ)
open import Stats.Pairs.LossBase lem₁ using (val-le; nn; nn-val)
  renaming (val-+ to Val-+)
open import Stats.Pairs.SplitStatements lem₁
open import Stats.Pairs.Split lem₁ using (split-law; best-head; kl-exists; normal-exists)
open import Stats.Pairs.TrainedStatements lem₁ using (pool)
open import Stats.Pairs.FinalStatements lem₁

private
  CR : CommutativeRing (lsuc 0ℓ) (lsuc 0ℓ)
  CR = record { isCommutativeRing = isCommutativeRing }

open import Data.Real.Abstract.Solver.Ring CR using (solve; _:+_; _:*_; :-_; _:=_)

private
  -- x ≤ y + e gives x − y ≤ e.
  to-diff : ∀ {x y e : Sg} → x ≤F (y +S e) → (x - y) ≤F e
  to-diff {x} {y} {e} le =
    IsOrderedHeytingField.≤-respˡ-≈ F (solve 2 (λ x y → x :+ (:- y) := x :+ (:- y)) refl-S x y)
      (≤F-respʳ (solve 2 (λ y e → (y :+ e) :+ (:- y) := e) refl-S y e) (+-mono-≤ (-S y) le))

module _ {δ} {Θ : QBS S} {D : Set δ} (s : D → SgT Θ) (fin : ∀ x → FinT (s x))
         {n : ℕ} (θs : Fin n → Pt Θ) (α : Fin n → Sg)
         {N : ℕ} {𝒳 𝒵 : QBS S} (sets : Pt 𝒳 → Fin N → D) (T : Hom S 𝒳 𝒵) (P : C.Pre (XW 𝒳)) where

  private
    mass′ : _
    mass′ = mass s fin θs α sets T P

    ∫const : ∀ c → ∫ᴹ {𝒳} P (constW {𝒳} c) ≈ (c * mass′)
    ∫const c = trans (∫ᴹ-cong {𝒳} P {constW {𝒳} c} {mulH {𝒳} (constW {𝒳} c) (constW {𝒳} 1#)}
                        (λ _ → sym (*-identityʳ c)))
                 (cmul P c (constW {𝒳} 1#))

    0≤square : ∀ ε → 0S ≤F square s fin θs α sets T P ε
    0≤square ε = square-nonneg (scaleA N ε)

  module _ {k : ℕ} (tω : D → Vec k) (coords : PoolCoords s fin θs α sets T P tω)
           (w : Fin k → SgT Θ) (a : SgT Θ) (fw : FinTs w) (fa : FinT a) (b : D → Sg) (ε : Sg)
           (sep : Separated s fin w a fw fa tω b ε) where

    private
      zᵗ : Fin k → FT 𝒵
      zᵗ = proj₁ coords

      W : Fin n → Vec k
      W i = weightsAt s fin w a fw fa (θs i)

      aθ : Fin n → Sg
      aθ i = atSg a fa (θs i)

      -- the linear head, at the pool
      lin : Logs {n} 𝒵
      lin i = κᵗ (α i +S scaleA N (aθ i)) ⊕ᵗ Σᵗ k (λ j → κᵗ (W i j) ⊗ᵗ zᵗ j)

      B : Pt 𝒳 → Sg
      B x = ΣS N (λ m → b (sets x m))

      -- the log-joint is within N ε of the head plus the sum of b
      close : ∀ (J : Logs {n} 𝒳) → LogJoint s fin θs α sets T P J → ∀ x i →
        ∣ val (J i) x - (val (lin i) (map T ⟨$⟩ x) +S B x) ∣ ≤F scaleA N ε
      close J joint x i = ∣∣≤-intro (to-diff (≤S⇒≯S upper))
          (IsOrderedHeytingField.≤-respˡ-≈ F (solve 2 (λ x y → x :+ (:- y) := :- (y :+ (:- x))) refl-S
             (val (lin i) (map T ⟨$⟩ x) +S B x) (val (J i) x)) (to-diff (≤S⇒≯S lower)))
        where
        z : Pt 𝒵
        z = map T ⟨$⟩ x

        xs : Fin N → D
        xs = sets x

        s′ t : Fin N → Sg
        s′ m = at s fin (xs m) (θs i)
        t m = (aθ i +S b (xs m)) +S (W i · tω (xs m))

        head : val (lin i) z ≃ ((α i +S scaleA N (aθ i)) +S (W i · sumV (λ m → tω (xs m))))
        head = trans-S (val-+ (κᵗ (α i +S scaleA N (aθ i))) (Σᵗ k (λ j → κᵗ (W i j) ⊗ᵗ zᵗ j)) z)
          (+S-cong (val-κ (α i +S scaleA N (aθ i)) z)
            (trans-S (val-Σ k (λ j → κᵗ (W i j) ⊗ᵗ zᵗ j) z)
              (ΣS-cong k (λ j → trans-S (val-* (κᵗ (W i j)) (zᵗ j) z)
                (*S-cong (val-κ (W i j) z) (proj₂ coords j x))))))

        sum-t : ΣS N t ≃ ((scaleA N (aθ i) +S B x) +S (W i · sumV (λ m → tω (xs m))))
        sum-t = trans-S (ΣS-+ N (λ m → aθ i +S b (xs m)) (λ m → W i · tω (xs m)))
          (+S-cong (ΣS-+ N (λ _ → aθ i) (λ m → b (xs m))) (sym-S (·-sumV (W i) (λ m → tω (xs m)))))

        total : (α i +S ΣS N t) ≃ (val (lin i) z +S B x)
        total = trans-S (+S-cong refl-S sum-t)
          (trans-S (solve 4 (λ q r c d → q :+ ((r :+ c) :+ d) := ((q :+ r) :+ d) :+ c) refl-S
                      (α i) (scaleA N (aθ i)) (B x) (W i · sumV (λ m → tω (xs m))))
            (+S-cong (sym-S head) refl-S))

        -- the sum of values that are each close
        sum-near : ∀ (u v : Fin N → Sg) → (∀ m → u m ≤S v m +S ε) → ΣS N u ≤S ΣS N v +S scaleA N ε
        sum-near u v le = ≤S-trans (Σ-mono-≤ N u (λ m → v m +S ε) le) (≃⇒≤S (ΣS-+ N v (λ _ → ε)))

        upper : val (J i) x ≤S ((val (lin i) z +S B x) +S scaleA N ε)
        upper = ≤S-resp (sym-S (joint i x))
          (trans-S (sym-S (assoc (α i) (ΣS N t) (scaleA N ε))) (+S-cong total refl-S))
          (+S-mono-≤ (≤S-refl {α i}) (sum-near s′ t (λ m → proj₁ (sep (xs m) (θs i)))))

        lower : (val (lin i) z +S B x) ≤S (val (J i) x +S scaleA N ε)
        lower = ≤S-resp total
          (trans-S (sym-S (assoc (α i) (ΣS N s′) (scaleA N ε))) (+S-cong (sym-S (joint i x)) refl-S))
          (+S-mono-≤ (≤S-refl {α i}) (sum-near t s′ (λ m → proj₂ (sep (xs m) (θs i)))))

    separated-loss′ : EmbedderLoss s fin θs α sets T P ε
    separated-loss′ i₀ finite p r (Dp , Dr , post , J , joint , U , p≃) kpr Kpr =
      let q , Dq , v , q≃ = normal-exists {n} 𝒵 i₀ lin
          kpq , Kpq = kl-exists {n} 𝒳 p (pull {n} T q) Dp (λ x → Dq (map T ⟨$⟩ x))
      in ≤-trans (best-head {n} T P finite p r Dp Dr post kpr Kpr q Dq kpq Kpq)
           (≤-trans (∫ᴹ-monoX P {kpq} {constW {𝒳} (nn (square s fin θs α sets T P ε))} (λ x →
                val-le {Alg.kl (λ i → val (p i) x) (λ i → val (q i) (map T ⟨$⟩ x))}
                       {square s fin θs α sets T P ε} (Kpq x)
                  (nn-val (square s fin θs α sets T P ε) (≤S-stable (0≤square ε)))
                  (≤S-stable (kl-normalised (cosh-four cosh-square) (λ i → val (p i) x) (λ i → val (q i) (map T ⟨$⟩ x))
                     (λ i → val (J i) x) (λ i → val (lin i) (map T ⟨$⟩ x)) (val U x) (val v (map T ⟨$⟩ x))
                     (B x) (scaleA N ε) (Dp x) (Dq (map T ⟨$⟩ x)) (λ i → p≃ i x) (λ i → q≃ i (map T ⟨$⟩ x))
                     (close J joint x)))))
             (≤-reflexive (∫const (nn (square s fin θs α sets T P ε)))))

  module _ {k : ℕ} (tω : D → Vec k) where

    separated-loss : SeparatedLoss s fin θs α sets T P tω
    separated-loss coords w a fw fa b ε sep = separated-loss′ tω coords w a fw fa b ε sep

    separated-final : SeparatedFinal s fin θs α sets T P tω
    separated-final coords w a fw fa b ε sep i₀ mass≈1 p r post@(Dp , Dr , pp , _) q Dq krq Krq κN 0≤κN mean kpq Kpq =
      let finite = let m , h = Is-1 in m , ≤-trans (≤-reflexive mass≈1) h
          kpr , Kpr = kl-exists {n} 𝒳 p (pull {n} T r) Dp (λ x → Dr (map T ⟨$⟩ x))
          sq = square s fin θs α sets T P ε
          loss = ≤-trans (separated-loss coords w a fw fa b ε sep i₀ finite p r post kpr Kpr)
                   (≤-reflexive (trans (OmegaSemiring.*-cong A refl mass≈1) (*-identityʳ (nn sq))))
      in ≤-trans (≤-reflexive (split-law {n} T P finite p q r Dp Dq Dr pp kpq kpr krq Kpq Kpr Krq))
           (≤-trans (+-mono loss mean)
             (val-le {sq +S κN} {sq +S κN}
                (Val-+ {sq} {κN} (nn-val sq (≤S-stable (0≤square ε))) (nn-val κN (≤S-stable 0≤κN)))
                (nn-val (sq +S κN) (≤S-stable (0≤+0≤ (0≤square ε) 0≤κN)))
                (≃⇒≤S {sq +S κN} {sq +S κN} refl-S)))
