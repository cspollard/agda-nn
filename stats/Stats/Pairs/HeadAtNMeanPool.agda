{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- The image U of Stats.Pairs.HeadAtNMeanJoint is the law of the data with
-- a head that is a function of the pool.  As log q (θ , ψ , x) =
-- b x + c (θ , ψ) + ⟨w (θ , ψ) , φ x⟩, the likelihood q^N of a data set is
-- e^{B xs} G ((θ , ψ) , T xs), with G = e^{N c + ⟨w , pool⟩}.  So with
-- S (θ , z) = ∫ G dρθ and S̄ z = ∫ S (θ , z) dπ, the head is σ = S / S̄:
-- the factor e^{B xs} cancels.
------------------------------------------------------------------------

open import QBS.Classical using (LEM₁; lemOf)

module Stats.Pairs.HeadAtNMeanPool (lem₁ : LEM₁) where

open import Data.Fin.Base using (Fin)
open import Data.Nat.Base using (ℕ; zero; suc)
open import Data.Product.Base using (Σ-syntax; _×_; _,_; proj₁; proj₂)
open import Function.Bundles using (_⟨$⟩_; module Func)
open import Level using () renaming (suc to lsuc; zero to 0ℓ)
open import Algebra.Bundles using (CommutativeRing)

open import QBS.Core
open import QBS.Limits using (_×Q_; fstQ; sndQ; pairQ)
open import QBS.Analysis.ExpFamAlg using (module ExpFamAlg)
open import QBS.Analysis.Lebesgue using (module Lebesgue)
open import QBS.Analysis.LowerReals using (Cut)
open import QBS.Analysis.Omega using (module OmegaSemiring)
open import QBS.Analysis.Signed using (SubSemiring)
open import QBS.Analysis.SgLinAlg using (module SgLinAlg)
open import QBS.Analysis.SignedOmega using (module Bounded)
open import QBS.Continuous.Entropy using (module Entropy)
open import QBS.Continuous.ExpWeight using (module ExpWeight)
open import QBS.Continuous.LogRecip using (recC)
open import QBS.Continuous.Product using (module Product)
open import QBS.Continuous.Sample using (S)
open import QBS.Continuous.SFinite using (module SFinite)
open import QBS.Continuous.SFiniteCommute using (module SFiniteCommute)
open import QBS.Continuous.SFiniteNorm using (module SFiniteNorm)
open import QBS.Continuous.SFiniteReweight using (module SFiniteReweight)
open import QBS.Continuous.SFiniteStrong using (module SFiniteStrong)
open import QBS.Continuous.SignedTest using (module SignedTest)
open import QBS.Continuous.Weights using (module Weights)
open import QBS.Inference.CondIID using (module CondIID)
open import QBS.Reals.SignedInstance using (module SignedInstance)

open Lebesgue (lemOf lem₁) using (A)
open OmegaSemiring A using (_≈_; _*_; 0#; 1#; refl; sym; trans; *-cong; *-comm; *-assoc;
  *-identityˡ; *-identityʳ; zeroˡ; zeroʳ; commutativeSemiring)
open Bounded A using (Sg; _≃_; _+S_; _*S_; -S_; 0S; finite; mk≃; signedRing)
open SubSemiring finite using (Is-0)
open SgLinAlg signedRing using (Vec) renaming (_·_ to _∙_; Σ-cong to ΣS-cong; Σ-+ to ΣS-+; Σ-0 to ΣS-0)
open ExpFamAlg signedRing using (scaleA)
open Weights (lemOf lem₁) using (WQ; constW)
open SFinite (lemOf lem₁) using (XW; TQ; ∫ᴹ; ∫ᴹ-cong; _≈ᴹ_; module C)
open SFiniteCommute (lemOf lem₁) using (fixH₂)
open SFiniteStrong (lemOf lem₁) using (fixH; ∫ᴹ-σ)
open SFiniteReweight (lemOf lem₁) using (mulH)
open SFiniteNorm (lemOf lem₁) using (inv-unique)
open Product (lemOf lem₁) using (intL; intL-pt; ∫-prod; cmul)
open CondIID lem₁ using (inner)
open SignedTest lem₁ using (SgT; FinT; FinTs; _+T_; -T_; _∘T_; constT; FinT-+T; FinT-∘T; FinT-constT)
open ExpWeight lem₁ using (expW; expWT; atSg; expW-+; expW-0; expW-cong)
open Entropy lem₁ using (densPre; ∫-dens)
open Hom using (map)
open QBS using () renaming (∣_∣ to Pt)

open import Stats.Pairs.AverageStatements lem₁
open import Stats.Pairs.AverageLemmas lem₁ using (Unit)
open import Stats.Pairs.AverageAE lem₁ using (module Marginal)
open import Stats.Pairs.NearLinearStatements lem₁ using (p; values)
open import Stats.Pairs.NearLinearDensity lem₁ using (atSg-+T; atSg-∘T)
open import Stats.Pairs.NearLinearHiddenStatements lem₁ using (prior)
open import Stats.Pairs.NearLinearHiddenMeanData lem₁ using (marg; marg-at; ∫-marg; unit-inv)
open import Stats.Pairs.NearLinearHiddenMean lem₁ using (module At)
open import Stats.Pairs.Processing lem₁ using (processing)
open import Stats.Pairs.HeadAtNStatements lem₁ using (headLaw; withPool)
open import Stats.Pairs.HeadAtNMeanModel lem₁ using (dot; dot-fin; dot-val)
open import Stats.Pairs.HeadAtNMeanJoint lem₁ using (module Joint)

open SignedInstance lem₁ using () renaming (isOrderedHeytingField to F)
open import Data.Real.Abstract.Field.Structures using (module IsOrderedHeytingField)
open IsOrderedHeytingField F using () renaming (refl to refl-≃; sym to sym-≃; trans to trans-≃; +-cong to +S-cong′; *-cong to *S-cong′;
  +-identityˡ to +S-identityˡ; distribˡ to distribˡ-S; zeroʳ to zeroʳ-S; isCommutativeRing to isCR)

private
  CR : CommutativeRing (lsuc 0ℓ) (lsuc 0ℓ)
  CR = record { isCommutativeRing = isCR }

  module Sg-solver where
    open import Data.Real.Abstract.Solver.Ring CR public

private
  swap-signed : ∀ a t n u → ((a +S t) +S (n +S u)) ≃ ((a +S n) +S (t +S u))
  swap-signed = Sg-solver.solve 4 (λ a t n u → let open Sg-solver in
    (a :+ t) :+ (n :+ u) := (a :+ n) :+ (t :+ u)) refl-≃

  dot-+ : ∀ {k} (u v z : Vec k) → (u ∙ (λ j → v j +S z j)) ≃ ((u ∙ v) +S (u ∙ z))
  dot-+ {k} u v z = trans-≃ (ΣS-cong k (λ j → distribˡ-S (u j) (v j) (z j))) (ΣS-+ k _ _)

  dot-0 : ∀ {k} (u : Vec k) → (u ∙ (λ _ → 0S)) ≃ 0S
  dot-0 {k} u = trans-≃ (ΣS-cong k (λ j → zeroʳ-S (u j))) (ΣS-0 k)

open import Algebra.Solver.Ring.NaturalCoefficients.Default commutativeSemiring

module _ {Θ Ψ D : QBS S} (π : C.Pre (XW Θ)) (ρ : Hom S Θ (TQ Ψ)) (ν : C.Pre (XW D))
         (s : SgT (_×Q_ S (_×Q_ S Θ Ψ) D)) (fin : FinT s) where

  private
    Φ : QBS S
    Φ = _×Q_ S Θ Ψ

    μ : C.Pre (XW Φ)
    μ = prior π ρ ν s fin

    lik : Hom S (_×Q_ S Φ D) WQ
    lik = p {Φ} {D} μ ν s fin

  module Pool (r : SgT (_×Q_ S Φ D)) (fr : FinT r) (norm : Normalised {Φ} {D} μ ν lik r fr) (N : ℕ)
              {k : ℕ} (φ : Fin k → SgT D) (fφ : FinTs φ) {𝒵 : QBS S} (T : Hom S (DN {Φ} {D} N) 𝒵)
              (zᵗ : Fin k → SgT 𝒵) (fz : FinTs zᵗ)
              (coords : ∀ j xs → atSg (zᵗ j) (fz j) (map T ⟨$⟩ xs) ≃
                 poolN {Φ} {D} μ ν lik s fin (values {D} φ fφ) N xs j)
              (c : SgT Φ) (fc : FinT c) (bv : Pt D → Sg) (wv : Fin k → SgT Φ) (fw : FinTs wv)
              (linear : ∀ θ x → map (mulH {_×Q_ S Φ D} lik (expWT (-T r))) ⟨$⟩ (θ , x) ≈
                 expW (bv x) * expW (atSg c fc θ +S (values {Φ} wv fw θ ∙ values {D} φ fφ x))) where

    open Marginal {Φ} {D} μ ν lik r fr norm N
    open At π ρ ν s fin processing r fr norm N using (mY; mY-at)
    open Joint π ρ ν s fin r fr norm N using (U; ∫U)

    private
      Y Zq : QBS S
      Y = _×Q_ S Θ XD
      Zq = _×Q_ S Θ 𝒵

      W : QBS S
      W = _×Q_ S Φ 𝒵

      pool : ∀ M → Pt (DN {Φ} {D} M) → Vec k
      pool = poolN {Φ} {D} μ ν lik s fin (values {D} φ fφ)

      eB : ∀ M → Pt (DN {Φ} {D} M) → Cut
      eB zero    _        = 1#
      eB (suc M) (x , xs) = expW (bv x) * eB M xs

      cv : Pt Φ → Sg
      cv = atSg c fc

      wvec : Pt Φ → Vec k
      wvec = values {Φ} wv fw

    abstract
      pooled : ∀ M θ (xs : Pt (DN {Φ} {D} M)) → map (tens qq M) ⟨$⟩ (θ , xs) ≈
        eB M xs * expW (scaleA M (cv θ) +S (wvec θ ∙ pool M xs))
      pooled zero θ xs = sym (trans (*-identityˡ _)
        (trans (expW-cong {0S +S (wvec θ ∙ (λ _ → 0S))} {0S} (trans-≃ (+S-cong′ refl-≃ (dot-0 (wvec θ))) (+S-identityˡ 0S))) expW-0))
      pooled (suc M) θ (x , xs) = trans (*-cong (linear θ x) (pooled M θ xs))
        (trans (solve 4 (λ a b c d → (a :* b) :* (c :* d) := (a :* c) :* (b :* d)) refl
                  (expW (bv x)) (expW (cv θ +S (wvec θ ∙ values {D} φ fφ x))) (eB M xs)
                  (expW (scaleA M (cv θ) +S (wvec θ ∙ pool M xs))))
          (*-cong refl (trans (sym (expW-+ (cv θ +S (wvec θ ∙ values {D} φ fφ x)) (scaleA M (cv θ) +S (wvec θ ∙ pool M xs))))
            (expW-cong {(cv θ +S (wvec θ ∙ values {D} φ fφ x)) +S (scaleA M (cv θ) +S (wvec θ ∙ pool M xs))}
               {scaleA (suc M) (cv θ) +S (wvec θ ∙ pool (suc M) (x , xs))}
               (trans-≃ (swap-signed (cv θ) (wvec θ ∙ values {D} φ fφ x) (scaleA M (cv θ)) (wvec θ ∙ pool M xs))
                 (+S-cong′ refl-≃ (sym-≃ (dot-+ (wvec θ) (values {D} φ fφ x) (pool M xs)))))))))

    -- G ((θ , ψ) , z) = e^{N c + ⟨w , zᵗ z⟩}, as a measurable function
    private
      cT : SgT W
      cT = c ∘T fstQ S

      fcT : FinT cT
      fcT = FinT-∘T {W} {Φ} {c} (fstQ S) fc

      nT : ℕ → SgT W
      nT zero    = constT 0S
      nT (suc M) = cT +T nT M

      fnT : ∀ M → FinT (nT M)
      fnT zero    = FinT-constT 0S
      fnT (suc M) = FinT-+T {W} {cT} {nT M} fcT (fnT M)

      nT-val : ∀ M w → atSg (nT M) (fnT M) w ≃ scaleA M (cv (proj₁ w))
      nT-val zero    w = mk≃ 0# Is-0 refl
      nT-val (suc M) w = trans-≃ (atSg-+T cT (nT M) fcT (fnT M) (fnT (suc M)) w)
        (+S-cong′ (atSg-∘T c (fstQ S) fc fcT w) (nT-val M w))

      wT zT : Fin k → SgT W
      wT j = wv j ∘T fstQ S
      zT j = zᵗ j ∘T sndQ S

      fwT : FinTs wT
      fwT j = FinT-∘T {W} {Φ} {wv j} (fstQ S) (fw j)

      fzT : FinTs zT
      fzT j = FinT-∘T {W} {𝒵} {zᵗ j} (sndQ S) (fz j)

      tG : SgT W
      tG = nT N +T dot k wT zT

      fdT : FinT (dot k wT zT)
      fdT = dot-fin k wT zT fwT fzT

      ftG : FinT tG
      ftG = FinT-+T {W} {nT N} {dot k wT zT} (fnT N) fdT

      G : Hom S W WQ
      G = expWT {W} tG

    abstract
      G-at : ∀ θ xs → eB N xs * (map G ⟨$⟩ (θ , map T ⟨$⟩ xs)) ≈ map (tens qq N) ⟨$⟩ (θ , xs)
      G-at θ xs = trans (*-cong refl (expW-cong {atSg tG ftG w₀} {scaleA N (cv θ) +S (wvec θ ∙ pool N xs)}
          (trans-≃ (atSg-+T (nT N) (dot k wT zT) (fnT N) fdT ftG w₀)
            (+S-cong′ (nT-val N w₀) (trans-≃ (dot-val k wT zT fwT fzT fdT w₀) (ΣS-cong k (λ j →
              *S-cong′ (atSg-∘T (wv j) (fstQ S) (fw j) (fwT j) w₀)
                (trans-≃ (atSg-∘T (zᵗ j) (sndQ S) (fz j) (fzT j) w₀) (coords j xs)))))))))
        (sym (pooled N θ xs))
        where
        w₀ : Pt W
        w₀ = θ , map T ⟨$⟩ xs

    private
      assoc : Hom S (_×Q_ S Zq Ψ) W
      assoc = pairQ S (pairQ S (_∘H_ S (fstQ S) (fstQ S)) (sndQ S)) (_∘H_ S (sndQ S) (fstQ S))

    Sf : Hom S Zq WQ
    Sf = inner {Zq} {Ψ} (_∘H_ S ρ (fstQ S)) (_∘H_ S G assoc)

    S̄ : Hom S 𝒵 WQ
    S̄ = intL {Θ} {𝒵} π Sf

    σ : Hom S Zq WQ
    σ = mulH {Zq} Sf (_∘H_ S recH (_∘H_ S S̄ (sndQ S)))

    abstract
      mY-pool : ∀ θ xs → map (mY qN) ⟨$⟩ (θ , xs) ≈ eB N xs * (map Sf ⟨$⟩ (θ , map T ⟨$⟩ xs))
      mY-pool θ xs = trans (mY-at qN θ xs) (trans (marg-at π ρ (fixH₂ {Φ} {XD} xs qN) θ)
        (trans (∫ᴹ-cong {Ψ} ρθ {fixH {Θ} {Ψ} θ (fixH₂ {Φ} {XD} xs qN)}
                  {mulH {Ψ} (constW {Ψ} (eB N xs)) Gθ} (λ ψ → sym (G-at (θ , ψ) xs)))
          (trans (cmul ρθ (eB N xs) Gθ) (*-cong refl (sym at-Sf)))))
        where
        z : Pt 𝒵
        z = map T ⟨$⟩ xs
        ρθ : C.Pre (XW Ψ)
        ρθ = map ρ ⟨$⟩ θ
        Gθ : Hom S Ψ WQ
        Gθ = fixH {Θ} {Ψ} θ (fixH₂ {Φ} {𝒵} z G)
        at-Sf : map Sf ⟨$⟩ (θ , z) ≈ ∫ᴹ {Ψ} ρθ Gθ
        at-Sf = trans (∫ᴹ-σ {Zq} {Ψ} (θ , z) ρθ (_∘H_ S G assoc))
          (∫ᴹ-cong {Ψ} ρθ {fixH {Zq} {Ψ} (θ , z) (_∘H_ S G assoc)} {Gθ} (λ _ → refl))

      mq-pool : ∀ xs → n xs ≈ eB N xs * (map S̄ ⟨$⟩ (map T ⟨$⟩ xs))
      mq-pool xs = trans (Mq-pt xs) (trans (∫-marg π ρ (fixH₂ {Φ} {XD} xs qN))
        (trans (∫ᴹ-cong {Θ} π {marg π ρ (fixH₂ {Φ} {XD} xs qN)} {mulH {Θ} (constW {Θ} (eB N xs)) (fixH₂ {Θ} {𝒵} z Sf)}
                  (λ θ → trans (sym (mY-at qN θ xs)) (mY-pool θ xs)))
          (trans (cmul π (eB N xs) (fixH₂ {Θ} {𝒵} z Sf)) (*-cong refl (sym (intL-pt {Θ} {𝒵} π Sf z))))))
        where
        z : Pt 𝒵
        z = map T ⟨$⟩ xs

      U-head : _≈ᴹ_ {Y} U (headLaw π ρ ν s fin N φ fφ T σ)
      U-head g = trans (∫U g) (sym (trans (∫-dens {Y} (prodPre′) (_∘H_ S σ wp) g)
        (trans (∫-prod {Θ} {XD} π L h) (trans (∫-dens {XD} V Mp (intL {Θ} {XD} π h))
          (ae-eq (mulH {XD} Mp (intL {Θ} {XD} π h)) (mulH {XD} ρd (intL {Θ} {XD} π (mulH {Y} (mY qN) g))) units zero-m)))))
        where
        open Product (lemOf lem₁) using (prodPre)
        prodPre′ : C.Pre (XW Y)
        prodPre′ = prodPre {Θ} {XD} π L
        wp : Hom S Y Zq
        wp = withPool π ρ ν s fin N φ fφ T
        h : Hom S Y WQ
        h = mulH {Y} (_∘H_ S σ wp) g
        ρd : Hom S XD WQ
        ρd = ρm μ ν lik r fr N

        zero-m : ∀ xs → m xs ≈ 0# →
          map (mulH {XD} Mp (intL {Θ} {XD} π h)) ⟨$⟩ xs ≈
          map (mulH {XD} ρd (intL {Θ} {XD} π (mulH {Y} (mY qN) g))) ⟨$⟩ xs
        zero-m xs m0 = trans (trans (*-cong m0 refl) (zeroˡ _))
          (sym (trans (*-cong (trans (*-cong m0 refl) (zeroˡ _)) refl) (zeroˡ _)))

        units : ∀ xs → Unit (m xs) → Unit (n xs) →
          map (mulH {XD} Mp (intL {Θ} {XD} π h)) ⟨$⟩ xs ≈
          map (mulH {XD} ρd (intL {Θ} {XD} π (mulH {Y} (mY qN) g))) ⟨$⟩ xs
        units xs um un = trans (*-cong refl left) (sym (trans (*-cong refl right)
          (solve 4 (λ m rn e i → (m :* rn) :* (e :* i) := m :* ((e :* rn) :* i)) refl
             (m xs) (recC (n xs)) (eB N xs) I)))
          where
          z : Pt 𝒵
          z = map T ⟨$⟩ xs
          g′ Sz : Hom S Θ WQ
          g′ = fixH₂ {Θ} {XD} xs g
          Sz = fixH₂ {Θ} {𝒵} z Sf
          I R : Cut
          I = ∫ᴹ {Θ} π (mulH {Θ} Sz g′)
          R = map S̄ ⟨$⟩ z

          rec-S̄ : recC R ≈ eB N xs * recC (n xs)
          rec-S̄ = inv-unique (unit-inv R (eB N xs * recC (n xs)) inv) inv
            where
            inv : R * (eB N xs * recC (n xs)) ≈ 1#
            inv = trans (sym (*-assoc _ _ _))
              (trans (*-cong (trans (*-comm _ _) (sym (mq-pool xs))) refl) un)

          left : map (intL {Θ} {XD} π h) ⟨$⟩ xs ≈ (eB N xs * recC (n xs)) * I
          left = trans (intL-pt {Θ} {XD} π h xs)
            (trans (∫ᴹ-cong {Θ} π {fixH₂ {Θ} {XD} xs h} {mulH {Θ} (constW {Θ} (recC R)) (mulH {Θ} Sz g′)}
                      (λ θ → solve 3 (λ a b c → (a :* b) :* c := b :* (a :* c)) refl
                                (map Sz ⟨$⟩ θ) (recC R) (map g′ ⟨$⟩ θ)))
              (trans (cmul π (recC R) (mulH {Θ} Sz g′)) (*-cong rec-S̄ refl)))

          right : map (intL {Θ} {XD} π (mulH {Y} (mY qN) g)) ⟨$⟩ xs ≈ eB N xs * I
          right = trans (intL-pt {Θ} {XD} π (mulH {Y} (mY qN) g) xs)
            (trans (∫ᴹ-cong {Θ} π {fixH₂ {Θ} {XD} xs (mulH {Y} (mY qN) g)} {mulH {Θ} (constW {Θ} (eB N xs)) (mulH {Θ} Sz g′)}
                      (λ θ → trans (*-cong (mY-pool θ xs) refl) (*-assoc _ _ _)))
              (cmul π (eB N xs) (mulH {Θ} Sz g′)))
