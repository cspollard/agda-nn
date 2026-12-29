{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- The joint law Û of (θ , ψ , xs) with the law of the data of the model
-- and the posterior of a surrogate q = p e^{−r}: the surrogate's joint
-- law with density m_p / m_q.  Then KL (truth ‖ Û) is the mean over the
-- data of the KL divergence of the posteriors, and forgetting ψ does not
-- increase it (Processing).  The image U of Û, and the density v of the
-- truth by U.
------------------------------------------------------------------------

open import QBS.Classical using (LEM₁; lemOf)

module Stats.Pairs.HeadAtNMeanJoint (lem₁ : LEM₁) where

open import Data.Nat.Base using (ℕ)
open import Data.Product.Base using (Σ-syntax; _×_; _,_; proj₁; proj₂)
open import Function.Bundles using (_⟨$⟩_; module Func)

open import QBS.Core
open import QBS.Limits using (_×Q_; fstQ; sndQ)
open import QBS.Analysis.Lebesgue using (module Lebesgue)
open import QBS.Analysis.Omega using (module OmegaSemiring)
open import QBS.Analysis.Signed using (SubSemiring)
open import QBS.Analysis.SignedOmega using (module Bounded)
open import QBS.Continuous.Entropy using (module Entropy)
open import QBS.Continuous.ExpWeight using (module ExpWeight)
open import QBS.Continuous.FatouAux using (module FatouAux)
open import QBS.Continuous.KLDiv using (module KLDiv)
open import QBS.Continuous.LogRecip using (recC)
open import QBS.Continuous.Product using (module Product)
open import QBS.Continuous.Sample using (S)
open import QBS.Continuous.SFinite using (module SFinite)
open import QBS.Continuous.SFiniteCommute using (module SFiniteCommute)
open import QBS.Continuous.SFiniteReweight using (module SFiniteReweight)
open import QBS.Continuous.SignedExpect using (module SignedExpect)
open import QBS.Continuous.SignedInf using (module SignedInf)
open import QBS.Continuous.SignedTest using (module SignedTest)
open import QBS.Continuous.Weights using (module Weights)

open Lebesgue (lemOf lem₁) using (A)
open OmegaSemiring A using (_≈_; _≤_; _+_; _*_; 0#; 1#; refl; sym; trans; +-cong; *-cong; *-comm; *-assoc;
  *-identityˡ; *-identityʳ; zeroˡ; zeroʳ; ≤-trans; ≤-reflexive; commutativeSemiring)
open Bounded A using (Bnd; finite)
open SubSemiring finite using (Is-0; Is-1)
open Weights (lemOf lem₁) using (WQ; constW)
open SFinite (lemOf lem₁) using (XW; TQ; ∫ᴹ; ∫ᴹ-cong; ∫ᴹ-map; _≈ᴹ_; mapM; module C)
open SFiniteCommute (lemOf lem₁) using (fixH₂)
open SFiniteReweight (lemOf lem₁) using (mulH)
open Product (lemOf lem₁) using (intL; intL-pt; ∫-prod; cmul)
open FatouAux lem₁ using (addX; ∫ᴹ-addX)
open SignedTest lem₁ using (SgT; posT; negT; FinT)
open Entropy lem₁ using (densPre; logT; logPH; logNH; ∫-dens)
open KLDiv lem₁ using (KLInt; KL; KLInt-fin)
open ExpWeight lem₁ using (expWT)
open SignedExpect lem₁ using (Int; Ex)
open SignedInf lem₁ using (ι∞; _≃∞_; _≤∞_; mk≃∞; ≤∞-refl; ≤∞-trans)
open Hom using (map)
open QBS using () renaming (∣_∣ to Pt)

open import Stats.Pairs.AverageStatements lem₁
open import Stats.Pairs.AverageLemmas lem₁ using (Unit)
open import Stats.Pairs.AverageAE lem₁ using (module Marginal)
open import Stats.Pairs.AverageLog lem₁ using (module Ratio)
open import Stats.Pairs.AverageKL lem₁ using (module Step)
open import Stats.Pairs.NearLinearStatements lem₁ using (p)
open import Stats.Pairs.NearLinearHiddenStatements lem₁ using (prior)
open import Stats.Pairs.NearLinearHiddenMeanData lem₁ using (marg; marg-fst; ∫-marg)
open import Stats.Pairs.NearLinearHiddenMean lem₁ using (module At)
open import Stats.Pairs.HeadAtNMeanTilted lem₁ using (tilted)
open import Stats.Pairs.Processing lem₁ using (processing)
open import Stats.Pairs.HeadAtNStatements lem₁ using (forget; truth; IsDensity; Mass₁)
open import Algebra.Solver.Ring.NaturalCoefficients.Default commutativeSemiring

private
  bnd1 : ∀ {m} → m ≈ 1# → Bnd m
  bnd1 e = let n , h = Is-1 in n , ≤-trans (≤-reflexive e) h

module _ {Θ Ψ D : QBS S} (π : C.Pre (XW Θ)) (ρ : Hom S Θ (TQ Ψ)) (ν : C.Pre (XW D))
         (s : SgT (_×Q_ S (_×Q_ S Θ Ψ) D)) (fin : FinT s) where

  private
    Φ : QBS S
    Φ = _×Q_ S Θ Ψ

    μ : C.Pre (XW Φ)
    μ = prior π ρ ν s fin

    lik : Hom S (_×Q_ S Φ D) WQ
    lik = p {Φ} {D} μ ν s fin

  private
    -- the values of the integrands, over variables: at the given ones this is slow
    shape : ∀ {X : QBS S} (P Q : Hom S (_×Q_ S Θ X) WQ) (a b : Hom S X WQ) (g : Hom S (_×Q_ S Θ X) WQ) θ x →
      let Y = _×Q_ S Θ X in
      map (fixH₂ {Θ} {X} x (mulH {Y} Q (mulH {Y} (mulH {Y} P (mulH {Y} (_∘H_ S recH Q)
             (_∘H_ S (mulH {X} b (_∘H_ S recH a)) (sndQ S)))) g))) ⟨$⟩ θ
      ≈ (map Q ⟨$⟩ (θ , x)) * (((map P ⟨$⟩ (θ , x)) * (recC (map Q ⟨$⟩ (θ , x)) *
          ((map b ⟨$⟩ x) * recC (map a ⟨$⟩ x)))) * (map g ⟨$⟩ (θ , x)))
    shape P Q a b g θ x = refl

    shape′ : ∀ {X : QBS S} (P g : Hom S (_×Q_ S Θ X) WQ) θ x →
      map (fixH₂ {Θ} {X} x (mulH {_×Q_ S Θ X} P g)) ⟨$⟩ θ ≈ (map P ⟨$⟩ (θ , x)) * (map g ⟨$⟩ (θ , x))
    shape′ P g θ x = refl

  module Joint (r : SgT (_×Q_ S Φ D)) (fr : FinT r) (norm : Normalised {Φ} {D} μ ν lik r fr) (N : ℕ) where

    open Marginal {Φ} {D} μ ν lik r fr norm N
    open Ratio {Φ} {D} μ ν lik r fr norm N
    open Step {Φ} {D} μ ν lik r fr norm N using (∫L-K)
    open At π ρ ν s fin processing r fr norm N using (mY; mY-at; ratioD; ṽ)

    private
      Y : QBS S
      Y = _×Q_ S Θ XD

      fg : Hom S XN Y
      fg = forget π ρ ν s fin N

    ût : Hom S XN WQ
    ût = mulH {XN} qN (_∘H_ S ρd (sndQ S))

    Û : C.Pre (XW XN)
    Û = densPre {XN} base ût

    U : C.Pre (XW Y)
    U = mapM {XN} {Y} fg Û

    private
      ∫Û : ∀ h → ∫ᴹ {XN} Û h ≈ ∫ᴹ {XD} V (intL {Φ} {XD} μ (mulH {XN} ût h))
      ∫Û h = trans (∫-dens {XN} base ût h) (∫-prod {Φ} {XD} μ V (mulH {XN} ût h))

      -- ∫ (f (θ , ψ , xs) g θ) dμ = ∫ (∫ f dρθ) g θ dπ
      split-ψ : ∀ (f : Hom S Φ WQ) (g : Hom S Θ WQ) →
        ∫ᴹ {Φ} μ (mulH {Φ} f (_∘H_ S g (fstQ S))) ≈ ∫ᴹ {Θ} π (mulH {Θ} (marg π ρ f) g)
      split-ψ f g = trans (∫-marg π ρ (mulH {Φ} f (_∘H_ S g (fstQ S))))
        (∫ᴹ-cong {Θ} π {marg π ρ (mulH {Φ} f (_∘H_ S g (fstQ S)))} {mulH {Θ} (marg π ρ f) g} (marg-fst π ρ f g))

      -- the same with mY, at one data set
      split-Y : ∀ (f : Hom S XN WQ) (g : Hom S Y WQ) xs →
        ∫ᴹ {Φ} μ (mulH {Φ} (fixH₂ {Φ} {XD} xs f) (_∘H_ S (fixH₂ {Θ} {XD} xs g) (fstQ S)))
        ≈ ∫ᴹ {Θ} π (mulH {Θ} (fixH₂ {Θ} {XD} xs (mY f)) (fixH₂ {Θ} {XD} xs g))
      split-Y f g xs = trans (split-ψ (fixH₂ {Φ} {XD} xs f) (fixH₂ {Θ} {XD} xs g))
        (∫ᴹ-cong {Θ} π {mulH {Θ} (marg π ρ (fixH₂ {Φ} {XD} xs f)) (fixH₂ {Θ} {XD} xs g)}
           {mulH {Θ} (fixH₂ {Θ} {XD} xs (mY f)) (fixH₂ {Θ} {XD} xs g)} (λ θ → *-cong (sym (mY-at f θ xs)) refl))

    abstract
      -- the integral of U, with ψ integrated out
      ∫U : ∀ g → ∫ᴹ {Y} U g ≈ ∫ᴹ {XD} V (mulH {XD} ρd (intL {Θ} {XD} π (mulH {Y} (mY qN) g)))
      ∫U g = trans (∫ᴹ-map {XN} {Y} fg Û g) (trans (∫Û (_∘H_ S g fg))
        (∫ᴹ-cong {XD} V {intL {Φ} {XD} μ (mulH {XN} ût (_∘H_ S g fg))}
           {mulH {XD} ρd (intL {Θ} {XD} π (mulH {Y} (mY qN) g))} pointwise))
        where
        pointwise : ∀ xs → map (intL {Φ} {XD} μ (mulH {XN} ût (_∘H_ S g fg))) ⟨$⟩ xs
                           ≈ map (mulH {XD} ρd (intL {Θ} {XD} π (mulH {Y} (mY qN) g))) ⟨$⟩ xs
        pointwise xs = trans (intL-pt {Φ} {XD} μ (mulH {XN} ût (_∘H_ S g fg)) xs)
          (trans (∫ᴹ-cong {Φ} μ {fixH₂ {Φ} {XD} xs (mulH {XN} ût (_∘H_ S g fg))}
              {mulH {Φ} (constW {Φ} (map ρd ⟨$⟩ xs))
                 (mulH {Φ} (fixH₂ {Φ} {XD} xs qN) (_∘H_ S (fixH₂ {Θ} {XD} xs g) (fstQ S)))}
              (λ φ → solve 3 (λ a c b → (a :* c) :* b := c :* (a :* b)) refl
                 (map qN ⟨$⟩ (φ , xs)) (map ρd ⟨$⟩ xs) (map g ⟨$⟩ (proj₁ φ , xs))))
            (trans (cmul μ (map ρd ⟨$⟩ xs)
                      (mulH {Φ} (fixH₂ {Φ} {XD} xs qN) (_∘H_ S (fixH₂ {Θ} {XD} xs g) (fstQ S))))
              (*-cong refl (trans (split-Y qN g xs) (sym (intL-pt {Θ} {XD} π (mulH {Y} (mY qN) g) xs))))))

      -- the density of the truth by Û
      full : ∀ g → ∫ᴹ {XN} (densPre {XN} Û ρX) g ≈ ∫ᴹ {XN} J g
      full g = trans (∫-dens {XN} Û ρX g) (trans (∫Û (mulH {XN} ρX g))
        (trans (ae-eq (intL {Φ} {XD} μ (mulH {XN} ût (mulH {XN} ρX g))) (w g) units zero-m) (sym (∫J g))))
        where
        units : ∀ xs → Unit (m xs) → Unit (n xs) →
          map (intL {Φ} {XD} μ (mulH {XN} ût (mulH {XN} ρX g))) ⟨$⟩ xs ≈ map (w g) ⟨$⟩ xs
        units xs um un = trans (intL-pt {Φ} {XD} μ (mulH {XN} ût (mulH {XN} ρX g)) xs)
          (trans (∫ᴹ-cong {Φ} μ {fixH₂ {Φ} {XD} xs (mulH {XN} ût (mulH {XN} ρX g))}
                    {fixH₂ {Φ} {XD} xs (mulH {XN} pN g)} (λ φ → at φ))
            (sym (intL-pt {Φ} {XD} μ (mulH {XN} pN g) xs)))
          where
          at : ∀ φ → map (mulH {XN} ût (mulH {XN} ρX g)) ⟨$⟩ (φ , xs) ≈ map (mulH {XN} pN g) ⟨$⟩ (φ , xs)
          at φ = trans (solve 7 (λ q m rn e n rm g →
                     (q :* (m :* rn)) :* ((e :* (n :* rm)) :* g) := ((q :* e) :* g) :* ((m :* rm) :* (n :* rn))) refl
                     (map qN ⟨$⟩ (φ , xs)) (m xs) (recC (n xs)) (map (expWT (sumr r N)) ⟨$⟩ (φ , xs))
                     (n xs) (recC (m xs)) (map g ⟨$⟩ (φ , xs)))
            (trans (*-cong (*-cong (tilt (φ , xs)) refl) (trans (*-cong um un) (*-identityˡ _))) (*-identityʳ _))

        zero-m : ∀ xs → m xs ≈ 0# →
          map (intL {Φ} {XD} μ (mulH {XN} ût (mulH {XN} ρX g))) ⟨$⟩ xs ≈ map (w g) ⟨$⟩ xs
        zero-m xs m0 = trans (intL-pt {Φ} {XD} μ (mulH {XN} ût (mulH {XN} ρX g)) xs)
          (trans (∫ᴹ-cong {Φ} μ {fixH₂ {Φ} {XD} xs (mulH {XN} ût (mulH {XN} ρX g))}
                    {mulH {Φ} (constW {Φ} (m xs)) (mulH {Φ} (fixH₂ {Φ} {XD} xs qN)
                       (mulH {Φ} (constW {Φ} (recC (n xs))) (fixH₂ {Φ} {XD} xs (mulH {XN} ρX g))))}
                    (λ φ → solve 4 (λ q m rn h → (q :* (m :* rn)) :* h := m :* (q :* (rn :* h))) refl
                       (map qN ⟨$⟩ (φ , xs)) (m xs) (recC (n xs)) (map (mulH {XN} ρX g) ⟨$⟩ (φ , xs))))
            (trans (cmul μ (m xs) (mulH {Φ} (fixH₂ {Φ} {XD} xs qN)
                       (mulH {Φ} (constW {Φ} (recC (n xs))) (fixH₂ {Φ} {XD} xs (mulH {XN} ρX g)))))
              (trans (trans (*-cong m0 refl) (zeroˡ _)) (sym (w-zero g xs m0)))))

      Û-mass : ∫ᴹ {XN} Û (constW {XN} 1#) ≈ 1#
      Û-mass = trans (∫Û (constW {XN} 1#))
        (trans (ae-eq (intL {Φ} {XD} μ (mulH {XN} ût (constW {XN} 1#))) Mp units zero-m) Mp-mass)
        where
        value : ∀ xs → map (intL {Φ} {XD} μ (mulH {XN} ût (constW {XN} 1#))) ⟨$⟩ xs ≈ (m xs * recC (n xs)) * n xs
        value xs = trans (intL-pt {Φ} {XD} μ (mulH {XN} ût (constW {XN} 1#)) xs)
          (trans (∫ᴹ-cong {Φ} μ {fixH₂ {Φ} {XD} xs (mulH {XN} ût (constW {XN} 1#))}
                    {mulH {Φ} (constW {Φ} (m xs * recC (n xs))) (fixH₂ {Φ} {XD} xs qN)}
                    (λ φ → trans (*-identityʳ _) (*-comm _ _)))
            (trans (cmul μ (m xs * recC (n xs)) (fixH₂ {Φ} {XD} xs qN)) (*-cong refl (sym (Mq-pt xs)))))

        units : ∀ xs → Unit (m xs) → Unit (n xs) →
          map (intL {Φ} {XD} μ (mulH {XN} ût (constW {XN} 1#))) ⟨$⟩ xs ≈ m xs
        units xs um un = trans (value xs)
          (trans (solve 3 (λ m r n → (m :* r) :* n := m :* (n :* r)) refl (m xs) (recC (n xs)) (n xs))
            (trans (*-cong refl un) (*-identityʳ _)))

        zero-m : ∀ xs → m xs ≈ 0# → map (intL {Φ} {XD} μ (mulH {XN} ût (constW {XN} 1#))) ⟨$⟩ xs ≈ m xs
        zero-m xs m0 = trans (value xs)
          (trans (*-cong (trans (*-cong m0 refl) (zeroˡ _)) refl) (trans (zeroˡ _) (sym m0)))

      U-mass : Mass₁ {Y} U
      U-mass = trans (∫ᴹ-map {XN} {Y} fg Û (constW {Y} 1#))
        (trans (∫ᴹ-cong {XN} Û {_∘H_ S (constW {Y} 1#) fg} {constW {XN} 1#} (λ _ → refl)) Û-mass)

      J-mass : ∫ᴹ {XN} J (constW {XN} 1#) ≈ 1#
      J-mass = trans (∫ᴹ-cong {XN} J {constW {XN} 1#} {_∘H_ S (constW {XD} 1#) (sndQ S)} (λ _ → refl))
        (trans (∫J-data (constW {XD} 1#))
          (trans (∫ᴹ-cong {XD} V {mulH {XD} Mp (constW {XD} 1#)} {Mp} (λ _ → *-identityʳ _)) Mp-mass))

      -- ṽ is the density of the truth by U
      dens : ∀ g → ∫ᴹ {Y} U (mulH {Y} ṽ g) ≈ ∫ᴹ {XN} J (_∘H_ S g fg)
      dens g = trans (∫U (mulH {Y} ṽ g))
        (trans (ae-eq (mulH {XD} ρd (intL {Θ} {XD} π (mulH {Y} (mY qN) (mulH {Y} ṽ g)))) (w (_∘H_ S g fg)) units zero-m)
          (sym (∫J (_∘H_ S g fg))))
        where
        lhs rhs : Hom S XD WQ
        lhs = mulH {XD} ρd (intL {Θ} {XD} π (mulH {Y} (mY qN) (mulH {Y} ṽ g)))
        rhs = w (_∘H_ S g fg)

        rhs-val : ∀ xs → map rhs ⟨$⟩ xs ≈
          ∫ᴹ {Θ} π (mulH {Θ} (fixH₂ {Θ} {XD} xs (mY pN)) (fixH₂ {Θ} {XD} xs g))
        rhs-val xs = trans (intL-pt {Φ} {XD} μ (mulH {XN} pN (_∘H_ S g fg)) xs)
          (trans (∫ᴹ-cong {Φ} μ {fixH₂ {Φ} {XD} xs (mulH {XN} pN (_∘H_ S g fg))}
                    {mulH {Φ} (fixH₂ {Φ} {XD} xs pN) (_∘H_ S (fixH₂ {Θ} {XD} xs g) (fstQ S))} (λ _ → refl))
            (split-Y pN g xs))

        zero-m : ∀ xs → m xs ≈ 0# → map lhs ⟨$⟩ xs ≈ map rhs ⟨$⟩ xs
        zero-m xs m0 = trans (trans (*-cong (trans (*-cong m0 refl) (zeroˡ _)) refl) (zeroˡ _))
          (sym (w-zero (_∘H_ S g fg) xs m0))

        units : ∀ xs → Unit (m xs) → Unit (n xs) → map lhs ⟨$⟩ xs ≈ map rhs ⟨$⟩ xs
        units xs um un = trans (*-cong refl (intL-pt {Θ} {XD} π (mulH {Y} (mY qN) (mulH {Y} ṽ g)) xs))
          (trans (tilted π ρ (fixH₂ {Φ} {XD} xs pN) (fixH₂ {Φ} {XD} xs qN) (fixH₂ {Φ} {XD} xs (expWT (sumr r N)))
              (λ φ → tilt (φ , xs)) (m xs) (n xs) (Mp-pt xs) (Mq-pt xs) um un
              (fixH₂ {Θ} {XD} xs (mY pN)) (fixH₂ {Θ} {XD} xs (mY qN)) (fixH₂ {Θ} {XD} xs g)
              (fixH₂ {Θ} {XD} xs (mulH {Y} (mY qN) (mulH {Y} ṽ g)))
              (fixH₂ {Θ} {XD} xs (mulH {Y} (mY pN) g))
              (λ θ → mY-at pN θ xs) (λ θ → mY-at qN θ xs) (λ θ → shape (mY pN) (mY qN) Mp Mq g θ xs) (λ θ → shape′ (mY pN) g θ xs))
            (trans (∫ᴹ-cong {Θ} π {fixH₂ {Θ} {XD} xs (mulH {Y} (mY pN) g)}
                      {mulH {Θ} (fixH₂ {Θ} {XD} xs (mY pN)) (fixH₂ {Θ} {XD} xs g)} (λ _ → refl))
              (sym (rhs-val xs))))

      density : IsDensity {Y} (truth π ρ ν s fin N) U ṽ
      density g = trans (∫-dens {Y} U ṽ g) (trans (dens g) (sym (∫ᴹ-map {XN} {Y} fg J g)))

      mean-value : (t : StepThree {Φ} {D} μ ν lik r fr N) (i : KLInt {XN} Û ρX) →
        KL {XN} Û ρX i ≃∞ ι∞ (meanKL {Φ} {D} μ ν lik r fr N t)
      mean-value t i = mk≃∞ 0# Is-0 (+-cong (trans (+-cong (full lPr) neg-mean)
          (trans crossed (+-cong pos-mean (sym (full lNr))))) refl)
        where
        pos-mean : ∫ᴹ {XN} J λ⁺ ≈ ∫ᴹ {XD} L (posT (klT {Φ} {D} μ ν lik r fr N))
        pos-mean = trans (sym (∫L-K λ⁺)) (∫ᴹ-cong {XD} L (λ _ → refl))

        neg-mean : ∫ᴹ {XD} L (negT (klT {Φ} {D} μ ν lik r fr N)) ≈ ∫ᴹ {XN} J λ⁻
        neg-mean = trans (∫ᴹ-cong {XD} L (λ _ → refl)) (∫L-K λ⁻)

        crossed : ∫ᴹ {XN} J lPr + ∫ᴹ {XN} J λ⁻ ≈ ∫ᴹ {XN} J λ⁺ + ∫ᴹ {XN} J lNr
        crossed = trans (sym (∫ᴹ-addX {XN} J lPr λ⁻)) (trans (∫J (addX {XN} lPr λ⁻))
          (trans (ae-eq (w (addX {XN} lPr λ⁻)) (w (addX {XN} λ⁺ lNr)) units zero-m)
            (trans (sym (∫J (addX {XN} λ⁺ lNr))) (∫ᴹ-addX {XN} J λ⁺ lNr))))
          where
          units : ∀ xs → Unit (m xs) → Unit (n xs) →
            map (w (addX {XN} lPr λ⁻)) ⟨$⟩ xs ≈ map (w (addX {XN} λ⁺ lNr)) ⟨$⟩ xs
          units xs um un = trans (intL-pt {Φ} {XD} μ (mulH {XN} pN (addX {XN} lPr λ⁻)) xs)
            (trans (∫ᴹ-cong {Φ} μ {fixH₂ {Φ} {XD} xs (mulH {XN} pN (addX {XN} lPr λ⁻))}
                      {fixH₂ {Φ} {XD} xs (mulH {XN} pN (addX {XN} λ⁺ lNr))}
                      (λ φ → *-cong refl (log-ratio φ xs um un)))
              (sym (intL-pt {Φ} {XD} μ (mulH {XN} pN (addX {XN} λ⁺ lNr)) xs)))

          zero-m : ∀ xs → m xs ≈ 0# → map (w (addX {XN} lPr λ⁻)) ⟨$⟩ xs ≈ map (w (addX {XN} λ⁺ lNr)) ⟨$⟩ xs
          zero-m xs m0 = trans (w-zero (addX {XN} lPr λ⁻) xs m0) (sym (w-zero (addX {XN} λ⁺ lNr) xs m0))

      j : KLInt {Y} U ṽ
      j = KLInt-fin {Y} U ṽ (bnd1 U-mass)

      -- forgetting ψ
      KL-U : (t : StepThree {Φ} {D} μ ν lik r fr N) → KL {Y} U ṽ j ≤∞ ι∞ (meanKL {Φ} {D} μ ν lik r fr N t)
      KL-U t = ≤∞-trans (processing {XN} {Y} fg Û ρX ṽ Û-mass mass-ρ image i j) (≤∞-refl (mean-value t i))
        where
        i : KLInt {XN} Û ρX
        i = KLInt-fin {XN} Û ρX (bnd1 Û-mass)

        mass-ρ : ∫ᴹ {XN} Û ρX ≈ 1#
        mass-ρ = trans (∫ᴹ-cong {XN} Û {ρX} {mulH {XN} ρX (constW {XN} 1#)} (λ _ → sym (*-identityʳ _)))
          (trans (sym (∫-dens {XN} Û ρX (constW {XN} 1#))) (trans (full (constW {XN} 1#)) J-mass))

        image : _≈ᴹ_ {Y} (densPre {Y} U ṽ) (mapM {XN} {Y} fg (densPre {XN} Û ρX))
        image g = trans (∫-dens {Y} U ṽ g) (trans (dens g)
          (trans (sym (full (_∘H_ S g fg))) (sym (∫ᴹ-map {XN} {Y} fg (densPre {XN} Û ρX) g))))
