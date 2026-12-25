{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- Approximately equal sums of statistics give approximately equal
-- posteriors.
--
-- The model is an exponential family over Θ, as in Stats.Pairs.Theorem:
-- natural parameter η : Θ → Sgᵏ, log-partition A, finite at every θ.
-- A prior is any s-finite measure on Θ.  t, s : Fin N → Sgᵏ are two
-- samples of the statistic, of the same size.
--
--   BoundedParameter H   Σⱼ ∣ ηⱼ(θ) ∣ ≤ H at every θ
--   evidence μ t         ∫ likelihood of t dμ
--   posterior μ t n      the prior reweighted by the likelihood of t (the
--                        product over the draws) and normalised by n: the
--                        measure that SamePosterior compares
--   KLBound P Q c        there is a density of P against Q, and
--                        KL(P ‖ Q) ≤ c with it
--   PosteriorsWithin μ t s c   the evidence of s is positive and finite,
--                        both samples have a normaliser, and for all
--                        normalisers KL(P_t ‖ P_s) ≤ c and KL(P_s ‖ P_t) ≤ c
--
--   exponent-close       if ∣ (Σᵢ tᵢ − Σᵢ sᵢ)ⱼ ∣ ≤ δ for all j, the
--                        exponents ⟨Σ t, η(θ)⟩ − N A(θ) of the two
--                        likelihoods differ by at most H · δ
--   posterior-close      then, if the evidence of t is positive and finite,
--                        PosteriorsWithin μ t s (H δ + H δ), that is 2 H δ
--   PosteriorsWithin-mono, pairPrior-evidence   a weaker bound holds too;
--                        under δ_θ₀ + δ_θ₁ the evidence of every sample is
--                        positive and finite
--   contrast-close       without any bound on η: the log-likelihood
--                        ratios ⟨η(θ₀) − η(θ₁), Σ t⟩ and
--                        ⟨η(θ₀) − η(θ₁), Σ s⟩ differ by at most
--                        δ · Σⱼ ∣ η(θ₀) − η(θ₁) ∣ⱼ
--
-- 0 ≤ δ is assumed: for k = 0 the hypothesis on the sums says nothing.
--
-- Route.  The exponents differ by ⟨Σ t − Σ s, η(θ)⟩.  qbs's ExpSieve
-- turns this into a KL bound for the reweightings by e^{exponent}
-- (partition-pos-bnd, Normalised), and the product likelihood of the
-- data is that weight (likData-factor).
--
-- Excluded middle (lem₁) comes from qbs.
------------------------------------------------------------------------

open import QBS.Classical using (LEM₁; lemOf)

module Stats.Pairs.Approximate (lem₁ : LEM₁) where

open import Data.Fin.Base using (Fin; toℕ)
open import Data.Nat.Base using (ℕ)
open import Data.Product.Base using (Σ-syntax; _×_; _,_; proj₁; proj₂)
open import Function.Bundles using (_⟨$⟩_)
open import Level using () renaming (suc to lsuc; zero to 0ℓ)
open import Relation.Binary.Bundles using (Setoid)
open import Algebra.Bundles using (CommutativeRing)

open import QBS.Core
open import QBS.Analysis.Lebesgue using (module Lebesgue)
open import QBS.Analysis.Omega using (module OmegaSemiring)
open import QBS.Analysis.LowerReals using (Cut; ⊕-inl; module _⊑_)
open import QBS.Analysis.LowerRealsNear using (BndQ)
import QBS.Analysis.LowerInverse as LI
open import QBS.Analysis.RationalLemmas using (<-irrefl) renaming (≃-refl to ≃ℚ-refl)
open import QBS.Analysis.ExpFamAlg using (module ExpFamAlg)
open import QBS.Analysis.Signed using (SubSemiring)
open import QBS.Analysis.SgLinAlg using (module SgLinAlg)
open import QBS.Analysis.SignedOmega using (module Bounded)
open import QBS.Continuous.LebesgueShiftAlg using (module LebesgueShiftAlg)
open import QBS.Continuous.Sample using (S)
open import QBS.Continuous.Weights using (module Weights)
open import QBS.Continuous.SFinite using (module SFinite)
open import QBS.Continuous.SFiniteIncl using (module SFiniteIncl)
open import QBS.Continuous.SFiniteNorm using (module SFiniteNorm)
open import QBS.Continuous.SFiniteReweight using (module SFiniteReweight)
open import QBS.Continuous.SFiniteSum using (module SFiniteSum)
open import QBS.Continuous.SignedInf using (module SignedInf)
open import QBS.Continuous.SignedLog using (module SignedLog)
open import QBS.Continuous.SignedOrderTotal using (module SignedOrderTotal)
open import QBS.Continuous.SignedTest using (module SignedTest)
open import QBS.Continuous.KLDiv using (module KLDiv)
open import QBS.Continuous.Entropy using (module Entropy)
open import QBS.Continuous.ExpWeight using (module ExpWeight)
open import QBS.Continuous.ExpFamilyPost using (module ExpFamilyPost)
open import QBS.Continuous.ExpFamilyPostAux using (module ExpFamilyPostAux)
open import QBS.Continuous.ExpSieve using (module ExpSieve)
open import QBS.Inference.PosteriorContrast using (module PosteriorContrast)
open import QBS.Reals.SignedInstance using (module SignedInstance)

private
  lem = lemOf lem₁
  A = Lebesgue.A lem

open OmegaSemiring A using (_≈_; _*_; _+_; 1#; refl; sym; trans; *-cong; +-cong; *-identityʳ)
open Bounded A using (Sg; _≃_; _+S_; _*S_; -S_; 0S; 1S; signedRing; finite; ≃-refl; ≃-sym; ≃-trans; +S-cong)
open SgLinAlg signedRing using (Vec; _·_; Σ-cong)
open ExpFamAlg signedRing using (sumV; scaleA)
open SignedTest lem₁ using (SgT; FinT; FinTs)
open SignedOrderTotal lem₁ using (_≤S_; mk≤S; ≤S-stable)
open SignedInstance lem₁ using () renaming (isOrderedHeytingField to F; isPseudoOrderedLattice to L)
open Weights lem using (WQ; constW)
open SFinite lem using (module C; XW; _≈ᴹ_; ∫ᴹ; ∫ᴹ-cong)
open C using (Pre)
open SFiniteReweight lem using (reweightPre; mulH; ∫ᴹ-reweight)
open SFiniteSum lem using (scalePre; ∫ᴹ-scale)
open SFiniteNorm lem using (normPre; massP; ∫-normPre; inv-resp; inv-ok)
open SFiniteIncl lem using (ιPre)
open SignedInf lem₁ using (mk≤∞; mk≃∞; _≃∞_; _≤∞_; ι∞; ≃∞-sym; ≤∞-refl; ≤∞-trans)
open SignedLog lem₁ using (PosQ)
open Entropy lem₁ using (densPre; ∫-dens)
open KLDiv lem₁ using (KLInt; KL)
open ExpWeight lem₁ using (expW; expWT; atSg; expW-pos; expW-fin)
open LebesgueShiftAlg lem using (bnd-rat)
open ExpFamilyPost lem₁ using (module Posteriors)
open ExpFamilyPostAux lem₁ using (reweight-cong; expWT-at)
open ExpSieve lem₁ using (partition-pos-bnd; module Normalised)
open PosteriorContrast lem₁ using (posteriorOf; Δη; pairPrior; ∫-pairPrior)
open Hom

open import Data.Real.Abstract.Field.Structures using (module IsOrderedHeytingField)
open IsOrderedHeytingField F
  using (_≤_; ≤-refl; ≤-trans; ≤-respˡ-≈; ≤-respʳ-≈; isCommutativeRing)
  renaming (_-_ to _−_; refl to ≃F-refl)
open import Data.Real.Abstract.Archimedean F using (fromℕ)
open import Data.Real.Abstract.Field.Abs F L using (∣_∣; ∣∣≤-resp-≈; x≤∣x∣; ∣x-y∣≈∣y-x∣)
open import Data.Real.Abstract.Field.Properties F using (+-mono-≤)
open import Data.Real.Abstract.Series.Base F L using (Σ[<_]_; Σ--) renaming (Σ-cong to Σ<-cong)
open import Upstream.Series.Base F L using (Σ-weighted≤)

open import Stats.Pairs.Coordinates lem₁ using (ext; ext-toℕ; ≡⇒≃; all-fin; Σ-ext)

private
  module R = CommutativeRing signedRing

  CR : CommutativeRing (lsuc 0ℓ) (lsuc 0ℓ)
  CR = record { isCommutativeRing = isCommutativeRing }

open import Data.Real.Abstract.Solver.Ring CR

private
  distrib-minus : ∀ x a b → (x *S (a − b)) ≃ ((x *S a) − (x *S b))
  distrib-minus x a b = solve 3 (λ x a b → x :* (a :- b) := x :* a :- x :* b) ≃F-refl x a b

  minus-plus : ∀ x y → ((x − y) +S y) ≃ x
  minus-plus x y = solve 2 (λ x y → (x :- y) :+ y := x) ≃F-refl x y

------------------------------------------------------------------------
-- Dot products

private
  -- the dot product of qbs, as a sum over the coordinates of UAT
  dot-Σ : ∀ {k} (a e : Vec k) → (a · e) ≃ (Σ[< k ] (λ i → ext e i *S ext a i))
  dot-Σ {k} a e = ≃-sym (≃-trans (Σ<-cong k (λ i → R.*-comm (ext e i) (ext a i)))
    (≃-trans (Σ-ext (ext a) e) (Σ-cong k (λ i → R.*-cong (≡⇒≃ (ext-toℕ a i)) ≃-refl))))

  dot-diff : ∀ {k} (a b e : Vec k) →
             (Σ[< k ] (λ i → ext e i *S (ext a i − ext b i))) ≃ ((a · e) − (b · e))
  dot-diff {k} a b e = ≃-trans
    (Σ<-cong k (λ i → distrib-minus (ext e i) (ext a i) (ext b i)))
    (≃-trans (Σ-- (λ i → ext e i *S ext a i) (λ i → ext e i *S ext b i) k)
      (+S-cong (≃-sym (dot-Σ a e)) (R.-‿cong (≃-sym (dot-Σ b e)))))

-- Coordinatewise close vectors have close dot products with e.
dot-close : ∀ {k} (a b e : Vec k) {δ C : Sg} → 0S ≤ δ → (∀ j → ∣ a j − b j ∣ ≤ δ) →
            (Σ[< k ] (λ i → ∣ ext e i ∣)) ≤ C → ∣ (a · e) − (b · e) ∣ ≤ (C *S δ)
dot-close {k} a b e {δ} 0≤δ close bound = ∣∣≤-resp-≈ (dot-diff a b e)
  (Σ-weighted≤ k {ext e} {λ i → ext a i − ext b i} bound 0≤δ (all-fin _ (λ j →
    ∣∣≤-resp-≈ (+S-cong (≃-sym (≡⇒≃ (ext-toℕ a j))) (R.-‿cong (≃-sym (≡⇒≃ (ext-toℕ b j))))) (close j))))

------------------------------------------------------------------------
-- Transport of cuts and measures along equality

private
  PosQ-resp : ∀ {x y : Cut} → x ≈ y → PosQ x → PosQ y
  PosQ-resp e (q , 0<q , m) = q , 0<q , _⊑_.ap (proj₁ e) q m

  BndQ-resp : ∀ {x y : Cut} → x ≈ y → BndQ x → BndQ y
  BndQ-resp e (M , h) = M , λ r m → h r (_⊑_.ap (proj₂ e) r m)

  normaliser : ∀ (z : Cut) → PosQ z → BndQ z → Σ[ n ∈ Cut ] (z * n ≈ 1#)
  normaliser z pos (M , h) = LI.invC z , inv-ok z pos (M , λ m → <-irrefl ≃ℚ-refl (h M m))

------------------------------------------------------------------------
-- KL bounds between measures

record KLBound {Θ : QBS S} (P Q : Pre (XW Θ)) (c : Sg) : Set₁ where
  field
    density    : Hom S Θ WQ
    is-density : _≈ᴹ_ {Θ} (densPre Q density) P
    integrable : KLInt Q density
    bound      : KL Q density integrable ≤∞ ι∞ c

private
  KLBound-resp : ∀ {Θ : QBS S} {P P′ Q Q′ : Pre (XW Θ)} {c} → _≈ᴹ_ {Θ} P P′ → _≈ᴹ_ {Θ} Q Q′ →
                 KLBound P Q c → KLBound P′ Q′ c
  KLBound-resp {Θ} {P} {P′} {Q} {Q′} {c} eP eQ b = record
    { density    = p
    ; is-density = λ f → trans (sym (dens f)) (trans (is-density f) (eP f))
    ; integrable = int′
    ; bound      = ≤∞-trans {KL Q′ p int′} {KL Q p integrable} {ι∞ c}
        (≤∞-refl {KL Q′ p int′} {KL Q p integrable} (≃∞-sym {KL Q p integrable} {KL Q′ p int′} same)) bound
    }
    where
    open KLBound b renaming (density to p)

    dens : _≈ᴹ_ {Θ} (densPre Q p) (densPre Q′ p)
    dens f = trans (∫-dens Q p f) (trans (eQ (mulH {Θ} p f)) (sym (∫-dens Q′ p f)))

    int′ : KLInt Q′ p
    int′ = proj₁ integrable ,
           OmegaSemiring.≤-trans A (OmegaSemiring.≤-reflexive A (sym (dens _))) (proj₂ integrable)

    same : KL Q p integrable ≃∞ KL Q′ p int′
    same = mk≃∞ (OmegaSemiring.0# A) (SubSemiring.Is-0 finite)
      (OmegaSemiring.+-cong A (OmegaSemiring.+-cong A (dens _) (sym (dens _))) refl)

private
  KLBound-mono : ∀ {Θ : QBS S} {P Q : Pre (XW Θ)} {c c′} → c ≤S c′ → KLBound P Q c → KLBound P Q c′
  KLBound-mono {Θ} {P} {Q} {c} {c′} (mk≤S w wf le) b = record
    { density    = density
    ; is-density = is-density
    ; integrable = integrable
    ; bound      = ≤∞-trans {KL Q density integrable} {ι∞ c} {ι∞ c′} bound (mk≤∞ w wf le)
    }
    where open KLBound b

------------------------------------------------------------------------
-- The model

module _ {Θ : QBS S} {k : ℕ} (η : Fin k → SgT Θ) (A-stat : SgT Θ) (finη : FinTs η) (finA : FinT A-stat) where

  private
    CarrierΘ = Setoid.Carrier (QBS.Carrier Θ)

    Prior : Set₁
    Prior = C.Pre (XW Θ)

    module P (μ : Prior) = Posteriors {Θ} μ η A-stat finη finA

    ηAt : CarrierΘ → Vec k
    ηAt θ j = atSg (η j) (finη j) θ

  -- The statements

  BoundedParameter : ℕ → Set (lsuc 0ℓ)
  BoundedParameter H = ∀ θ → (Σ[< k ] (λ i → ∣ ext (ηAt θ) i ∣)) ≤ fromℕ H

  evidence : ∀ {N} → Prior → (Fin N → Vec k) → Cut
  evidence μ t = massP (posteriorOf {Θ} η A-stat finη finA μ t)

  posterior : ∀ {N} (μ : Prior) (t : Fin N → Vec k) n → evidence μ t * n ≈ 1# → Pre (XW Θ)
  posterior μ t n hn = ιPre (normPre (posteriorOf {Θ} η A-stat finη finA μ t) n hn)

  -- for all normalisers, KL both ways is at most c
  BothWays : ∀ {N} → Prior → (t s : Fin N → Vec k) → Sg → Set₁
  BothWays μ t s c = ∀ (nt ns : Cut) (ht : evidence μ t * nt ≈ 1#) (hs : evidence μ s * ns ≈ 1#) →
    KLBound {Θ} (posterior μ t nt ht) (posterior μ s ns hs) c ×
    KLBound {Θ} (posterior μ s ns hs) (posterior μ t nt ht) c

  -- The evidence of s is positive and finite, both samples have a
  -- normaliser, and the posteriors are within c in KL, both ways.
  PosteriorsWithin : ∀ {N} → Prior → (t s : Fin N → Vec k) → Sg → Set₁
  PosteriorsWithin μ t s c =
    (PosQ (evidence μ s) × BndQ (evidence μ s)) ×
    ((Σ[ n ∈ Cut ] (evidence μ t * n ≈ 1#)) × (Σ[ n ∈ Cut ] (evidence μ s * n ≈ 1#))) ×
    BothWays μ t s c

  ----------------------------------------------------------------------
  -- Proofs

  private
    lik : ∀ {N} (μ : Prior) (t : Fin N → Vec k) → SgT Θ
    lik μ t = P.likTest μ t

    lik-fin : ∀ {N} (μ : Prior) (t : Fin N → Vec k) → FinT (lik μ t)
    lik-fin {N} μ t = P.priorTest-fin μ (_ , N)

    -- the likelihood of the data is e^{exponent}
    evidence-is : ∀ {N} μ (t : Fin N → Vec k) → evidence μ t ≈ ∫ᴹ {Θ} μ (expWT (lik μ t))
    evidence-is μ t = trans (∫ᴹ-reweight {Θ} (P.likData μ t) μ (constW {Θ} 1#))
      (∫ᴹ-cong {Θ} μ {mulH {Θ} (P.likData μ t) (constW {Θ} 1#)} {expWT (lik μ t)}
        (λ θ → trans (*-identityʳ _) (P.likData-factor μ t θ)))

    weighted : ∀ {N} μ (t : Fin N → Vec k) →
               _≈ᴹ_ {Θ} (reweightPre (expWT (lik μ t)) μ) (posteriorOf {Θ} η A-stat finη finA μ t)
    weighted μ t = reweight-cong {Θ} {expWT (lik μ t)} {P.likData μ t} μ (λ θ → sym (P.likData-factor μ t θ))

    posterior-is : ∀ {N} μ (t : Fin N → Vec k) n (hn : evidence μ t * n ≈ 1#) →
                   _≈ᴹ_ {Θ} (scalePre {Θ} n (reweightPre (expWT (lik μ t)) μ)) (posterior μ t n hn)
    posterior-is μ t n hn f = trans (∫ᴹ-scale {Θ} n (reweightPre (expWT (lik μ t)) μ) f)
      (trans (*-cong refl (weighted μ t f)) (sym (∫-normPre (posteriorOf {Θ} η A-stat finη finA μ t) n hn f)))

  private
    Δ : CarrierΘ → CarrierΘ → Vec k
    Δ = Δη {Θ} η A-stat finη finA

    ·-comm : ∀ (a b : Vec k) → (a · b) ≃ (b · a)
    ·-comm a b = Σ-cong k (λ i → R.*-comm (a i) (b i))

    -- the exponent of the likelihood at θ
    exponent-at : ∀ {N} μ (t : Fin N → Vec k) θ →
                  atSg (lik μ t) (lik-fin μ t) θ ≃ ((sumV t · ηAt θ) +S (-S (scaleA N 1S *S P.AAt μ θ)))
    exponent-at {N} μ t θ = P.priorTest-at μ (sumV t) N θ

    shift : ∀ X Y w D → ∣ X − Y ∣ ≤ D → (X +S (-S w)) ≤ ((Y +S (-S w)) +S D)
    shift X Y w D h = ≤-respʳ-≈ (≃-sym (≃-trans (R.+-assoc Y (-S w) D)
        (≃-trans (+S-cong ≃-refl (R.+-comm (-S w) D)) (≃-sym (R.+-assoc Y D (-S w))))))
      (+-mono-≤ (-S w) (≤-respˡ-≈ (minus-plus X Y)
        (≤-respʳ-≈ (R.+-comm D Y) (+-mono-≤ Y (≤-trans (x≤∣x∣ (X − Y)) h)))))

  -- Exponents of samples with close sums, for a bounded parameter.
  module _ (H : ℕ) (bounded : BoundedParameter H) {N : ℕ} (t s : Fin N → Vec k) {δ : Sg} (0≤δ : 0S ≤ δ)
           (close : ∀ j → ∣ sumV t j − sumV s j ∣ ≤ δ) where

    private
      ε : Sg
      ε = fromℕ H *S δ

      dots : ∀ θ → ∣ (sumV t · ηAt θ) − (sumV s · ηAt θ) ∣ ≤ ε
      dots θ = dot-close (sumV t) (sumV s) (ηAt θ) 0≤δ close (bounded θ)

      dots′ : ∀ θ → ∣ (sumV s · ηAt θ) − (sumV t · ηAt θ) ∣ ≤ ε
      dots′ θ = ≤-respˡ-≈ (∣x-y∣≈∣y-x∣ (sumV t · ηAt θ) (sumV s · ηAt θ)) (dots θ)

      one-side : ∀ μ (a b : Fin N → Vec k) θ → ∣ (sumV a · ηAt θ) − (sumV b · ηAt θ) ∣ ≤ ε →
                 atSg (lik μ a) (lik-fin μ a) θ ≤S (atSg (lik μ b) (lik-fin μ b) θ +S ε)
      one-side μ a b θ h = ≤S-stable
        (≤-respˡ-≈ (≃-sym (exponent-at μ a θ))
          (≤-respʳ-≈ (+S-cong (≃-sym (exponent-at μ b θ)) ≃-refl)
            (shift (sumV a · ηAt θ) (sumV b · ηAt θ) (scaleA N 1S *S P.AAt μ θ) ε h)))

    exponent-close : ∀ (μ : Prior) θ →
      (atSg (P.likTest μ t) (lik-fin μ t) θ ≤S (atSg (P.likTest μ s) (lik-fin μ s) θ +S (fromℕ H *S δ))) ×
      (atSg (P.likTest μ s) (lik-fin μ s) θ ≤S (atSg (P.likTest μ t) (lik-fin μ t) θ +S (fromℕ H *S δ)))
    exponent-close μ θ = one-side μ t s θ (dots θ) , one-side μ s t θ (dots′ θ)

    posterior-close : ∀ (μ : Prior) → PosQ (evidence μ t) → BndQ (evidence μ t) →
                      PosteriorsWithin μ t s ((fromℕ H *S δ) +S (fromℕ H *S δ))
    posterior-close μ pos fin =
      (positive , finite′) ,
      (normaliser (evidence μ t) pos fin , normaliser (evidence μ s) positive finite′) ,
      λ nt ns ht hs →
        KLBound-resp {Θ} (posterior-is μ t nt ht) (posterior-is μ s ns hs)
          (let module M = Normalised {Θ} μ f g ff fg nt ns (inv-resp (evidence-is μ t) ht)
                                     (inv-resp (evidence-is μ s) hs) pf bf (proj₁ other) (proj₂ other)
           in record
             { density    = M.E.ratio
             ; is-density = M.ratio-density
             ; integrable = M.KLInt-ratio
             ; bound      = M.KL-sup-norm ε upper lower M.KLInt-ratio
             }) ,
        KLBound-resp {Θ} (posterior-is μ s ns hs) (posterior-is μ t nt ht)
          (let module M = Normalised {Θ} μ g f fg ff ns nt (inv-resp (evidence-is μ s) hs)
                                     (inv-resp (evidence-is μ t) ht) (proj₁ other) (proj₂ other) pf bf
           in record
             { density    = M.E.ratio
             ; is-density = M.ratio-density
             ; integrable = M.KLInt-ratio
             ; bound      = M.KL-sup-norm ε lower upper M.KLInt-ratio
             })
      where
      f g : SgT Θ
      f = lik μ t
      g = lik μ s
      ff = lik-fin μ t
      fg = lik-fin μ s

      upper : ∀ θ → atSg f ff θ ≤S (atSg g fg θ +S ε)
      upper θ = proj₁ (exponent-close μ θ)

      lower : ∀ θ → atSg g fg θ ≤S (atSg f ff θ +S ε)
      lower θ = proj₂ (exponent-close μ θ)

      pf = PosQ-resp (evidence-is μ t) pos
      bf = BndQ-resp (evidence-is μ t) fin

      other = partition-pos-bnd {Θ} μ f g ff fg ε upper lower pf bf

      positive : PosQ (evidence μ s)
      positive = PosQ-resp (sym (evidence-is μ s)) (proj₁ other)

      finite′ : BndQ (evidence μ s)
      finite′ = BndQ-resp (sym (evidence-is μ s)) (proj₂ other)

  -- Log-likelihood ratios, with no bound on the parameter.
  contrast-close : ∀ {N} (t s : Fin N → Vec k) {δ : Sg} → 0S ≤ δ → (∀ j → ∣ sumV t j − sumV s j ∣ ≤ δ) →
    ∀ θ₀ θ₁ → ∣ (Δ θ₀ θ₁ · sumV t) − (Δ θ₀ θ₁ · sumV s) ∣ ≤ (δ *S (Σ[< k ] (λ i → ∣ ext (Δ θ₀ θ₁) i ∣)))
  contrast-close t s 0≤δ close θ₀ θ₁ = ≤-respʳ-≈ (R.*-comm _ _)
    (∣∣≤-resp-≈ (+S-cong (·-comm (sumV t) (Δ θ₀ θ₁)) (R.-‿cong (·-comm (sumV s) (Δ θ₀ θ₁))))
      (dot-close (sumV t) (sumV s) (Δ θ₀ θ₁) 0≤δ close ≤-refl))

  ----------------------------------------------------------------------
  -- A weaker bound

  PosteriorsWithin-mono : ∀ {N} (μ : Prior) (t s : Fin N → Vec k) {c c′} → c ≤S c′ →
                          PosteriorsWithin μ t s c → PosteriorsWithin μ t s c′
  PosteriorsWithin-mono μ t s {c} {c′} le (evidenceˢ , normalisers , both) = evidenceˢ , normalisers ,
    λ nt ns ht hs → KLBound-mono {Θ} le (proj₁ (both nt ns ht hs)) , KLBound-mono {Θ} le (proj₂ (both nt ns ht hs))

  ----------------------------------------------------------------------
  -- The hypothesis on the prior can be met: under δ_θ₀ + δ_θ₁ the
  -- evidence of every sample is positive and finite.

  pairPrior-evidence : ∀ θ₀ θ₁ {N} (t : Fin N → Vec k) →
    PosQ (evidence (pairPrior {Θ} θ₀ θ₁) t) × BndQ (evidence (pairPrior {Θ} θ₀ θ₁) t)
  pairPrior-evidence θ₀ θ₁ {N} t = PosQ-resp (sym two) positive , BndQ-resp (sym two) finite′
    where
    μ : Prior
    μ = pairPrior {Θ} θ₀ θ₁

    l : CarrierΘ → Cut
    l θ = expW (atSg (lik μ t) (lik-fin μ t) θ)

    two : evidence μ t ≈ (l θ₀ + l θ₁)
    two = trans (evidence-is μ t) (trans (∫-pairPrior {Θ} θ₀ θ₁ (expWT (lik μ t)))
      (+-cong (expWT-at (lik μ t) (lik-fin μ t) θ₀) (expWT-at (lik μ t) (lik-fin μ t) θ₁)))

    positive : PosQ (l θ₀ + l θ₁)
    positive = proj₁ (expW-pos (atSg (lik μ t) (lik-fin μ t) θ₀)) ,
      proj₁ (proj₂ (expW-pos (atSg (lik μ t) (lik-fin μ t) θ₀))) ,
      _⊑_.ap (⊕-inl (l θ₀) (l θ₁)) _ (proj₂ (proj₂ (expW-pos (atSg (lik μ t) (lik-fin μ t) θ₀))))

    finite′ : BndQ (l θ₀ + l θ₁)
    finite′ = bnd-rat (l θ₀ + l θ₁) (SubSemiring.Is-+ finite
      (expW-fin (atSg (lik μ t) (lik-fin μ t) θ₀)) (expW-fin (atSg (lik μ t) (lik-fin μ t) θ₁)))
