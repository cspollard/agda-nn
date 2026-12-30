{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- LawMass and Floor of Stats.Pairs.QualityStatements.  The mass: every
-- datum has a density of mass 1 and so has the prior.  The floor: the
-- surrogate q = p e^{−r} of uniform-loss gives the law U of
-- Stats.Pairs.HeadAtNMeanJoint, within n ε² of the truth.  U is a head:
-- its density by the prior and the law of the data is
--   h (θ , xs) = ∫ q^n dρθ / ∫∫ q^n,
-- which depends on xs through the pool only, as
-- q^n = e^{Σ b xᵢ} e^{n c + ⟨w , pool⟩} and the first factor cancels.
------------------------------------------------------------------------

open import QBS.Classical using (LEM₁; lemOf)

module Stats.Pairs.QualityFloor (lem₁ : LEM₁) where

open import Data.Fin.Base using (Fin)
open import Data.Nat.Base using (ℕ; zero; suc)
open import Data.Product.Base using (Σ-syntax; _×_; _,_; proj₁; proj₂)
open import Data.Sum.Base using (inj₁; inj₂)
open import Function.Bundles using (_⟨$⟩_)
open import Level using () renaming (suc to lsuc; zero to 0ℓ)
open import Algebra.Bundles using (CommutativeRing)
open import Data.Rational.Unnormalised.Base as ℚ using (ℚᵘ; 0ℚᵘ; 1ℚᵘ)
import Data.Rational.Unnormalised.Properties as ℚP
import Data.Integer.Base as ℤ
import Data.Nat.Base as Nat
open import Relation.Nullary.Decidable.Core using (yes; no)

open import QBS.Core
open import QBS.Limits using (_×Q_; sndQ)
open import QBS.Analysis.ExpFamAlg using (module ExpFamAlg)
open import QBS.Analysis.Lebesgue using (module Lebesgue)
open import QBS.Analysis.LowerReals using (Cut; mk⊑; _⊑_)
open import QBS.Analysis.Omega using (module OmegaSemiring)
open import QBS.Analysis.SgLinAlg using (module SgLinAlg)
open import QBS.Analysis.SignedOmega using (module Bounded)
open import QBS.Continuous.Entropy using (module Entropy)
open import QBS.Continuous.ExpWeight using (module ExpWeight)
open import QBS.Continuous.FinProd using (module FinProd)
open import QBS.Continuous.KLDiv using (module KLDiv)
open import QBS.Continuous.LogRecip using (recC; recC-cong; module LogRecip)
open import QBS.Continuous.Product using (module Product)
open import QBS.Continuous.Sample using (S)
open import QBS.Continuous.SFinite using (module SFinite)
open import QBS.Continuous.SFiniteCommute using (module SFiniteCommute)
open import QBS.Continuous.SFiniteReweight using (module SFiniteReweight)
open import QBS.Continuous.SFiniteStrong using (module SFiniteStrong)
open import QBS.Continuous.SignedInf using (module SignedInf)
open import QBS.Continuous.SignedOrderTotal using (module SignedOrderTotal)
open import QBS.Continuous.SignedTest using (module SignedTest)
open import QBS.Continuous.Weights using (module Weights)
open import QBS.Inference.CondIID using (module CondIID)
open import QBS.Reals.SignedInstance using (module SignedInstance)

open Lebesgue (lemOf lem₁) using (A)
open OmegaSemiring A using (_≈_; _≤_; _*_; 1#; refl; sym; trans; *-cong; *-comm; *-assoc;
  *-identityˡ; *-identityʳ; ≤-trans; ≤-reflexive; *-mono; commutativeSemiring)
open Bounded A using (Sg; _≃_; _+S_; _*S_; -S_; 0S; 1S; signedRing)
open SgLinAlg signedRing using (Vec) renaming (_·_ to _∙_; Σ-cong to ΣS-cong; Σ-+ to ΣS-+; Σ-0 to ΣS-0)
open ExpFamAlg signedRing using (scaleA)
open Weights (lemOf lem₁) using (WQ; constW)
open SFinite (lemOf lem₁) using (XW; TQ; ∫ᴹ; ∫ᴹ-cong; _≈ᴹ_; module C)
open SFiniteCommute (lemOf lem₁) using (fixH₂)
open SFiniteStrong (lemOf lem₁) using (fixH)
open SFiniteReweight (lemOf lem₁) using (mulH)
open Product (lemOf lem₁) using (prodPre; intL; intL-pt; ∫-prod; cmul)
open LogRecip (lemOf lem₁) using (recC-mul≤1)
open SignedTest lem₁ using (SgT; FinT; FinTs; -T_)
open ExpWeight lem₁ using (expW; expWT; atSg; expW-+; expW-0; expW-cong)
open Entropy lem₁ using (densPre; ∫-dens)
open KLDiv lem₁ using (KLInt; KL)
open SignedInf lem₁ using (_≤∞_; ι∞; mk≤∞; ≃∞-refl; ≤∞-refl; ≤∞-trans)
open SignedOrderTotal lem₁ using (_≤S_; mk≤S)
open SignedInstance lem₁ using () renaming (isOrderedHeytingField to F)
open FinProd lem₁ using (mass-prodⁿ)
open CondIID lem₁ using (jointM)
open Hom using (map)
open QBS using () renaming (∣_∣ to Pt)

open import Data.Real.Abstract.Field.Structures using (module IsOrderedHeytingField)
open IsOrderedHeytingField F using () renaming (refl to refl-≃; sym to sym-≃; trans to trans-≃; +-cong to +S-cong′; *-cong to *S-cong′;
  +-identityˡ to +S-identityˡ; +-identityʳ to +S-identityʳ; -‿inverseʳ to +S-inverseʳ; distribˡ to distribˡ-S; zeroʳ to zeroʳ-S; isCommutativeRing to isCR)

private
  CR : CommutativeRing (lsuc 0ℓ) (lsuc 0ℓ)
  CR = record { isCommutativeRing = isCR }

  module Sg-solver where
    open import Data.Real.Abstract.Solver.Ring CR public

open import Stats.Pairs.AverageStatements lem₁
open import Stats.Pairs.AverageAE lem₁ using (module Marginal)
open import Stats.Pairs.HeadAtNStatements lem₁ using (truth; apart; IsDensity; Mass₁)
open import Stats.Pairs.HeadAtNMeanModel lem₁ using (model)
open import Stats.Pairs.HeadAtNMeanJoint lem₁ using (module Joint)
open import Stats.Pairs.NearLinearHiddenMean lem₁ using (module At)
open import Stats.Pairs.NearLinearHiddenMeanData lem₁ using (marg-at)
open import Stats.Pairs.NearLinearStatements lem₁ using (p; values)
open import Stats.Pairs.Processing lem₁ using (processing)
open import Stats.Pairs.QualityLaw lem₁
open import Stats.Pairs.QualityStatements lem₁

------------------------------------------------------------------------
-- Algebra

private
  ι-mono : ∀ {x y} → x ≤S y → ι∞ x ≤∞ ι∞ y
  ι-mono (mk≤S k fk le) = mk≤∞ k fk le

  swap-signed : ∀ a t n u → ((a +S t) +S (n +S u)) ≃ ((a +S n) +S (t +S u))
  swap-signed = Sg-solver.solve 4 (λ a t n u → let open Sg-solver in
    (a :+ t) :+ (n :+ u) := (a :+ n) :+ (t :+ u)) refl-≃

  dot-+ : ∀ {k} (u v z : Vec k) → (u ∙ (λ j → v j +S z j)) ≃ ((u ∙ v) +S (u ∙ z))
  dot-+ {k} u v z = trans-≃ (ΣS-cong k (λ j → distribˡ-S (u j) (v j) (z j))) (ΣS-+ k _ _)

  dot-0 : ∀ {k} (u : Vec k) → (u ∙ (λ _ → 0S)) ≃ 0S
  dot-0 {k} u = trans-≃ (ΣS-cong k (λ j → zeroʳ-S (u j))) (ΣS-0 k)

  expW-inv : ∀ a → expW a * expW (-S a) ≈ 1#
  expW-inv a = trans (sym (expW-+ a (-S a))) (trans (expW-cong {a +S (-S a)} {0S} (+S-inverseʳ a)) expW-0)

  cancels : ∀ a b → (expW (b +S (-S a))) * (expW (a +S (-S b))) ≈ 1#
  cancels a b = trans (sym (expW-+ (b +S (-S a)) (a +S (-S b))))
    (trans (expW-cong {(b +S (-S a)) +S (a +S (-S b))} {0S}
      (trans-≃ (Sg-solver.solve 2 (λ a b → let open Sg-solver in
          (b :+ (:- a)) :+ (a :+ (:- b)) := (a :+ (:- a)) :+ (b :+ (:- b))) refl-≃ a b)
        (trans-≃ (+S-cong′ (+S-inverseʳ a) (+S-inverseʳ b)) (+S-identityˡ 0S)))) expW-0)

  shift-signed : ∀ a b → ((b +S (-S a)) +S a) ≃ b
  shift-signed a b = trans-≃ (Sg-solver.solve 2 (λ a b → let open Sg-solver in
      (b :+ (:- a)) :+ a := b :+ (a :+ (:- a))) refl-≃ a b)
    (trans-≃ (+S-cong′ refl-≃ (+S-inverseʳ a)) (+S-identityʳ b))

  shift : ∀ a b → expW b ≈ expW (b +S (-S a)) * expW a
  shift a b = trans (expW-cong {b} {(b +S (-S a)) +S a} (sym-≃ (shift-signed a b))) (expW-+ (b +S (-S a)) a)

  open import Algebra.Solver.Ring.NaturalCoefficients.Default commutativeSemiring

  0<1ℚ : 0ℚᵘ ℚ.< 1ℚᵘ
  0<1ℚ = ℚ.*<* (ℤ.+<+ (Nat.s≤s Nat.z≤n))

  -- 1 / w is the largest x with x w ≤ 1
  recC-greatest : ∀ x w → x * w ≤ 1# → x ≤ recC w
  recC-greatest x w h = mk⊑ λ q mq → go q mq (q ℚP.<? 0ℚᵘ)
    where
    open Cut
    open _⊑_
    go : ∀ q → mem x q → _ → mem (recC w) q
    go q mq (yes q<0) = 0ℚᵘ , q<0 , λ s _ → ℚP.<-respˡ-≃ (ℚP.≃-sym (ℚP.*-zeroˡ s)) 0<1ℚ
    go q mq (no q≮0) =
      let p′ , q<p , mp = open′ x mq
          0<p = ℚP.≤-<-trans (ℚP.≮⇒≥ q≮0) q<p
      in p′ , q<p , λ s ms → below p′ s 0<p mp ms (0ℚᵘ ℚP.<? s)
      where
      below : ∀ a s → 0ℚᵘ ℚ.< a → mem x a → mem w s → _ → a ℚ.* s ℚ.< 1ℚᵘ
      below a s 0<a ma ms (yes 0<s) = ap h (a ℚ.* s) (inj₂ (a , s , 0<a , 0<s , ma , ms , ℚP.≤-refl))
      below a s 0<a ma ms (no 0≮s) = ℚP.≤-<-trans
        (ℚP.≤-trans (ℚP.*-monoʳ-≤-nonNeg a {{ℚ.nonNegative (ℚP.<⇒≤ 0<a)}} (ℚP.≮⇒≥ 0≮s))
          (ℚP.≤-reflexive (ℚP.*-zeroʳ a)))
        0<1ℚ

  recC-scale : ∀ t t′ a → t * t′ ≈ 1# → recC (t * a) ≈ t′ * recC a
  recC-scale t t′ a unit = OmegaSemiring.≤-antisym A upper
    (recC-greatest (t′ * recC a) (t * a) (≤-trans (≤-reflexive (trans
      (solve 4 (λ u r t a → (u :* r) :* (t :* a) := (t :* u) :* (r :* a)) refl t′ (recC a) t a)
      (trans (*-cong unit refl) (*-identityˡ _)))) (recC-mul≤1 a)))
    where
    below : t * recC (t * a) ≤ recC a
    below = recC-greatest (t * recC (t * a)) a (≤-trans (≤-reflexive
      (solve 3 (λ t r a → (t :* r) :* a := r :* (t :* a)) refl t (recC (t * a)) a)) (recC-mul≤1 (t * a)))
    upper : recC (t * a) ≤ t′ * recC a
    upper = ≤-trans (≤-reflexive (sym (trans (sym (*-assoc _ _ _))
      (trans (*-cong (trans (*-comm _ _) unit) refl) (*-identityˡ _))))) (*-mono t′ below)

------------------------------------------------------------------------
-- PAIRS

module _ {Θ Ψ D : QBS S} (π : C.Pre (XW Θ)) (ρ : Hom S Θ (TQ Ψ)) (ν : C.Pre (XW D))
         (s : SgT (_×Q_ S (_×Q_ S Θ Ψ) D)) (fin : FinT s) where

  private
    Φ : QBS S
    Φ = _×Q_ S Θ Ψ

    μ : C.Pre (XW Φ)
    μ = jointM {Θ} {Ψ} π ρ

    lik : Hom S (_×Q_ S Φ D) WQ
    lik = p {Φ} {D} μ ν s fin

  law-mass : LawMass {Θ} {Ψ} {D} π ρ ν s fin
  law-mass good n = trans (∫law π ρ ν s fin n one)
    (trans (∫ᴹ-cong {Φ} μ {meanφ π ρ ν s fin n one} {constW {Φ} 1#} at) (proj₁ good))
    where
    one : Hom S (At {Θ} {Ψ} {D} π ρ ν s fin n) WQ
    one = constW {At {Θ} {Ψ} {D} π ρ ν s fin n} 1#
    at : ∀ φ → map (meanφ π ρ ν s fin n one) ⟨$⟩ φ ≈ 1#
    at φ = trans (meanφ-at π ρ ν s fin n one φ)
      (trans (∫ᴹ-cong {DN {Φ} {D} n} (dataLaw π ρ ν s fin φ n)
          {atφ π ρ ν s fin n one φ} {constW {DN {Φ} {D} n} 1#} (λ _ → refl))
        (mass-prodⁿ n (λ _ → D) (λ _ → datumLaw π ρ ν s fin φ)
          (λ _ → datum-mass π ρ ν s fin φ (proj₂ good φ))))

  -- the head of a surrogate that is linear in the outputs
  module Surrogate (r : SgT (_×Q_ S Φ D)) (fr : FinT r) (norm : Normalised {Φ} {D} μ ν lik r fr) (n : ℕ)
      {k : ℕ} (φ : Fin k → SgT D) (fφ : FinTs φ)
      (c : SgT Φ) (fc : FinT c) (bv : Pt D → Sg) (wv : Fin k → SgT Φ) (fw : FinTs wv)
      (linear : ∀ θ x → map (mulH {_×Q_ S Φ D} lik (expWT (-T r))) ⟨$⟩ (θ , x) ≈
        expW (bv x) * expW (atSg c fc θ +S (values {Φ} wv fw θ ∙ values {D} φ fφ x))) where

    open Marginal {Φ} {D} μ ν lik r fr norm n hiding (n)
    open At π ρ ν s fin processing r fr norm n using (mY; mY-at)
    open Joint π ρ ν s fin r fr norm n using (U; ∫U)

    private
      Y : QBS S
      Y = _×Q_ S Θ XD

      poolᵈ : ∀ M → Pt (DN {Φ} {D} M) → Vec k
      poolᵈ = poolN {Φ} {D} μ ν lik s fin (values {D} φ fφ)

      B : ∀ M → Pt (DN {Φ} {D} M) → Sg
      B zero    _        = 0S
      B (suc M) (x , xs) = bv x +S B M xs

      cv : Pt Φ → Sg
      cv = atSg c fc

      wvec : Pt Φ → Vec k
      wvec = values {Φ} wv fw

    abstract
      pooled : ∀ M θ (xs : Pt (DN {Φ} {D} M)) → map (tens qq M) ⟨$⟩ (θ , xs) ≈
        expW (B M xs) * expW (scaleA M (cv θ) +S (wvec θ ∙ poolᵈ M xs))
      pooled zero θ xs = sym (trans (*-cong expW-0 (trans
        (expW-cong {0S +S (wvec θ ∙ (λ _ → 0S))} {0S} (trans-≃ (+S-cong′ refl-≃ (dot-0 (wvec θ))) (+S-identityˡ 0S)))
        expW-0)) (*-identityˡ _))
      pooled (suc M) θ (x , xs) = trans (*-cong (linear θ x) (pooled M θ xs))
        (trans (solve 4 (λ a b c d → (a :* b) :* (c :* d) := (a :* c) :* (b :* d)) refl
                  (expW (bv x)) (expW (cv θ +S (wvec θ ∙ values {D} φ fφ x))) (expW (B M xs))
                  (expW (scaleA M (cv θ) +S (wvec θ ∙ poolᵈ M xs))))
          (*-cong (sym (expW-+ (bv x) (B M xs)))
            (trans (sym (expW-+ (cv θ +S (wvec θ ∙ values {D} φ fφ x)) (scaleA M (cv θ) +S (wvec θ ∙ poolᵈ M xs))))
              (expW-cong {(cv θ +S (wvec θ ∙ values {D} φ fφ x)) +S (scaleA M (cv θ) +S (wvec θ ∙ poolᵈ M xs))}
                 {scaleA (suc M) (cv θ) +S (wvec θ ∙ poolᵈ (suc M) (x , xs))}
                 (trans-≃ (swap-signed (cv θ) (wvec θ ∙ values {D} φ fφ x) (scaleA M (cv θ)) (wvec θ ∙ poolᵈ M xs))
                   (+S-cong′ refl-≃ (sym-≃ (dot-+ (wvec θ) (values {D} φ fφ x) (poolᵈ M xs)))))))))

    h : Hom S Y WQ
    h = mulH {Y} (mY qN) (_∘H_ S recH (_∘H_ S Mq (sndQ S)))

    abstract
      -- h depends on the data through the pool only
      h-pool : ∀ θ xs ys → (∀ j → poolᵈ n xs j ≃ poolᵈ n ys j) → map h ⟨$⟩ (θ , xs) ≈ map h ⟨$⟩ (θ , ys)
      h-pool θ xs ys same = sym (trans (*-cong mY-scale (trans (recC-cong n-scale) (recC-scale t t′ _ (cancels (B n xs) (B n ys)))))
        (trans (solve 4 (λ t m u i → (t :* m) :* (u :* i) := (t :* u) :* (m :* i)) refl t _ t′ _)
          (trans (*-cong (cancels (B n xs) (B n ys)) refl) (*-identityˡ _))))
        where
        t t′ : Cut
        t  = expW (B n ys +S (-S (B n xs)))
        t′ = expW (B n xs +S (-S (B n ys)))

        scale : ∀ (ψ : Pt Φ) → map qN ⟨$⟩ (ψ , ys) ≈ t * (map qN ⟨$⟩ (ψ , xs))
        scale ψ = trans (pooled n ψ ys)
          (trans (*-cong refl (expW-cong {scaleA n (cv ψ) +S (wvec ψ ∙ poolᵈ n ys)} {scaleA n (cv ψ) +S (wvec ψ ∙ poolᵈ n xs)}
                    (+S-cong′ refl-≃ (ΣS-cong k (λ j → *S-cong′ refl-≃ (sym-≃ (same j)))))))
            (trans (*-cong (shift (B n xs) (B n ys)) refl)
              (trans (*-assoc _ _ _) (*-cong refl (sym (pooled n ψ xs))))))

        n-scale : map Mq ⟨$⟩ ys ≈ t * (map Mq ⟨$⟩ xs)
        n-scale = trans (intL-pt {Φ} {XD} μ qN ys)
          (trans (∫ᴹ-cong {Φ} μ {fixH₂ {Φ} {XD} ys qN} {mulH {Φ} (constW {Φ} t) (fixH₂ {Φ} {XD} xs qN)} scale)
            (trans (cmul μ t (fixH₂ {Φ} {XD} xs qN)) (*-cong refl (sym (intL-pt {Φ} {XD} μ qN xs)))))

        marg-val : ∀ zs → map (mY qN) ⟨$⟩ (θ , zs) ≈
          ∫ᴹ {Ψ} (map ρ ⟨$⟩ θ) (fixH {Θ} {Ψ} θ (fixH₂ {Φ} {XD} zs qN))
        marg-val zs = trans (mY-at qN θ zs) (marg-at π ρ (fixH₂ {Φ} {XD} zs qN) θ)

        mY-scale : map (mY qN) ⟨$⟩ (θ , ys) ≈ t * (map (mY qN) ⟨$⟩ (θ , xs))
        mY-scale = trans (marg-val ys)
          (trans (∫ᴹ-cong {Ψ} (map ρ ⟨$⟩ θ) {fixH {Θ} {Ψ} θ (fixH₂ {Φ} {XD} ys qN)}
                    {mulH {Ψ} (constW {Ψ} t) (fixH {Θ} {Ψ} θ (fixH₂ {Φ} {XD} xs qN))} (λ ψ → scale (θ , ψ)))
            (trans (cmul (map ρ ⟨$⟩ θ) t (fixH {Θ} {Ψ} θ (fixH₂ {Φ} {XD} xs qN))) (*-cong refl (sym (marg-val xs)))))

      -- U is the law of the data with the head h
      U-head : _≈ᴹ_ {Y} U (densPre {Y} (apart π ρ ν s fin n) h)
      U-head g = trans (∫U g) (sym (trans (∫-dens {Y} (apart π ρ ν s fin n) h g)
        (trans (∫-prod {Θ} {XD} π L (mulH {Y} h g))
          (trans (∫-dens {XD} V Mp (intL {Θ} {XD} π (mulH {Y} h g)))
            (∫ᴹ-cong {XD} V {mulH {XD} Mp (intL {Θ} {XD} π (mulH {Y} h g))}
               {mulH {XD} ρd (intL {Θ} {XD} π (mulH {Y} (mY qN) g))} at)))))
        where
        ρd : Hom S XD WQ
        ρd = ρm μ ν lik r fr n

        at : ∀ xs → map (mulH {XD} Mp (intL {Θ} {XD} π (mulH {Y} h g))) ⟨$⟩ xs ≈
                    map (mulH {XD} ρd (intL {Θ} {XD} π (mulH {Y} (mY qN) g))) ⟨$⟩ xs
        at xs = trans (*-cong refl inner-h)
          (trans (sym (*-assoc _ _ _)) (*-cong refl (sym (intL-pt {Θ} {XD} π (mulH {Y} (mY qN) g) xs))))
          where
          R : Cut
          R = recC (map Mq ⟨$⟩ xs)
          G : Hom S Θ WQ
          G = fixH₂ {Θ} {XD} xs (mulH {Y} (mY qN) g)
          inner-h : map (intL {Θ} {XD} π (mulH {Y} h g)) ⟨$⟩ xs ≈ R * ∫ᴹ {Θ} π G
          inner-h = trans (intL-pt {Θ} {XD} π (mulH {Y} h g) xs)
            (trans (∫ᴹ-cong {Θ} π {fixH₂ {Θ} {XD} xs (mulH {Y} h g)} {mulH {Θ} (constW {Θ} R) G}
                      (λ θ → solve 3 (λ a b c → (a :* b) :* c := b :* (a :* c)) refl _ R _))
              (cmul π R G))

  floor-at : Floor {Θ} {Ψ} {D} π ρ ν s fin
  floor-at good e ε small (w , a , b , fw , fa , fb , sep) n =
    U , (h , U-head , h-pool , U-mass , (ṽ , density , j)) , (ṽ , density , j , ≤∞-trans (KL-U step) (ι-mono (proj₂ (loss n))))
    where
    φ = Embedder.φ e
    fφ = Embedder.finite e
    mdl = model {Φ} {D} μ ν s fin φ fφ good w a b fw fa fb ε small sep

    rr : SgT (_×Q_ S Φ D)
    rr = proj₁ mdl
    frr : FinT rr
    frr = proj₁ (proj₂ mdl)
    norm : Normalised {Φ} {D} μ ν lik rr frr
    norm = proj₁ (proj₂ (proj₂ mdl))
    c : SgT Φ
    c = proj₁ (proj₂ (proj₂ (proj₂ mdl)))
    fc : FinT c
    fc = proj₁ (proj₂ (proj₂ (proj₂ (proj₂ mdl))))
    bv = proj₁ (proj₂ (proj₂ (proj₂ (proj₂ (proj₂ mdl)))))
    wv = proj₁ (proj₂ (proj₂ (proj₂ (proj₂ (proj₂ (proj₂ mdl))))))
    fwv = proj₁ (proj₂ (proj₂ (proj₂ (proj₂ (proj₂ (proj₂ (proj₂ mdl)))))))
    linear = proj₁ (proj₂ (proj₂ (proj₂ (proj₂ (proj₂ (proj₂ (proj₂ (proj₂ mdl))))))))
    loss = proj₂ (proj₂ (proj₂ (proj₂ (proj₂ (proj₂ (proj₂ (proj₂ (proj₂ mdl))))))))

    step : StepThree {Φ} {D} μ ν lik rr frr n
    step = proj₁ (loss n)

    open Joint π ρ ν s fin rr frr norm n using (U; U-mass; density; j; KL-U)
    open At π ρ ν s fin processing rr frr norm n using (ṽ)
    open Surrogate rr frr norm n φ fφ c fc bv wv fwv linear using (h; h-pool; U-head)
