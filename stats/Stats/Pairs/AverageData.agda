{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- N independent data (Stats.Pairs.AverageStatements).
--
--   fib-mass       ∫ p^N(θ, ·) = 1
--   ∫-joint-data   a test of the data integrates, under the joint law, as
--                  under the marginal density m
--   ∫-joint-sum    E (g x₁ + ⋯ + g x_N) = N E g
--   ∫-post         integrals against a posterior
--   iid-law        IIDLaw: p^N is the density of N independent data
--   pool-posterior PoolPosterior: a linear surrogate's posterior depends
--                  on the data only through N and the pool
------------------------------------------------------------------------

open import QBS.Classical using (LEM₁; lemOf)

module Stats.Pairs.AverageData (lem₁ : LEM₁) where

open import Data.Fin.Base using (Fin)
open import Data.Nat.Base using (ℕ; zero; suc)
open import Data.Product.Base using (_,_; proj₁; proj₂)
open import Function.Bundles using (_⟨$⟩_)
open import Algebra.Bundles using (CommutativeRing)
open import Level using () renaming (suc to lsuc; zero to 0ℓ)

open import QBS.Core
open import QBS.Limits using (_×Q_; fstQ; sndQ; pairQ)
open import QBS.Analysis.Lebesgue using (module Lebesgue)
open import QBS.Analysis.LowerReals using (Cut)
open import QBS.Analysis.Omega using (module OmegaSemiring)
open import QBS.Analysis.SgLinAlg using (module SgLinAlg)
open import QBS.Analysis.SignedOmega using (module Bounded)
open import QBS.Continuous.Entropy using (module Entropy)
open import QBS.Continuous.ExpWeight using (module ExpWeight)
open import QBS.Continuous.FatouAux using (module FatouAux)
open import QBS.Continuous.FinProd using (module FinProd)
open import QBS.Continuous.ProdReweight using (module ProdReweight)
open import QBS.Continuous.Product using (module Product)
open import QBS.Continuous.Sample using (S)
open import QBS.Continuous.SFinite using (module SFinite)
open import QBS.Continuous.SFiniteCommute using (module SFiniteCommute)
open import QBS.Continuous.SFiniteNorm using (module SFiniteNorm)
open import QBS.Continuous.SFiniteReweight using (module SFiniteReweight)
open import QBS.Continuous.SFiniteStrong using (module SFiniteStrong)
open import QBS.Continuous.SFiniteSum using (module SFiniteSum)
open import QBS.Continuous.SignedTest using (module SignedTest)
open import QBS.Continuous.Weights using (module Weights)
open import QBS.Reals.SignedInstance using (module SignedInstance)

open Lebesgue (lemOf lem₁) using (A)
open OmegaSemiring A using (_≈_; _≤_; _+_; _*_; 0#; 1#; refl; sym; trans; +-cong; *-cong; +-comm; *-comm;
  +-assoc; *-assoc; *-identityˡ; *-identityʳ; +-identityˡ; +-identityʳ; zeroˡ; zeroʳ; commutativeSemiring)
open Bounded A using (Sg; _≃_; _+S_; _*S_; -S_; 0S; signedRing)
open SgLinAlg signedRing using (Vec; _≈V_) renaming (_·_ to _∙_; Σ-cong to ΣS-cong; Σ-+ to ΣS-+; Σ-0 to ΣS-0)
open Weights (lemOf lem₁) using (WQ; constW)
open SFinite (lemOf lem₁) using (XW; ∫ᴹ; ∫ᴹ-cong; _≈ᴹ_; module C)
open SFiniteCommute (lemOf lem₁) using (fixH₂)
open SFiniteStrong (lemOf lem₁) using (fixH)
open SFiniteReweight (lemOf lem₁) using (mulH)
open SFiniteSum (lemOf lem₁) using (∫ᴹ-scale)
open Product (lemOf lem₁) using (prodPre; prod-cong; intL; intL-pt; intR; intR-pt; ∫-prod; ∫-prod′; ∫-rect; cmul)
open ProdReweight (lemOf lem₁) using (prod-reweight; reweight-cong)
open SFiniteNorm (lemOf lem₁) using (inv-unique)
open SignedTest lem₁ using (SgT; FinT)
open FinProd lem₁ using (prodⁿ; mass-prodⁿ)
open FatouAux lem₁ using (addX; ∫ᴹ-addX)
open ExpWeight lem₁ using (expW; expW-+; expW-0; expW-cong)
open Entropy lem₁ using (densPre; ∫-dens)
open Hom using (map)
open QBS using () renaming (∣_∣ to Pt)

open import Stats.Pairs.AverageStatements lem₁

open SignedInstance lem₁ using () renaming (isOrderedHeytingField to F)
open import Data.Real.Abstract.Field.Structures using (module IsOrderedHeytingField)
open IsOrderedHeytingField F using () renaming (refl to refl-≃; sym to sym-≃; trans to trans-≃; +-cong to +S-cong′;
  *-cong to *S-cong′; +-identityˡ to +S-identityˡ; distribˡ to distribˡ-S; zeroʳ to zeroʳ-S;
  -‿inverseʳ to +S-inverseʳ-S; isCommutativeRing to isCR)

private
  CR : CommutativeRing (lsuc 0ℓ) (lsuc 0ℓ)
  CR = record { isCommutativeRing = isCR }

  module Sg-solver where
    open import Data.Real.Abstract.Solver.Ring CR public

private
  solve-signed : ∀ a b t e s → (((a +S b) +S t) +S (e +S s)) ≃ (((a +S t) +S e) +S (b +S s))
  solve-signed = Sg-solver.solve 5 (λ a b t e s → let open Sg-solver in
    ((a :+ b) :+ t) :+ (e :+ s) := ((a :+ t) :+ e) :+ (b :+ s)) refl-≃

  swap-signed : ∀ a t n u → ((a +S t) +S (n +S u)) ≃ ((a +S n) +S (t +S u))
  swap-signed = Sg-solver.solve 4 (λ a t n u → let open Sg-solver in
    (a :+ t) :+ (n :+ u) := (a :+ n) :+ (t :+ u)) refl-≃

open import Algebra.Solver.Ring.NaturalCoefficients.Default commutativeSemiring

-- N-fold sum of one value
times : ℕ → Cut → Cut
times zero    c = 0#
times (suc N) c = c + times N c

module _ {Θ D : QBS S} where

  -- p^N(θ, ·)
  fib : Hom S (_×Q_ S Θ D) WQ → Pt Θ → ∀ N → Hom S (DN {Θ} {D} N) WQ
  fib f θ N = fixH {Θ} {DN {Θ} {D} N} θ (tens f N)

  module _ (ν : C.Pre (XW D)) (f : Hom S (_×Q_ S Θ D) WQ) (θ : Pt Θ)
           (mass : ∫ᴹ {D} ν (fixH {Θ} {D} θ f) ≈ 1#) where

    private
      V : ∀ N → C.Pre (XW (DN {Θ} {D} N))
      V N = prodⁿ N (λ _ → D) (λ _ → ν)

      f₁ : Hom S D WQ
      f₁ = fixH {Θ} {D} θ f

    fib-mass : ∀ N → ∫ᴹ {DN {Θ} {D} N} (V N) (fib f θ N) ≈ 1#
    fib-mass zero = mass-prodⁿ zero (λ _ → D) (λ _ → ν) (λ ())
    fib-mass (suc N) = trans
      (∫ᴹ-cong {DN {Θ} {D} (suc N)} (V (suc N)) {fib f θ (suc N)}
         {mulH {DN {Θ} {D} (suc N)} (_∘H_ S f₁ (fstQ S)) (_∘H_ S (fib f θ N) (sndQ S))} (λ _ → refl))
      (trans (∫-rect {D} {DN {Θ} {D} N} ν (V N) f₁ (fib f θ N))
        (trans (*-cong mass (fib-mass N)) (*-identityˡ 1#)))

    fib-sum : ∀ (g : Hom S (_×Q_ S Θ D) WQ) N →
      ∫ᴹ {DN {Θ} {D} N} (V N) (mulH {DN {Θ} {D} N} (fib f θ N) (fixH {Θ} {DN {Θ} {D} N} θ (sumW g N)))
      ≈ times N (∫ᴹ {D} ν (mulH {D} f₁ (fixH {Θ} {D} θ g)))
    fib-sum g zero = trans
      (∫ᴹ-cong {DN {Θ} {D} zero} (V zero)
         {mulH {DN {Θ} {D} zero} (fib f θ zero) (fixH {Θ} {DN {Θ} {D} zero} θ (sumW g zero))}
         {mulH {DN {Θ} {D} zero} (constW {DN {Θ} {D} zero} 0#) (fib f θ zero)}
         (λ _ → trans (zeroʳ _) (sym (zeroˡ _))))
      (trans (cmul (V zero) 0# (fib f θ zero)) (zeroˡ _))
    fib-sum g (suc N) = trans
      (∫ᴹ-cong {DN {Θ} {D} (suc N)} (V (suc N))
         {mulH {DN {Θ} {D} (suc N)} (fib f θ (suc N)) (fixH {Θ} {DN {Θ} {D} (suc N)} θ (sumW g (suc N)))}
         {addX {DN {Θ} {D} (suc N)} left right}
         (λ z → solve 4 (λ a b c d → (a :* b) :* (c :+ d) := (a :* c) :* b :+ a :* (b :* d)) refl _ _ _ _))
      (trans (∫ᴹ-addX {DN {Θ} {D} (suc N)} (V (suc N)) left right)
        (+-cong
          (trans (∫-rect {D} {DN {Θ} {D} N} ν (V N) fg (fib f θ N))
                 (trans (*-cong refl (fib-mass N)) (*-identityʳ _)))
          (trans (∫-rect {D} {DN {Θ} {D} N} ν (V N) f₁ rest)
                 (trans (*-cong mass (fib-sum g N)) (*-identityˡ _)))))
      where
      fg : Hom S D WQ
      fg = mulH {D} f₁ (fixH {Θ} {D} θ g)

      rest : Hom S (DN {Θ} {D} N) WQ
      rest = mulH {DN {Θ} {D} N} (fib f θ N) (fixH {Θ} {DN {Θ} {D} N} θ (sumW g N))

      left right : Hom S (DN {Θ} {D} (suc N)) WQ
      left  = mulH {DN {Θ} {D} (suc N)} (_∘H_ S fg (fstQ S)) (_∘H_ S (fib f θ N) (sndQ S))
      right = mulH {DN {Θ} {D} (suc N)} (_∘H_ S f₁ (fstQ S)) (_∘H_ S rest (sndQ S))

  module _ (π : C.Pre (XW Θ)) (ν : C.Pre (XW D)) (f : Hom S (_×Q_ S Θ D) WQ) (N : ℕ) where

    private
      XN : QBS S
      XN = _×Q_ S Θ (DN {Θ} {D} N)

      V : C.Pre (XW (DN {Θ} {D} N))
      V = prodⁿ N (λ _ → D) (λ _ → ν)

      base : C.Pre (XW XN)
      base = prodPre {Θ} {DN {Θ} {D} N} π V

      marg : Hom S (DN {Θ} {D} N) WQ
      marg = intL {Θ} {DN {Θ} {D} N} π (tens f N)

    -- ∫∫ f^N(θ, xs) u(xs) = ∫ m u
    ∫-joint-data : ∀ (u : Hom S (DN {Θ} {D} N) WQ) →
      ∫ᴹ {XN} (densPre {XN} base (tens f N)) (_∘H_ S u (sndQ S)) ≈ ∫ᴹ {DN {Θ} {D} N} (densPre {DN {Θ} {D} N} V marg) u
    ∫-joint-data u = trans (∫-dens {XN} base (tens f N) (_∘H_ S u (sndQ S)))
      (trans (∫-prod {Θ} {DN {Θ} {D} N} π V w)
        (trans (∫ᴹ-cong {DN {Θ} {D} N} V {intL {Θ} {DN {Θ} {D} N} π w} {mulH {DN {Θ} {D} N} marg u} pointwise)
          (sym (∫-dens {DN {Θ} {D} N} V marg u))))
      where
      w : Hom S XN WQ
      w = mulH {XN} (tens f N) (_∘H_ S u (sndQ S))

      pointwise : ∀ xs → map (intL {Θ} {DN {Θ} {D} N} π w) ⟨$⟩ xs ≈ (map marg ⟨$⟩ xs) * (map u ⟨$⟩ xs)
      pointwise xs = trans (intL-pt {Θ} {DN {Θ} {D} N} π w xs)
        (trans (∫ᴹ-cong {Θ} π {fixH₂ {Θ} {DN {Θ} {D} N} xs w}
                  {mulH {Θ} (constW {Θ} (map u ⟨$⟩ xs)) (fixH₂ {Θ} {DN {Θ} {D} N} xs (tens f N))} (λ _ → *-comm _ _))
          (trans (cmul π (map u ⟨$⟩ xs) (fixH₂ {Θ} {DN {Θ} {D} N} xs (tens f N)))
            (trans (*-comm _ _) (*-cong (sym (intL-pt {Θ} {DN {Θ} {D} N} π (tens f N) xs)) refl))))

    -- integrals against the joint law, θ first
    ∫-joint-θ : ∀ (h : Hom S XN WQ) (k : Hom S Θ WQ) →
      (∀ θ → ∫ᴹ {DN {Θ} {D} N} V (mulH {DN {Θ} {D} N} (fib f θ N) (fixH {Θ} {DN {Θ} {D} N} θ h)) ≈ map k ⟨$⟩ θ) →
      ∫ᴹ {XN} (densPre {XN} base (tens f N)) h ≈ ∫ᴹ {Θ} π k
    ∫-joint-θ h k eq = trans (∫-dens {XN} base (tens f N) h)
      (trans (∫-prod′ {Θ} {DN {Θ} {D} N} π V w)
        (∫ᴹ-cong {Θ} π {intR {Θ} {DN {Θ} {D} N} V w} {k} pointwise))
      where
      w : Hom S XN WQ
      w = mulH {XN} (tens f N) h

      pointwise : ∀ θ → map (intR {Θ} {DN {Θ} {D} N} V w) ⟨$⟩ θ ≈ map k ⟨$⟩ θ
      pointwise θ = trans (intR-pt {Θ} {DN {Θ} {D} N} V w θ)
        (trans (∫ᴹ-cong {DN {Θ} {D} N} V {fixH {Θ} {DN {Θ} {D} N} θ w}
                  {mulH {DN {Θ} {D} N} (fib f θ N) (fixH {Θ} {DN {Θ} {D} N} θ h)} (λ _ → refl)) (eq θ))

    module _ (mass : ∀ θ → ∫ᴹ {D} ν (fixH {Θ} {D} θ f) ≈ 1#) (π-mass : ∫ᴹ {Θ} π (constW {Θ} 1#) ≈ 1#) where

      joint-mass : ∫ᴹ {XN} (densPre {XN} base (tens f N)) (constW {XN} 1#) ≈ 1#
      joint-mass = trans (∫-joint-θ (constW {XN} 1#) (constW {Θ} 1#) (λ θ → trans
          (∫ᴹ-cong {DN {Θ} {D} N} V {mulH {DN {Θ} {D} N} (fib f θ N) (fixH {Θ} {DN {Θ} {D} N} θ (constW {XN} 1#))}
             {fib f θ N} (λ _ → *-identityʳ _))
          (fib-mass ν f θ (mass θ) N))) π-mass

      -- the marginal law has mass 1
      marg-mass : ∫ᴹ {DN {Θ} {D} N} (densPre {DN {Θ} {D} N} V marg) (constW {DN {Θ} {D} N} 1#) ≈ 1#
      marg-mass = trans (sym (∫-joint-data (constW {DN {Θ} {D} N} 1#)))
        (trans (∫ᴹ-cong {XN} (densPre {XN} base (tens f N))
                  {_∘H_ S (constW {DN {Θ} {D} N} 1#) (sndQ S)} {constW {XN} 1#} (λ _ → refl)) joint-mass)

      ∫-joint-sum : ∀ (g : Hom S (_×Q_ S Θ D) WQ) →
        ∫ᴹ {XN} (densPre {XN} base (tens f N)) (sumW g N)
        ≈ times N (∫ᴹ {_×Q_ S Θ D} (densPre {_×Q_ S Θ D} (prodPre {Θ} {D} π ν) f) g)
      ∫-joint-sum g = trans (∫-joint-θ (sumW g N) (many N) (λ θ → trans (fib-sum ν f θ (mass θ) g N) (sym (many-pt N θ))))
        (∫many N)
        where
        mg : Hom S Θ WQ
        mg = intR {Θ} {D} ν (mulH {_×Q_ S Θ D} f g)

        mg-pt : ∀ θ → map mg ⟨$⟩ θ ≈ ∫ᴹ {D} ν (mulH {D} (fixH {Θ} {D} θ f) (fixH {Θ} {D} θ g))
        mg-pt θ = trans (intR-pt {Θ} {D} ν (mulH {_×Q_ S Θ D} f g) θ)
          (∫ᴹ-cong {D} ν {fixH {Θ} {D} θ (mulH {_×Q_ S Θ D} f g)}
             {mulH {D} (fixH {Θ} {D} θ f) (fixH {Θ} {D} θ g)} (λ _ → refl))

        many : ℕ → Hom S Θ WQ
        many zero    = constW {Θ} 0#
        many (suc n) = addX {Θ} mg (many n)

        many-pt : ∀ n θ → map (many n) ⟨$⟩ θ
                  ≈ times n (∫ᴹ {D} ν (mulH {D} (fixH {Θ} {D} θ f) (fixH {Θ} {D} θ g)))
        many-pt zero    θ = refl
        many-pt (suc n) θ = +-cong (mg-pt θ) (many-pt n θ)

        J : ∫ᴹ {_×Q_ S Θ D} (densPre {_×Q_ S Θ D} (prodPre {Θ} {D} π ν) f) g ≈ ∫ᴹ {Θ} π mg
        J = trans (∫-dens {_×Q_ S Θ D} (prodPre {Θ} {D} π ν) f g) (∫-prod′ {Θ} {D} π ν (mulH {_×Q_ S Θ D} f g))

        ∫many : ∀ n → ∫ᴹ {Θ} π (many n) ≈ times n (∫ᴹ {_×Q_ S Θ D} (densPre {_×Q_ S Θ D} (prodPre {Θ} {D} π ν) f) g)
        ∫many zero = trans (∫ᴹ-cong {Θ} π {constW {Θ} 0#} {mulH {Θ} (constW {Θ} 0#) (constW {Θ} 1#)} (λ _ → sym (zeroˡ _)))
          (trans (cmul π 0# (constW {Θ} 1#)) (zeroˡ _))
        ∫many (suc n) = trans (∫ᴹ-addX {Θ} π mg (many n)) (+-cong (sym J) (∫many n))

----------------------------------------------------------------------------
-- posteriors, the iid law and the pool

module _ {Θ D : QBS S} (π : C.Pre (XW Θ)) (ν : C.Pre (XW D)) (p : Hom S (_×Q_ S Θ D) WQ)
         (r : SgT (_×Q_ S Θ D)) (fin : FinT r) where

  private
    V : ∀ N → C.Pre (XW (DN {Θ} {D} N))
    V = νN π ν p r fin

  -- integrals against a posterior
  ∫-post : ∀ (f : Hom S (_×Q_ S Θ D) WQ) N (xs : Pt (DN {Θ} {D} N)) n (g : Hom S Θ WQ) →
    ∫ᴹ {Θ} (post π ν p r fin f N xs n) g
    ≈ n * ∫ᴹ {Θ} π (mulH {Θ} (fixH₂ {Θ} {DN {Θ} {D} N} xs (tens f N)) g)
  ∫-post f N xs n g = trans (∫ᴹ-scale {Θ} n _ g) (*-cong refl (∫-dens {Θ} π (fixH₂ {Θ} {DN {Θ} {D} N} xs (tens f N)) g))

  iid-law : IIDLaw π ν p r fin
  iid-law zero θ g = sym (trans (∫-dens {DN {Θ} {D} zero} (V zero) (fib p θ zero) g)
    (∫ᴹ-cong {DN {Θ} {D} zero} (V zero) {mulH {DN {Θ} {D} zero} (fib p θ zero) g} {g} (λ _ → *-identityˡ _)))
  iid-law (suc N) θ g =
    trans (prod-cong {D} {DN {Θ} {D} N} {Pθ π ν p r fin θ} {Pθ π ν p r fin θ}
             {prodⁿ N (λ _ → D) (λ _ → Pθ π ν p r fin θ)} {densPre {DN {Θ} {D} N} (V N) (fib p θ N)}
             (λ h → refl) (iid-law N θ) g)
      (trans (prod-reweight {D} {DN {Θ} {D} N} (fixH {Θ} {D} θ p) (fib p θ N) ν (V N) g)
        (reweight-cong {DN {Θ} {D} (suc N)}
           {mulH {DN {Θ} {D} (suc N)} (_∘H_ S (fixH {Θ} {D} θ p) (fstQ S)) (_∘H_ S (fib p θ N) (sndQ S))}
           {fib p θ (suc N)} (V (suc N)) (λ _ → refl) g))

  --------------------------------------------------------------------
  -- the pool

  private
    qq : Hom S (_×Q_ S Θ D) WQ
    qq = q π ν p r fin

  module _ {k} (a : Pt Θ → Sg) (b : Pt D → Sg) (w : Pt Θ → Vec k) (T : Pt D → Vec k)
           (linear : ∀ θ x → map qq ⟨$⟩ (θ , x) ≈ expW ((a θ +S b x) +S (w θ ∙ T x))) where

    private
      total expo : Pt Θ → ∀ N → Pt (DN {Θ} {D} N) → Sg
      total θ zero    _        = 0S
      total θ (suc N) (x , xs) = ((a θ +S b x) +S (w θ ∙ T x)) +S total θ N xs
      expo θ zero    _        = 0S
      expo θ (suc N) (x , xs) = (a θ +S (w θ ∙ T x)) +S expo θ N xs

      bsum : ∀ N → Pt (DN {Θ} {D} N) → Sg
      bsum zero    _        = 0S
      bsum (suc N) (x , xs) = b x +S bsum N xs

      na : Pt Θ → ℕ → Sg
      na θ zero    = 0S
      na θ (suc N) = a θ +S na θ N

      density : ∀ θ N xs → map (tens qq N) ⟨$⟩ (θ , xs) ≈ expW (total θ N xs)
      density θ zero    xs       = sym expW-0
      density θ (suc N) (x , xs) = trans (*-cong (linear θ x) (density θ N xs)) (sym (expW-+ ((a θ +S b x) +S (w θ ∙ T x)) (total θ N xs)))

      split : ∀ θ N xs → total θ N xs ≃ (expo θ N xs +S bsum N xs)
      split θ zero    xs       = sym-≃ (+S-identityˡ 0S)
      split θ (suc N) (x , xs) = trans-≃ (+S-cong′ refl-≃ (split θ N xs))
        (solve-signed (a θ) (b x) (w θ ∙ T x) (expo θ N xs) (bsum N xs))

      dot-+ : ∀ (u v z : Vec k) → (u ∙ (λ j → v j +S z j)) ≃ ((u ∙ v) +S (u ∙ z))
      dot-+ u v z = trans-≃ (ΣS-cong k (λ j → distribˡ-S (u j) (v j) (z j))) (ΣS-+ k _ _)

      dot-0 : ∀ (u : Vec k) → (u ∙ (λ _ → 0S)) ≃ 0S
      dot-0 u = trans-≃ (ΣS-cong k (λ j → zeroʳ-S (u j))) (ΣS-0 k)

      pooled : ∀ θ N xs → expo θ N xs ≃ (na θ N +S (w θ ∙ poolN π ν p r fin T N xs))
      pooled θ zero    xs       = sym-≃ (trans-≃ (+S-cong′ refl-≃ (dot-0 (w θ))) (+S-identityˡ 0S))
      pooled θ (suc N) (x , xs) = trans-≃ (+S-cong′ refl-≃ (pooled θ N xs))
        (trans-≃ (swap-signed (a θ) (w θ ∙ T x) (na θ N) (w θ ∙ poolN π ν p r fin T N xs))
          (+S-cong′ refl-≃ (sym-≃ (dot-+ (w θ) (T x) (poolN π ν p r fin T N xs)))))

    pool-post : ∀ N (xs ys : Pt (DN {Θ} {D} N)) → poolN π ν p r fin T N xs ≈V poolN π ν p r fin T N ys →
      ∀ n n′ → Normaliser π ν p r fin qq N xs n → Normaliser π ν p r fin qq N ys n′ →
      _≈ᴹ_ {Θ} (post π ν p r fin qq N xs n) (post π ν p r fin qq N ys n′)
    pool-post N xs ys same n n′ norm norm′ g =
      trans (∫-post qq N xs n g)
        (trans (*-cong n≈ refl)
          (trans (trans (*-cong (*-comm c n′) refl) (*-assoc n′ c _))
            (sym (trans (∫-post qq N ys n′ g) (*-cong refl (moved g))))))
      where
      F′ : Pt (DN {Θ} {D} N) → Hom S Θ WQ
      F′ zs = fixH₂ {Θ} {DN {Θ} {D} N} zs (tens qq N)

      c : Cut
      c = expW (bsum N ys) * expW (-S bsum N xs)

      equal : ∀ θ → expo θ N xs ≃ expo θ N ys
      equal θ = trans-≃ (pooled θ N xs) (trans-≃ (+S-cong′ refl-≃ (ΣS-cong k (λ j → *S-cong′ refl-≃ (same j))))
                  (sym-≃ (pooled θ N ys)))

      form : ∀ θ zs → map (F′ zs) ⟨$⟩ θ ≈ expW (expo θ N zs) * expW (bsum N zs)
      form θ zs = trans (density θ N zs)
        (trans (expW-cong {total θ N zs} {expo θ N zs +S bsum N zs} (split θ N zs)) (expW-+ (expo θ N zs) (bsum N zs)))

      inverse : expW (bsum N xs) * expW (-S bsum N xs) ≈ 1#
      inverse = trans (sym (expW-+ (bsum N xs) (-S bsum N xs)))
        (trans (expW-cong {bsum N xs +S (-S bsum N xs)} {0S} (+S-inverseʳ-S (bsum N xs))) expW-0)

      ratio-pt : ∀ θ → map (F′ ys) ⟨$⟩ θ ≈ c * (map (F′ xs) ⟨$⟩ θ)
      ratio-pt θ = trans (form θ ys) (sym (trans (*-cong refl (form θ xs))
        (trans (solve 4 (λ y i e x → (y :* i) :* (e :* x) := (e :* y) :* (x :* i)) refl
                  (expW (bsum N ys)) (expW (-S bsum N xs)) (expW (expo θ N xs)) (expW (bsum N xs)))
          (trans (*-cong (*-cong (expW-cong {expo θ N xs} {expo θ N ys} (equal θ)) refl) inverse) (*-identityʳ _)))))

      moved : ∀ (h : Hom S Θ WQ) → ∫ᴹ {Θ} π (mulH {Θ} (F′ ys) h) ≈ c * ∫ᴹ {Θ} π (mulH {Θ} (F′ xs) h)
      moved h = trans (∫ᴹ-cong {Θ} π {mulH {Θ} (F′ ys) h} {mulH {Θ} (constW {Θ} c) (mulH {Θ} (F′ xs) h)}
                         (λ θ → trans (*-cong (ratio-pt θ) refl) (*-assoc _ _ _)))
                  (cmul π c (mulH {Θ} (F′ xs) h))

      mass-moved : ∫ᴹ {Θ} π (F′ ys) ≈ c * ∫ᴹ {Θ} π (F′ xs)
      mass-moved = trans (∫ᴹ-cong {Θ} π {F′ ys} {mulH {Θ} (constW {Θ} c) (F′ xs)} ratio-pt) (cmul π c (F′ xs))

      n≈ : n ≈ c * n′
      n≈ = inv-unique norm (trans (solve 3 (λ i c m → i :* (c :* m) := (c :* i) :* m) refl (∫ᴹ {Θ} π (F′ xs)) c n′)
             (trans (*-cong (sym mass-moved) refl) norm′))

  pool-posterior : PoolPosterior π ν p r fin
  pool-posterior a b w T linear N xs ys same n n′ = pool-post a b w T linear N xs ys same n n′
