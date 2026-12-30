{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- WithinKL of Stats.Pairs.QualityStatements: if P has a density t by Q
-- and exp (E_P f − k) ≤ E_Q (exp f) for every f, then KL (P ‖ Q) ≤ k
-- (the Gibbs variational inequality, the other direction).
--
-- Idea.  Test with the capped logarithm f_n = (log⁺ t ⊓ n) − (log⁻ t ⊓ n).
-- As e^{f_n} ≤ t + e^{−n} (Stats.Pairs.GibbsPoint.cap),
-- E_Q e^{f_n} ≤ 1 + e^{−n} ≤ exp e^{−n}, so E_P f_n ≤ k + e^{−n}, that is
--   E_P (log⁺ t ⊓ n) ≤ k + e^{−n} + E_P log⁻ t.
-- Let n grow: monotone convergence on the left.
------------------------------------------------------------------------

open import QBS.Classical using (LEM₁; lemOf)

module Stats.Pairs.WithinGibbs (lem₁ : LEM₁) where

open import Data.Nat.Base using (ℕ; zero; suc) renaming (_+_ to _+ℕ_)
open import Data.Nat.Properties using () renaming (+-comm to +ℕ-comm)
open import Data.Product.Base using (_,_; proj₁; proj₂)
open import Relation.Binary.PropositionalEquality.Core using (cong)
open import Function.Bundles using (_⟨$⟩_)

open import QBS.Core
open import QBS.Analysis.Lebesgue using (module Lebesgue)
open import QBS.Analysis.LowerReals using (Cut; mk⊑; module _⊑_; unionC)
open import QBS.Analysis.LowerRealsMin using (_⊓_)
open import QBS.Analysis.NegExp using (module NegExp)
open import QBS.Analysis.Omega using (module OmegaSemiring)
open import QBS.Analysis.Signed using (SubSemiring)
open import QBS.Analysis.SignedOmega using (module Bounded)
open import QBS.Continuous.Entropy using (module Entropy)
open import QBS.Continuous.ExpWeight using (module ExpWeight)
open import QBS.Continuous.ExpWeightLower using (module ExpWeightLower)
open import QBS.Continuous.FatouAux using (module FatouAux)
open import QBS.Continuous.KLDiv using (module KLDiv)
open import QBS.Continuous.MonoTest using (module MonoTest)
open import QBS.Continuous.Sample using (S)
open import QBS.Continuous.SFinite using (module SFinite)
open import QBS.Continuous.SignedExpect using (module SignedExpect)
open import QBS.Continuous.SignedInf using (module SignedInf)
open import QBS.Continuous.SignedLog using (module SignedLog)
open import QBS.Continuous.SignedOrderTotal using (module SignedOrderTotal)
open import QBS.Continuous.SignedTest using (module SignedTest)
open import QBS.Continuous.SupTest using (module SupTest)
open import QBS.Continuous.Weights using (module Weights)
open import QBS.Reals.EmbeddingSize using (module EmbeddingSizeReals)
open import QBS.Reals.SignedInstance using (module SignedInstance)

open Lebesgue (lemOf lem₁) using (A)
open OmegaSemiring A using (_≈_; _≤_; _+_; _*_; 0#; 1#; refl; sym; trans; +-cong; +-comm;
  +-identityʳ; ≤-trans; ≤-reflexive; ≤-antisym; ≤-+ʳ; +-mono; commutativeSemiring)
open OmegaSemiring A using () renaming (Carrier to ∣A∣)
open Bounded A using (Sg; module Sg; _≃_; mk≃; module _≃_; Bnd; nat; _+S_; -S_; 0S; 1S; finite)
open SubSemiring finite using (Is-0; Is-1; Is-+)
open Weights (lemOf lem₁) using (WQ; constW)
open SFinite (lemOf lem₁) using (XW; ∫ᴹ; ∫ᴹ-cong; module C)
open FatouAux lem₁ using (addX; ∫ᴹ-addX)
open SupTest (lemOf lem₁) using (∫ᴹ-monoX; supH; supH-pt; ∫ᴹ-sup)
open MonoTest lem₁ using (monoH; antiH)
open NegExp (lemOf lem₁) using (negExp; negExp-anti; negExp≤1)
open Entropy lem₁ using (densPre; logPH; logNH)
open ExpWeight lem₁ using (expW; expW-fin; expWT; atSg)
open ExpWeightLower lem₁ using (posS)
open KLDiv lem₁ using (KLInt; KL)
open SignedLog lem₁ using (logP; logN; logP-mono; logN-anti)
open SignedExpect lem₁ using (Int; Ex; bnd≤; bnd≈)
open SignedInf lem₁ using (_≤∞_; mk≤∞; ι∞)
open SignedTest lem₁ using (SgT; FinT; posT; negT)
open SignedOrderTotal lem₁ using (_≤S_; mk≤S; ≤S-intro; ≤S-stable)
open EmbeddingSizeReals lem₁ using (expS; isNaturalExp)
open SignedInstance lem₁ using () renaming (isOrderedHeytingField to F; isPseudoOrderedLattice to L)
open QBS using () renaming (∣_∣ to Pt)
open Hom using (map)
open OmegaSemiring A using () renaming (reflexive to ≡⇒≈)

open import Data.Real.Abstract.Exp.Natural using (module IsNaturalExp)
open import Data.Real.Abstract.Field.Structures using (module IsOrderedHeytingField)
open IsOrderedHeytingField F using () renaming (_≤_ to _≤F_; sym to ≃F-sym; trans to ≃F-trans;
  ≤-trans to ≤F-trans; ≤-reflexive to ≤F-reflexive)
open IsNaturalExp isNaturalExp using (1+≤exp; exp-mono-<)
open import UAT.Pairs.ScalingStatements F L using (Expectation)
open import UAT.Pairs.FeatureStatements F L using (Within)

open import Algebra.Solver.Ring.NaturalCoefficients.Default commutativeSemiring
open import Stats.Pairs.HeadAtNStatements lem₁ using (IsDensity; Mass₁)
open import Stats.Pairs.QualityStatements lem₁ using (WithinKL; Represents; Dominated; Loss)
open import Stats.Pairs.GibbsPoint lem₁ using (cancel≤; ⊓≤ˡ; ⊓≤ʳ; ⊓-glb; cap; cap-union; nat-mono; limit;
  ∫const; ∫P; ∫t; mean-cong)

-- what one test gives, over variables
private
  numbers : ∀ {M⁺ M⁻ pk nk N An Bn δ w κ} → Bnd M⁻ → Bnd κ → Bnd w →
    ((M⁺ + nk) + 0#) + w ≤ (δ + (M⁻ + pk)) + w →
    M⁺ + Bn + κ ≈ An + M⁻ + κ →
    Bn ≤ N →
    An + nk ≤ (pk + N) + δ
  numbers {M⁺} {M⁻} {pk} {nk} {N} {An} {Bn} {δ} {w} {κ} fM fκ fw h1 h2 h3 =
    cancel≤ {(M⁻ + κ) + w} (Is-+ (Is-+ fM fκ) fw)
      (≤-trans (≤-reflexive (solve 5 (λ a m k w nk → (m :+ k :+ w) :+ (a :+ nk) := (a :+ m :+ k) :+ nk :+ w)
          refl An M⁻ κ w nk))
      (≤-trans (≤-reflexive (+-cong (+-cong (sym h2) refl) refl))
      (≤-trans (≤-reflexive (solve 5 (λ mp bn k nk w → (mp :+ bn :+ k) :+ nk :+ w
          := (((mp :+ nk) :+ con 0) :+ w) :+ (bn :+ k)) refl M⁺ Bn κ nk w))
      (≤-trans (+-mono h1 (≤-reflexive refl))
      (≤-trans (≤-reflexive (solve 6 (λ δ m pk w bn k → ((δ :+ (m :+ pk)) :+ w) :+ (bn :+ k)
          := (m :+ k :+ w) :+ ((pk :+ bn) :+ δ)) refl δ M⁻ pk w Bn κ))
        (+-mono (≤-reflexive refl) (+-mono (+-mono (≤-reflexive refl) h3) (≤-reflexive refl))))))))

within-kl : ∀ {Y : QBS S} → WithinKL {Y}
within-kl {Y} P Q mP mQ E E′ rP rQ (t , d , i) k within =
  t , d , i , mk≤∞ 0# Is-0 (≤-trans (≤-reflexive (+-identityʳ _)) (≤-trans goal (≤-reflexive (sym (+-identityʳ _)))))
  where
  module E = Expectation E
  module E′ = Expectation E′
  μ = densPre {Y} Q t
  Pp N pk nk : ∣A∣
  Pp = ∫ᴹ {Y} μ (_∘H_ S logPH t)
  N = ∫ᴹ {Y} μ (_∘H_ S logNH t)
  pk = Sg.pos k
  nk = Sg.neg k

  module At (n : ℕ) where
    c : ∣A∣
    c = nat n

    ⊓c : ∀ {a b} → a ≈ b → a ⊓ c ≈ b ⊓ c
    ⊓c {a} {b} e = ≤-antisym (⊓-glb (≤-trans (⊓≤ˡ a c) (≤-reflexive e)) (⊓≤ʳ a c))
      (⊓-glb (≤-trans (⊓≤ˡ b c) (≤-reflexive (sym e))) (⊓≤ʳ b c))

    upH downH : Hom S WQ WQ
    upH = monoH (λ x → logP x ⊓ c) (λ {x} {y} e → ⊓c (SignedLog.logP-cong lem₁ {x} {y} e))
      (λ {x} {y} le → ⊓-glb (≤-trans (⊓≤ˡ (logP x) c) (logP-mono {x} {y} le)) (⊓≤ʳ (logP x) c))
    downH = antiH (λ x → logN x ⊓ c) (λ {x} {y} e → ⊓c (SignedLog.logN-cong lem₁ {x} {y} e))
      (λ {x} {y} le → ⊓-glb (≤-trans (⊓≤ˡ (logN y) c) (logN-anti {x} {y} le)) (⊓≤ʳ (logN y) c))

    f : SgT Y
    f = _∘H_ S upH t , _∘H_ S downH t

    fin : FinT f
    fin y = (n , ⊓≤ʳ _ c) , (n , ⊓≤ʳ _ c)

    w : SgT Y
    w = expWT f , constW {Y} 0#

    wfin : FinT w
    wfin y = expW-fin (atSg f fin y) , Is-0

    δ : ∣A∣
    δ = negExp c

    δ-fin : Bnd δ
    δ-fin = bnd≤ {Y} (negExp≤1 c) Is-1

    An Bn W : ∣A∣
    An = ∫ᴹ {Y} P (posT {Y} f)
    Bn = ∫ᴹ {Y} P (negT {Y} f)
    W = ∫ᴹ {Y} Q (expWT f)

    nat-fin : Bnd c
    nat-fin = n , ≤-reflexive refl

    abstract
      iP : Int {Y} P f
      iP = bnd≤ {Y} (≤-trans (∫ᴹ-monoX P {posT {Y} f} {constW {Y} c} (λ y → ⊓≤ʳ _ c))
             (≤-reflexive (∫const P mP c))) nat-fin ,
           bnd≤ {Y} (≤-trans (∫ᴹ-monoX P {negT {Y} f} {constW {Y} c} (λ y → ⊓≤ʳ _ c))
             (≤-reflexive (∫const P mP c))) nat-fin

      W≤ : W ≤ 1# + δ
      W≤ = ≤-trans (∫ᴹ-monoX Q {expWT f} {addX t (constW {Y} δ)} (λ y → cap (map t ⟨$⟩ y) n))
        (≤-reflexive (trans (∫ᴹ-addX {Y} Q t (constW {Y} δ)) (+-cong (∫t P Q t d mP) (∫const Q mQ δ))))

      iQ : Int {Y} Q w
      iQ = bnd≤ {Y} W≤ (Is-+ Is-1 δ-fin) , bnd≈ {Y} (∫const Q mQ 0#) Is-0

      Bn≤ : Bn ≤ N
      Bn≤ = ≤-trans (≤-reflexive (sym (d (negT {Y} f))))
        (∫ᴹ-monoX μ {negT {Y} f} {_∘H_ S logNH t} (λ y → ⊓≤ˡ _ c))

      bound : An + nk ≤ (pk + N) + δ
      bound = let into = Represents.into rP f fin iP
                  okf = proj₁ into
                  intoQ = Represents.into rQ w wfin iQ
                  same : ∀ y → atSg w wfin y ≃ expS (atSg f fin y)
                  same y = mk≃ 0# Is-0 refl
                  okw = E′.ok-cong same (proj₁ intoQ)
                  M = E.mean (atSg f fin)
                  dS = posS δ δ-fin
                  le1 : expS (M +S (-S k)) ≤F (1S +S dS)
                  le1 = ≤F-trans {expS (M +S (-S k))} {E′.mean (λ y → expS (atSg f fin y))} {1S +S dS}
                    (within (atSg f fin) okf okw)
                    (≤F-trans {E′.mean (λ y → expS (atSg f fin y))} {Ex {Y} Q w iQ} {1S +S dS}
                      (≤F-reflexive (≃F-trans
                        (mean-cong E′ (λ y → ≃F-sym (same y)) okw (proj₁ intoQ)) (proj₂ intoQ)))
                      (λ lt → lt (≤S-intro (≤-trans
                        (≤-reflexive (trans (+-cong refl (+-identityʳ 0#)) (+-identityʳ W)))
                        (≤-trans W≤ (≤-+ʳ {1# + δ} {∫ᴹ {Y} Q (negT {Y} w)}))))))
                  le2 : (M +S (-S k)) ≤F dS
                  le2 lt = ≤F-trans {expS (M +S (-S k))} {1S +S dS} {expS dS} le1 (1+≤exp dS)
                    (exp-mono-< lt)
                  le3 : (M +S (-S k)) ≤S dS
                  le3 = ≤S-stable le2
              in from le3 (proj₂ into)
        where
        from : ∀ {M} → (M +S (-S k)) ≤S posS δ δ-fin → M ≃ Ex {Y} P f iP → An + nk ≤ (pk + N) + δ
        from {M} (mk≤S v fv h) e = numbers {Sg.pos M} {Sg.neg M} {pk} {nk} {N} {An} {Bn} {δ} {v} {_≃_.k e}
          (Sg.neg-fin M) (_≃_.k-fin e) fv h (_≃_.eq e) Bn≤

  h : ℕ → Hom S Y WQ
  h n = posT {Y} (At.f n)

  mono : ∀ m n → At.An n ≤ At.An (m +ℕ n)
  mono m n = ∫ᴹ-monoX P {h n} {h (m +ℕ n)} (λ y → ⊓-glb (⊓≤ˡ _ _) (≤-trans (⊓≤ʳ _ _) (nat-mono m n)))

  each : ∀ n → At.An n + nk ≤ pk + N
  each n = limit (λ m → ≤-trans (+-mono (mono m n) (≤-reflexive refl))
    (≤-trans (At.bound (m +ℕ n))
      (+-mono (≤-reflexive refl) (negExp-anti {nat m} {nat (m +ℕ n)} (later m)))))
    where
    later : ∀ m → nat m ≤ nat (m +ℕ n)
    later m = ≤-trans (nat-mono n m) (≤-reflexive (≡⇒≈ (cong nat (+ℕ-comm n m))))

  sups : Pp ≤ unionC At.An
  sups = ≤-trans (≤-reflexive (d (_∘H_ S logPH t)))
    (≤-trans (∫ᴹ-monoX P {_∘H_ S logPH t} {supH h}
        (λ y → ≤-trans (cap-union _) (≤-reflexive (sym (supH-pt h y)))))
      (≤-reflexive (∫ᴹ-sup P h (λ n y → ⊓-glb (⊓≤ˡ _ _) (≤-trans (⊓≤ʳ _ _) (nat-mono 1 n))))))

  goal : Pp + nk ≤ pk + N
  goal = ≤-trans (+-mono sups (≤-reflexive refl))
    (mk⊑ λ q (r , s , (n , mr) , ms , le) → _⊑_.ap (each n) q (r , s , mr , ms , le))
