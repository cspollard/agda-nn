{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- A head that is only measurable is not enough for theorem-1-right
-- (UAT.md, B24d).  Each proof has the type of the same name in
-- Stats.Pairs.MeasurableFailStatements, for every function A on Θ:
--
--   hypotheses-at-two   every hypothesis but the continuity of the head
--   continuity-needed   so theorem-1-right without HeadContinuous is false,
--                       and this head is not continuous
--
-- The model is in Stats.Pairs.MeasurableFailModel.  further (s is
-- sufficient and minimal at every size, and head₁ is right at every atom),
-- failure (tω is not sufficient at size 3, and s is not affine in tω) and
-- the posteriors are in Stats.Pairs.MeasurableFailPosterior.
------------------------------------------------------------------------

open import QBS.Classical using (LEM₁; lemOf)
open import QBS.Core
open import QBS.BoolQ using (module BoolOn)
open import QBS.Analysis.Lebesgue using (module Lebesgue)
open import QBS.Analysis.SignedOmega using (module Bounded)
open import QBS.Continuous.Sample using (S)
open import Relation.Binary.Bundles using (Setoid)

module Stats.Pairs.MeasurableFail (lem₁ : LEM₁)
  (A : Setoid.Carrier (QBS.Carrier (BoolOn.BoolQ S)) → Bounded.Sg (Lebesgue.A (lemOf lem₁))) where

open import Data.Empty using (⊥; ⊥-elim)
open import Data.Fin.Base using (Fin; zero; suc)
open import Data.Nat.Base using (ℕ; zero; suc; s≤s; z≤n)
import Data.Rational.Unnormalised.Properties as ℚP
open import Data.Product.Base using (Σ-syntax; _×_; _,_; proj₁; proj₂)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Function.Bundles using (_⟨$⟩_)
open import Level using (lift; lower; Lift)
open import Relation.Binary.PropositionalEquality.Core as ≡ using (_≡_)

open import QBS.Limits using (_×Q_; fstQ; sndQ; 1Q)
open import QBS.Complete using (copairΣ)
open import QBS.Analysis.Omega using (module OmegaSemiring)
open import QBS.Analysis.Series using (module Series)
open import QBS.Analysis.LowerReals using (Cut; module _⊑_)
open import QBS.Analysis.SgLinAlg using (module SgLinAlg)
open import QBS.Analysis.ExpFamAlg using (module ExpFamAlg)
open import QBS.Analysis.Archimedean using (Arch)
open import QBS.Analysis.LowerRealsArch using (lowerRealsArch)
open import QBS.Analysis.Half using (module Half)
open import QBS.Continuous.ExpWeight using (module ExpWeight)
open import QBS.Continuous.Product using (module Product)
open import QBS.Continuous.SFinite using (module SFinite)
open import QBS.Continuous.SFiniteSum using (module SFiniteSum)
open import QBS.Continuous.SFiniteNorm using (module SFiniteNorm)
open import QBS.Continuous.SFiniteReweight using (module SFiniteReweight)
open import QBS.Continuous.SignedLog using (module SignedLog)
open import QBS.Continuous.XLog using (module XLog)
open import QBS.Continuous.Weights using (module Weights)
open import QBS.Inference.HeadsPrior using (module HeadsPrior)
open import QBS.Inference.HeadsStatements using (module HeadsStatements)
open import QBS.Inference.NuisanceStatements using (module NuisanceStatements)
open import QBS.Inference.PosteriorContrast using (module PosteriorContrast)
open import QBS.Reals.SignedInstance using (module SignedInstance)

private
  Leb = Lebesgue.A (lemOf lem₁)

open Bounded Leb using (Sg; _≃_; _+S_; _*S_; -S_; 0S; 1S; signedRing; ≃-refl; ≃-sym; ≃-trans; +S-cong)
open OmegaSemiring Leb using (_≈_; _≤_; _+_; _*_; 0#; 1#; refl; sym; trans; *-cong; +-cong; +-comm; *-identityˡ;
  *-identityʳ; zeroˡ; zeroʳ; ≤-trans; ≤-reflexive; ≤-+ʳ; *-mono)
open Series Leb using (∑ᶠ; ≤-∑ᶠ)
open _⊑_ using (ap)
open SgLinAlg signedRing using (Vec; _≈V_)
open ExpFamAlg signedRing using (sumV)
open ExpWeight lem₁ using (expW; expWT; atSg; expW-pos; expW-fin)
open Product (lemOf lem₁) using (cmul; prodPre; ∫-rect)
open Weights (lemOf lem₁) using (WQ; constW)
open SFinite (lemOf lem₁) using (module C; XW; ∫ᴹ; ∫ᴹ-cong; ∫ᴹ-η)
open SFiniteSum (lemOf lem₁) using (sumPre; ∫ᴹ-sum; scalePre; ∫ᴹ-scale)
open SFiniteNorm (lemOf lem₁) using (massP; inv-resp)
open SFiniteReweight (lemOf lem₁) using (reweightPre; mulH; ∫ᴹ-reweight)
open SignedLog lem₁ using (PosQ; PosQ-one; PosQ-mul)
open XLog lem₁ using (nonpos)
open HeadsPrior lem₁ using (atom-seen)
open HeadsStatements lem₁ using (Normalisable; Atom; Seen)
open NuisanceStatements lem₁ using (Pt; Lik; marginalPosterior)
open PosteriorContrast lem₁ using (∫-pairPrior; sum-inverse)
open Arch (lowerRealsArch (lemOf lem₁)) using (half) renaming (half+half to hh)
open Half Leb half hh using (hp; hp-zero; hp-double)
open BoolOn S using (BoolQ; trueQ; falseQ)
open Hom using (map)

open SignedInstance lem₁ using () renaming (isOrderedHeytingField to F; isPseudoOrderedLattice to L)
open import Data.Real.Abstract.Field.Structures using (module IsOrderedHeytingField)
open IsOrderedHeytingField F using () renaming (_≤_ to _≤F_; ≤-trans to ≤F-trans; ≤-refl to ≤F-refl;
  <⇒≤ to <⇒≤F; 0<1 to 0<1S; +-identityʳ to +S-identityʳ; ≤-respˡ-≈ to ≤F-respˡ; ≤-respʳ-≈ to ≤F-respʳ)
open import Data.Real.Abstract.Derivative.Base F L using (_∈[_,_]; mk∈)
open import Data.Real.Abstract.Field.Abs F L using (∣_∣; ∣∣-cong; ∣∣≤-intro; ≈0⇒∣∣≤)
open import Data.Real.Abstract.Field.Modulus F using (_⊗_; 0≤1/[1+]; 1/[1+]-anti)
open import Data.Real.Abstract.Complete F using (1/[1+_])
open import Data.Real.Abstract.Archimedean F using (fromℕ; fromℕ-suc; fromℕ-zero)
open import Data.Real.Abstract.Solver.Ring signedRing using (solve; _:+_; :-_; _:=_; con)
open import Data.Integer.Base using (+_)

open import UAT.Pairs.AtomField F L using (close-squares)
open import Stats.Pairs.Affine lem₁ using (_≤1/_; InBox; ContainsBox; FromBox; ChainConnected; from-box⇒connected)
open import Stats.Pairs.AlmostStatements lem₁ using (HeadContinuous)
open import Stats.Pairs.MarginalStatements lem₁ using (Prior)
open import Stats.Pairs.Theorem lem₁ using (two)
open import Stats.Pairs.TheoremOne lem₁ using (theorem-1-right)
open import Stats.Pairs.TheoremOneStatements lem₁
open import Stats.Pairs.TupleStatements lem₁ using (TupleBox; tuple-sum)
open import Stats.Pairs.MeasurableFailAtoms lem₁ using (atom-dense)
open import Stats.Pairs.MeasurableFailModel lem₁ A
open import Stats.Pairs.MeasurableFailStatements lem₁ A
open import Stats.Pairs.MeasurableFailPosterior lem₁ A

------------------------------------------------------------------------
-- The data: a box in the sums of one embedding, and chains

private
  0≤1 : 0S ≤F 1S
  0≤1 = <⇒≤F 0<1S

  zero-datum : Data
  zero-datum = 0S , ≤F-refl , 0≤1

  unit-box : TupleBox 1 tω
  unit-box = (λ _ → 0S) , (λ _ → 1S) , (λ _ → 0<1S) , record { section = section ; attains = attains }
    where
    Inside : Vec 1 → Set₁
    Inside y = Lift (Level.suc Level.zero) (InBox {1} (λ _ → 0S) (λ _ → 1S) y)

    pick : ∀ y → Inside y ⊎ (Inside y → ⊥) → Data
    pick y (inj₁ (lift h)) = y zero , _∈[_,_].lo (h zero) , _∈[_,_].hi (h zero)
    pick y (inj₂ _) = zero-datum

    section : Vec 1 → Fin 1 → Data
    section y _ = pick y (lem₁ (Inside y))

    attains : ∀ y → InBox {1} (λ _ → 0S) (λ _ → 1S) y → ∀ i → tuple-sum 1 tω (section y) i ≃ y i
    attains y h zero = read (lem₁ (Inside y))
      where
      read : (d : Inside y ⊎ (Inside y → ⊥)) → (value (pick y d) +S 0S) ≃ y zero
      read (inj₁ _) = +S-identityʳ (y zero)
      read (inj₂ no) = ⊥-elim (no (lift h))

  bounded : BoundedOnBox 1 tω s unit-box
  bounded = 1 , λ v _ → λ { zero → bound (v zero) }
    where
    one : fromℕ 1 ≃ 1S
    one = ≃-trans (fromℕ-suc 0) (≃-trans (+S-cong ≃-refl fromℕ-zero) (+S-identityʳ 1S))

    bound : ∀ (x : Data) → ∣ (value x *S value x) +S 0S ∣ ≤F fromℕ 1
    bound (x , 0≤x , x≤1) = ≤F-respʳ (≃-sym one) (≤F-respˡ (∣∣-cong (≃-sym (+S-identityʳ (x *S x))))
      (∣∣≤-intro below (≤F-trans negative 0≤1)))
      where
      open import Data.Real.Abstract.Field.Properties F using (*-mono-≤-nonneg)
      open IsOrderedHeytingField F using () renaming (*-identityˡ to *S-identityˡ)
      open import Data.Real.Abstract.Field.Abs F L using (≤⇒0≤-; 0≤-⇒≤; 0≤*0≤)
      below : (x *S x) ≤F 1S
      below = ≤F-trans (≤F-respʳ (*S-identityˡ x) (*-mono-≤-nonneg 0≤x x≤1)) x≤1
      negative : (-S (x *S x)) ≤F 0S
      negative = 0≤-⇒≤ (≤F-respʳ (solve 1 (λ a → a := con (+ 0) :+ :- (:- a)) ≃-refl (x *S x)) (0≤*0≤ 0≤x 0≤x))

  connected : ChainConnected tω
  connected = from-box⇒connected tω {1} {λ _ → 0S} {λ _ → 1S}
    (record
      { datum = λ z z∈ → z zero , _∈[_,_].lo (z∈ zero) , _∈[_,_].hi (z∈ zero)
      ; every = λ x → tω x , (λ _ → mk∈ (proj₁ (proj₂ x)) (proj₂ (proj₂ x))) , λ _ → ≃-refl
      })
    {λ n → n} (λ n z z′ z∈ z′∈ close i → close zero)

------------------------------------------------------------------------
-- The law of the data sets

private
  ¬pos-0 : PosQ 0# → ⊥
  ¬pos-0 (q′ , 0<q , q<0) = ℚP.<-irrefl ℚP.≃-refl (ℚP.<-trans 0<q q<0)

  δ : ℕ → ℕ → Cut
  δ zero    zero    = 1#
  δ zero    (suc _) = 0#
  δ (suc _) zero    = 0#
  δ (suc m) (suc n) = δ m n

  δ-same : ∀ n → δ n n ≡ 1#
  δ-same zero = ≡.refl
  δ-same (suc n) = δ-same n

  δ-pos : ∀ m n → PosQ (δ m n) → m ≡ n
  δ-pos zero zero _ = ≡.refl
  δ-pos zero (suc _) p = ⊥-elim (¬pos-0 p)
  δ-pos (suc _) zero p = ⊥-elim (¬pos-0 p)
  δ-pos (suc m) (suc n) p = ≡.cong suc (δ-pos m n p)

  -- the indicator of {m}
  at : ℕ → Hom S ℕQ WQ
  at m = copairΣ S {I = Lift _ ℕ} (λ _ → 1Q S) (λ n → constW {1Q S} (δ m (lower n)))

  charged-at : ∀ m → hp (suc m) ≤ ∫ᴹ {ℕQ} ν (at m)
  charged-at m = ≤-trans (≤-reflexive (sym term))
    (≤-trans (≤-∑ᶠ (λ n → ∫ᴹ {ℕQ} (terms n) (at m)) m) (≤-reflexive (sym (∫ᴹ-sum {ℕQ} terms (at m)))))
    where
    terms = λ n → scalePre {ℕQ} (hp (suc n)) (C.ηPre {XW ℕQ} (1# , numQ n))

    term : ∫ᴹ {ℕQ} (terms m) (at m) ≈ hp (suc m)
    term = trans (∫ᴹ-scale {ℕQ} (hp (suc m)) (C.ηPre {XW ℕQ} (1# , numQ m)) (at m))
      (trans (*-cong (refl {hp (suc m)}) (trans (∫ᴹ-η {ℕQ} (numQ m) (at m)) (≡⇒≈ (δ-same m))))
        (*-identityʳ (hp (suc m))))
      where
      ≡⇒≈ : ∀ {a b : Cut} → a ≡ b → a ≈ b
      ≡⇒≈ ≡.refl = refl

  decode-code : ∀ a → decode (code a) ≡ a
  decode-code z0     = ≡.refl
  decode-code q1     = ≡.refl
  decode-code q3     = ≡.refl
  decode-code (lv n) = ≡.refl

  full : FullSupport {BoolQ} {BoolQ} L-lik ρ 2 tω q finq Near 𝒳 sets P
  full xs n = U , charged , close
    where
    near : ∀ x → Σ[ a ∈ Ix ] ∣ atom a +S -S value x ∣ ≤F 1/[1+ n ]
    near (x , 0≤x , x≤1) = atom-dense x 0≤x x≤1 n

    m₁ m₂ : ℕ
    m₁ = code (proj₁ (near (xs zero)))
    m₂ = code (proj₁ (near (xs (suc zero))))

    U : Hom S 𝒳 WQ
    U = mulH {𝒳} (_∘H_ S (at m₁) (fstQ S)) (_∘H_ S (at m₂) (sndQ S))

    charged : PosQ (∫ᴹ {𝒳} P U)
    charged =
      let r , 0<r , mr = PosQ-mul {hp (suc m₁)} {hp (suc m₂)} (pos-hp (suc m₁)) (pos-hp (suc m₂))
      in r , 0<r , ap (≤-trans (*-mono-both (charged-at m₁) (charged-at m₂))
           (≤-reflexive (sym (∫-rect {ℕQ} {ℕQ} ν ν (at m₁) (at m₂))))) r mr
      where
      *-mono-both : ∀ {a b c d : Cut} → a ≤ b → c ≤ d → a * c ≤ b * d
      *-mono-both {a} {b} {c} {d} h k = ≤-trans (*-mono a k)
        (≤-trans (≤-reflexive (OmegaSemiring.*-comm Leb a d))
          (≤-trans (*-mono d h) (≤-reflexive (OmegaSemiring.*-comm Leb d b))))

    -- U is positive only at the pair of atoms near xs
    close : ∀ x → PosQ (map U ⟨$⟩ x) → ∀ i → Near n (xs i) (sets x i)
    close ((lift k₁ , u₁) , (lift k₂ , u₂)) p = λ
      { zero → is k₁ (near (xs zero)) (≡.sym (δ-pos m₁ k₁ (left p)))
      ; (suc zero) → is k₂ (near (xs (suc zero))) (≡.sym (δ-pos m₂ k₂ (right p))) }
      where
      ¬pos : ∀ {a : Cut} → a ≤ 0# → PosQ a → ⊥
      ¬pos h (q′ , 0<q , m) = ¬pos-0 (q′ , 0<q , ap h q′ m)

      left : PosQ (δ m₁ k₁ * δ m₂ k₂) → PosQ (δ m₁ k₁)
      left h = decide (lemOf lem₁ (PosQ (δ m₁ k₁)))
        where
        decide : PosQ (δ m₁ k₁) ⊎ (PosQ (δ m₁ k₁) → ⊥) → PosQ (δ m₁ k₁)
        decide (inj₁ y) = y
        decide (inj₂ no) = ⊥-elim (¬pos (≤-trans (≤-reflexive (OmegaSemiring.*-comm Leb _ _))
          (≤-trans (*-mono (δ m₂ k₂) (nonpos (δ m₁ k₁) no)) (≤-reflexive (zeroʳ _)))) h)

      right : PosQ (δ m₁ k₁ * δ m₂ k₂) → PosQ (δ m₂ k₂)
      right h = decide (lemOf lem₁ (PosQ (δ m₂ k₂)))
        where
        decide : PosQ (δ m₂ k₂) ⊎ (PosQ (δ m₂ k₂) → ⊥) → PosQ (δ m₂ k₂)
        decide (inj₁ y) = y
        decide (inj₂ no) = ⊥-elim (¬pos (≤-trans (*-mono (δ m₁ k₁) (nonpos (δ m₂ k₂) no)) (≤-reflexive (zeroʳ _))) h)

      is : ∀ k {x : Sg} (found : Σ[ a ∈ Ix ] ∣ atom a +S -S x ∣ ≤F 1/[1+ n ]) → k ≡ code (proj₁ found) →
        ∣ atom (decode k) +S -S x ∣ ≤F 1/[1+ n ]
      is _ {x} (a , h) ≡.refl = ≡.subst (λ b → ∣ atom b +S -S x ∣ ≤F 1/[1+ n ]) (≡.sym (decode-code a)) h

  law : Law {BoolQ} {BoolQ} L-lik ρ 2 tω q finq Near 𝒳 sets P bad
  law = null , full
    where
    null : ∫ᴹ {𝒳} P bad ≈ 0#
    null = trans (∫ᴹ-cong {𝒳} P {bad} {mulH {𝒳} (constW {𝒳} 0#) bad} (λ _ → sym (zeroˡ 0#)))
      (trans (cmul {𝒳} P 0# bad) (zeroˡ _))

------------------------------------------------------------------------
-- The prior and the two posteriors

private
  atoms-π : ∀ θ → Atom {BoolQ} (∫ᴹ {BoolQ} π) θ
  atoms-π (inj₁ _) = 1# , PosQ-one , λ U → ≤-trans (≤-reflexive (*-identityˡ (map U ⟨$⟩ trueQ)))
    (≤-trans ≤-+ʳ (≤-reflexive (sym (∫-pairPrior {BoolQ} trueQ falseQ U))))
  atoms-π (inj₂ _) = 1# , PosQ-one , λ U → ≤-trans (≤-reflexive (*-identityˡ (map U ⟨$⟩ falseQ)))
    (≤-trans ≤-+ʳ (≤-reflexive (trans (+-comm (map U ⟨$⟩ falseQ) (map U ⟨$⟩ trueQ))
      (sym (∫-pairPrior {BoolQ} trueQ falseQ U)))))

  -- a weight e^a at true and e^b at false can be normalised
  normalisable : ∀ (v : Hom S BoolQ WQ) a b → (map v ⟨$⟩ trueQ) ≈ expW a → (map v ⟨$⟩ falseQ) ≈ expW b →
    Normalisable {BoolQ} (reweightPre {BoolQ} v π)
  normalisable v a b at-a at-b = proj₁ inverted , inv-resp (sym mass) (proj₂ inverted)
    where
    inverted = sum-inverse (expW a) (expW b) (expW-pos a) (expW-fin a) (expW-fin b)

    mass : massP {BoolQ} (reweightPre {BoolQ} v π) ≈ expW a + expW b
    mass = trans (∫ᴹ-reweight {BoolQ} v π (constW {BoolQ} 1#))
      (trans (∫-pairPrior {BoolQ} trueQ falseQ (mulH {BoolQ} v (constW {BoolQ} 1#)))
        (+-cong (trans (*-identityʳ (map v ⟨$⟩ trueQ)) at-a) (trans (*-identityʳ (map v ⟨$⟩ falseQ)) at-b)))

  abstract
    proper : Proper {BoolQ} {BoolQ} L-lik ρ 2 tω q finq
      (GoodOff {BoolQ} {BoolQ} L-lik ρ 2 tω q finq Near 𝒳 sets bad) π
    proper xs _ = (head , marginal) , λ θ → seen V W θ , seen W V θ
      where
      V W : Hom S BoolQ WQ
      V = headWeight {BoolQ} {BoolQ} L-lik ρ 2 tω q finq xs
      W = weight xs

      seen : ∀ (v w : Hom S BoolQ WQ) θ → Seen {BoolQ} π v w θ
      seen v w θ = atom-seen {BoolQ} π θ (atoms-π θ) v w

      z : Vec 1
      z = sumV (λ i → tω (xs i))

      head : Normalisable {BoolQ} (reweightPre {BoolQ} V π)
      head = normalisable V (atSg (q z) (finq z) trueQ) (atSg (q z) (finq z) falseQ) refl refl

      ofW : Normalisable {BoolQ} (reweightPre {BoolQ} W π)
      ofW = normalisable W (total xs trueQ) (total xs falseQ) (marg-total xs trueQ) (marg-total xs falseQ)

      marginal : Normalisable {BoolQ} (posterior π xs)
      marginal = proj₁ ofW , trans (*-cong (density-of π xs (constW {BoolQ} 1#)) (refl {proj₁ ofW})) (proj₂ ofW)

------------------------------------------------------------------------
-- Continuity, of all but the head

private
  decreasing : Decreasing {BoolQ} {BoolQ} L-lik ρ 2 tω q finq Near
  decreasing le x y near = ≤F-trans near (1/[1+]-anti le)

  embedder : EmbedderContinuous {BoolQ} {BoolQ} L-lik ρ 2 tω q finq Near
  embedder x n = n , λ y near _ → near

  abstract
    log-continuous : LogContinuous {BoolQ} {BoolQ} L-lik ρ 2 tω q finq Near total
    log-continuous θ xs n = n ⊗ 3 , λ ys near → at-θ θ ys near
      where
      at-θ : ∀ θ ys → (∀ i → Near (n ⊗ 3) (xs i) (ys i)) → (total ys θ +S -S total xs θ) ≤1/ n
      at-θ (inj₁ u) ys near = ≤F-respˡ (∣∣-cong (≃-sym difference))
        (close-squares (value (xs zero)) (value (xs (suc zero))) (value (ys zero)) (value (ys (suc zero)))
          (proj₂ (xs zero)) (proj₂ (xs (suc zero))) (proj₂ (ys zero)) (proj₂ (ys (suc zero))) n
          (near zero) (near (suc zero)))
        where
        difference : (total ys trueQ +S -S total xs trueQ) ≃ (squares ys +S -S squares xs)
        difference = ≃-trans (+S-cong (total-true ys) (Bounded.-S-cong Leb (total-true xs)))
          (solve 3 (λ a b c → (a :+ c) :+ :- (b :+ c) := a :+ :- b) ≃-refl (squares ys) (squares xs) (constants 2 trueQ))
      at-θ (inj₂ u) ys near = ≈0⇒∣∣≤ (solve 1 (λ a → a :+ :- a := con (+ 0)) ≃-refl (constants 2 falseQ)) (0≤1/[1+] n)

  marginal : ContinuousMarginal {BoolQ} {BoolQ} L-lik ρ 2 tω q finq Near
  marginal = total , marg-total , log-continuous

------------------------------------------------------------------------
-- All together

private
  sizes : Sizes {BoolQ} {BoolQ} L-lik ρ 2 tω q finq Near 𝒳 sets s 1
  sizes = s≤s z≤n , (unit-box , bounded) , connected , s≤s (s≤s z≤n) , s-minimal 2 , s-sufficient

  right : ∀ π′ → RightOff {BoolQ} {BoolQ} L-lik ρ 2 tω q finq Near 𝒳 sets bad π′
  right π′ x _ = right-pair π′ (index (proj₁ x)) (index (proj₂ x))

hypotheses-at-two : HypothesesAtTwo
hypotheses-at-two = sizes , law , decreasing , embedder , marginal , atoms-π , proper , right

continuity-needed : ContinuityNeeded
continuity-needed = no-theorem , not-continuous
  where
  no-theorem : TheoremOneRightAnyHead → ⊥
  no-theorem theorem = not-sufficient′ (proj₁ (theorem {BoolQ} {BoolQ} L-lik ρ 2 tω q finq Near 𝒳 sets s 1
    sizes P bad law π (decreasing , embedder , marginal) proper (right π)) 3)
    where
    not-sufficient′ = proj₁ failure

  not-continuous : HeadContinuous q finq → ⊥
  not-continuous head = proj₁ failure (proj₁ (theorem-1-right {BoolQ} {BoolQ} L-lik ρ 2 tω q finq Near 𝒳 sets s 1
    sizes P bad law π (decreasing , embedder , marginal , head) proper (right π)) 3)
