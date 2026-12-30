{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- From size M to size N with any head at M: the proofs of
-- UAT.Pairs.AnyHeadStatements.
--
--   trained   E (q − θ)² for one truth, about its mean
--   blocks    ceiling of LinearHead with a block as one datum:
--             w + (1 + n) b = u + n b
--   coarse    b ≤ u
--   close     avg − θ = (q − θ) + (avg − q), in mean square; and for the
--             means, by Jensen for each truth, with bias of LinearHead
--   pooled    ceiling with g: w + N b = M (b + w / M) + j b
------------------------------------------------------------------------

open import Algebra.Core using (Op₁; Op₂)
open import Relation.Binary.Core using (Rel)
open import Data.Real.Abstract.Field.Structures using (IsOrderedHeytingField)
open import Data.Real.Abstract.Lattice.Structures using (IsPseudoOrderedLattice)
module UAT.Pairs.AnyHead
  {a ℓ ℓ₂ ℓ₃} {A : Set a} {_≈_ : Rel A ℓ} {_#_ : Rel A ℓ₂} {_<_ : Rel A ℓ₃}
  {_+_ _*_ : Op₂ A} { -_ : Op₁ A} {0# 1# : A} {_⊔_ _⊓_ : Op₂ A}
  (F : IsOrderedHeytingField _≈_ _#_ _+_ _*_ -_ 0# 1# _<_)
  (L : IsPseudoOrderedLattice _≈_ _<_ _⊔_ _⊓_) where

open import Algebra.Bundles using (CommutativeRing)
open import Data.Fin.Base using (Fin)
open import Data.Nat.Base using (ℕ; suc; _^_) renaming (_+_ to _+ℕ_)
open import Data.Product.Base using (_×_; _,_; proj₁; proj₂)
open import Level using (Level)

open IsOrderedHeytingField F
open import Data.Real.Abstract.Archimedean F using (fromℕ; 0≤fromℕ; fromℕ-+)
open import Data.Real.Abstract.Field.Properties F using (+-mono-≤; +-mono-≤ˡ; +-mono-≤-≤; square-nonneg)
import Data.Real.Abstract.Solver.Ring

open import UAT.Pairs.MetricStatements F L using (total)
open import UAT.Pairs.SpreadStatements F L using (Law)
open import UAT.Pairs.Floor F L using (0≤+; 0≤*; -1*; total-cong; total-*ˡ)
  renaming (mean-cong to law-cong; mean-+ to law-+; mean-*ˡ to law-*; mean-nonneg to law-nonneg)
open import UAT.Pairs.ScalingSizes F L using (*-monoˡ; ≤-addʳ; total-mono; total-swap)
open import UAT.Pairs.ScalingStatements F L using (Expectation)
open import UAT.Pairs.ScalingMeans F L using (module Means)
open import UAT.Pairs.SandwichStatements F L using (Posterior)
open import UAT.Pairs.LinearHead F L using (young; drawn-sum; bias; ceiling)
open import UAT.Pairs.PowerLaw F L using (power; sum; mean-sum; drawn-linear; about; 0≤var; square-mean)
open import UAT.Pairs.AnyHeadStatements F L

private
  CR : CommutativeRing a ℓ
  CR = record { isCommutativeRing = isCommutativeRing }

  sq : A → A
  sq x = x * x

  variable
    w₁ w₂ : Level

open Data.Real.Abstract.Solver.Ring CR using (solve; _:+_; _:*_; :-_; _:=_)

private
  law-mono : ∀ {K} (law : Law K) {f g : Fin K → A} → (∀ z → f z ≤ g z) → Law.mean law f ≤ Law.mean law g
  law-mono {K} law h = total-mono K (λ z → *-monoˡ (Law.positive law z) (h z))

  0≤one+ : ∀ {r} → 0# ≤ r → 0# ≤ (1# + r)
  0≤one+ = 0≤+ (<⇒≤ 0<1)

module _ {Ω : Set w₁} (Π : Expectation Ω) (θ : Ω → A) where

  open Expectation Π
  open Means Π using (mean-cong; mean-nonneg)

  module _ {K : ℕ} (law : Ω → Law K) (q : Fin K → A) (fit : Fit Π θ law q) where

    open Fit fit

    ok-gap : Ok (λ ω → sq (m ω - θ ω))
    ok-gap = ok-cong (λ ω → trans (solve 3 (λ o m θ → m :* m :+ ((:- (o :+ o)) :* (m :* θ) :+ θ :* θ) :=
        m :* m :+ ((:- (o :* (m :* θ) :+ o :* (m :* θ))) :+ θ :* θ)) refl 1# (m ω) (θ ω)) (ones ω))
      (ok-+ ok-mm (ok-+ (ok-* (- (1# + 1#)) ok-mθ) ok-θθ))
      where
      ones : ∀ ω → ((m ω * m ω) + ((- ((1# * (m ω * θ ω)) + (1# * (m ω * θ ω)))) + (θ ω * θ ω))) ≈ sq (m ω - θ ω)
      ones ω = trans (+-cong refl (+-cong (-‿cong (+-cong (*-identityˡ _) (*-identityˡ _))) refl))
        (solve 2 (λ m θ → m :* m :+ ((:- (m :* θ :+ m :* θ)) :+ θ :* θ) := (m :+ (:- θ)) :* (m :+ (:- θ))) refl (m ω) (θ ω))

    trained : Trained Π θ law q fit
    trained = ok-u , trans (mean-cong ok-u (λ ω → about (law ω) q (θ ω))) (mean-+ ok-gap ok-noise)
      where
      ok-u : Ok (λ ω → Law.mean (law ω) (λ z → sq (q z - θ ω)))
      ok-u = ok-cong (λ ω → sym (about (law ω) q (θ ω))) (ok-+ ok-gap ok-noise)

    0≤b : 0# ≤ b
    0≤b = mean-nonneg ok-gap (λ ω → square-nonneg _)

    b≤error : b ≤ error
    b≤error = ≤-respʳ-≈ (sym (proj₂ trained)) (≤-addʳ b (mean-nonneg ok-noise (λ ω → 0≤var (law ω) q)))

    module _ (exp : Op₁ A) {Δ : Set w₂} (E : Expectation Δ) (X : Posterior exp E) where

      blocks : Blocks Π θ law q fit exp E X
      blocks ex n t s P I D tn 0≤t 0<σ es info≤ loss≤ 1≤Pσ C 1≤C IC =
        ceiling Π statistic exp E X ex (suc n) t s P I D tn 0≤t 0<σ es info≤ loss≤ 1≤Pσ C 1≤C (≤-respˡ-≈ (*-cong refl same) IC)
        where
        same : (error + (fromℕ n * b)) ≈ (w + (fromℕ (suc n) * b))
        same = trans (+-cong (proj₂ trained) refl) (trans (solve 3 (λ b w n → (b :+ w) :+ n :* b := w :+ (b :+ n :* b)) refl b w (fromℕ n))
          (+-cong refl (trans (+-cong (sym (*-identityˡ b)) refl) (sym (distribʳ b 1# (fromℕ n))))))

      coarse : Coarse Π θ law q fit exp E X
      coarse ex n t s P I D tn 0≤t 0<σ es info≤ loss≤ 1≤Pσ 0≤I C 1≤C IC =
        blocks ex n t s P I D tn 0≤t 0<σ es info≤ loss≤ 1≤Pσ (fromℕ (suc n) * C) (≤-trans 1≤C more)
          (≤-trans (*-monoˡ 0≤I (+-mono-≤ˡ error (*-monoˡ (0≤fromℕ n) b≤error)))
            (≤-respˡ-≈ total′ (*-monoˡ (0≤fromℕ (suc n)) IC)))
        where
        one+ : ∀ x → (x + (fromℕ n * x)) ≈ (fromℕ (suc n) * x)
        one+ x = trans (+-cong (sym (*-identityˡ x)) refl) (sym (distribʳ x 1# (fromℕ n)))
        more : C ≤ (fromℕ (suc n) * C)
        more = ≤-respʳ-≈ (one+ C) (≤-addʳ C (0≤* (0≤fromℕ n) (≤-trans (<⇒≤ 0<1) 1≤C)))
        total′ : (fromℕ (suc n) * (I * error)) ≈ (I * (error + (fromℕ n * error)))
        total′ = trans (sym (one+ _)) (solve 3 (λ i u n → i :* u :+ n :* (i :* u) := i :* (u :+ n :* u)) refl I error (fromℕ n))

  module _ {R : ℕ} (law : Ω → Law R) (g : Fin R → A) (M : ℕ) (q : Fin (R ^ M) → A) (tM : A)
    (fg : Fit Π θ law g) (fq : Fit Π θ (λ ω → power (law ω) M) q) where

    private
      module G = Fit fg
      module Q = Fit fq

      block : Ω → Law (R ^ M)
      block ω = power (law ω) M

      avg : Ω → Fin (R ^ M) → A
      avg = average Π θ law g M q tM fg fq

    close : Close Π θ law g M q tM fg fq
    close δ r r′ N = first , bias Π G.statistic Q.m δ (ok-gap block q fq) N.ok-m means r r′ N.0≤r N.0≤r′ N.inverse
      where
      module N = Near N

      square : ∀ ω → Law.mean (block ω) (λ z → sq (avg ω z - θ ω)) ≈ (sq (G.m ω - θ ω) + (tM * G.noise ω))
      square ω = trans (law-cong (block ω) (λ z → one-sq (sum (law ω) g M z)))
        (trans (mean-sum (law ω) g M (λ y → sq ((1# * (tM * y)) - θ ω)) (λ e → let e′ = +-cong (*-cong refl (*-cong refl e)) refl in *-cong e′ e′))
          (trans (drawn-sum (law ω) g M tM 1# (θ ω) N.size)
            (+-cong (*-cong one one) (trans (*-cong (*-identityˡ 1#) refl) (*-identityˡ _)))))
        where
        one : ((1# * G.m ω) - θ ω) ≈ (G.m ω - θ ω)
        one = +-cong (*-identityˡ _) refl
        one-sq : ∀ y → sq ((tM * y) - θ ω) ≈ sq ((1# * (tM * y)) - θ ω)
        one-sq y = let e = +-cong (sym (*-identityˡ _)) refl in *-cong e e

      ok-right : Ok (λ ω → sq (G.m ω - θ ω) + (tM * G.noise ω))
      ok-right = ok-+ (ok-gap law g fg) (ok-* tM G.ok-noise)

      ok-uδ : Ok (λ ω → ((1# + r) * Law.mean (block ω) (λ z → sq (q z - θ ω))) + ((1# + r′) * Law.mean (block ω) (λ z → sq (avg ω z - q z))))
      ok-uδ = ok-+ (ok-* _ (proj₁ (trained block q fq))) (ok-* _ N.ok-far)

      each : ∀ ω → (sq (G.m ω - θ ω) + (tM * G.noise ω)) ≤
        (((1# + r) * Law.mean (block ω) (λ z → sq (q z - θ ω))) + ((1# + r′) * Law.mean (block ω) (λ z → sq (avg ω z - q z))))
      each ω = ≤-respˡ-≈ (square ω) (≤-respʳ-≈ (trans (law-+ (block ω) _ _) (+-cong (law-* (block ω) _ _) (law-* (block ω) _ _)))
        (law-mono (block ω) (λ z → young N.0≤r N.0≤r′ N.inverse (q z - θ ω) (avg ω z - q z) (avg ω z - θ ω)
          (solve 3 (λ q θ v → (q :+ (:- θ)) :+ (v :+ (:- q)) := v :+ (:- θ)) refl (q z) (θ ω) (avg ω z)))))

      first : G.T tM ≤ (((1# + r) * Q.error) + ((1# + r′) * δ))
      first = ≤-respˡ-≈ (trans (mean-+ (ok-gap law g fg) (ok-* tM G.ok-noise)) (+-cong refl (mean-* tM G.ok-noise)))
        (≤-trans (mean-mono ok-right ok-uδ each)
          (≤-respˡ-≈ (sym (trans (mean-+ (ok-* _ (proj₁ (trained block q fq))) (ok-* _ N.ok-far))
              (+-cong (mean-* _ (proj₁ (trained block q fq))) (mean-* _ N.ok-far))))
            (+-mono-≤ˡ _ (*-monoˡ (0≤one+ N.0≤r′) N.near))))

      centre : ∀ ω → Law.mean (block ω) (avg ω) ≈ G.m ω
      centre ω = trans (law-cong (block ω) (λ z → sym (+-identityʳ _)))
        (trans (mean-sum (law ω) g M (λ y → (tM * y) + 0#) (λ e → +-cong (*-cong refl e) refl))
          (trans (drawn-linear (law ω) g M tM 0#) (trans (+-identityʳ _) (trans (sym (*-assoc _ _ _)) (trans (*-cong N.size refl) (*-identityˡ _))))))

      difference : ∀ ω → Law.mean (block ω) (λ z → avg ω z - q z) ≈ (G.m ω - Q.m ω)
      difference ω = trans (law-cong (block ω) (λ z → +-cong refl (sym (-1* _))))
        (trans (law-+ (block ω) _ _) (+-cong (centre ω) (trans (law-* (block ω) _ q) (-1* _))))

      means : mean (λ ω → sq (G.m ω - Q.m ω)) ≤ δ
      means = ≤-trans (mean-mono N.ok-m N.ok-far (λ ω → ≤-respˡ-≈ (let e = trans (minus-0 _) (difference ω) in *-cong e e)
          (≤-respʳ-≈ (law-cong (block ω) (λ z → *-cong (minus-0 _) (minus-0 _))) (square-mean (block ω) (λ z → avg ω z - q z) 0#)))) N.near
        where
        minus-0 : ∀ x → (x - 0#) ≈ x
        minus-0 x = trans (+-cong refl (trans (sym (+-identityˡ _)) (-‿inverseʳ 0#))) (+-identityʳ x)

    module _ (exp : Op₁ A) {Δ : Set w₂} (E : Expectation Δ) (X : Posterior exp E) where

      pooled : Pooled Π θ law g M q tM fg fq exp E X
      pooled ex δ r r′ N j t s P I D tn 0≤t 0<σ es info≤ loss≤ 1≤Pσ 0≤I C 1≤C IC =
        ceiling Π G.statistic exp E X ex (M +ℕ j) t s P I D tn 0≤t 0<σ es info≤ loss≤ 1≤Pσ C 1≤C (≤-trans (*-monoˡ 0≤I bound) IC)
        where
        module N = Near N
        m′ j′ : A
        m′ = fromℕ M
        j′ = fromℕ j
        both : (G.T tM ≤ (((1# + r) * Q.error) + ((1# + r′) * δ))) × (G.b ≤ (((1# + r) * Q.b) + ((1# + r′) * δ)))
        both = close δ r r′ N
        split : ((m′ * G.T tM) + (j′ * G.b)) ≈ (G.w + (fromℕ (M +ℕ j) * G.b))
        split = trans (solve 5 (λ m j b w t → m :* (b :+ t :* w) :+ j :* b := (t :* m) :* w :+ (m :+ j) :* b) refl m′ j′ G.b G.w tM)
          (+-cong (trans (*-cong N.size refl) (*-identityˡ _)) (*-cong (sym (fromℕ-+ M j)) refl))
        join : ((m′ * (((1# + r) * Q.error) + ((1# + r′) * δ))) + (j′ * (((1# + r) * Q.b) + ((1# + r′) * δ)))) ≈
          (((1# + r) * ((m′ * Q.error) + (j′ * Q.b))) + ((1# + r′) * (fromℕ (M +ℕ j) * δ)))
        join = trans (solve 7 (λ m j c u b c′ δ → m :* (c :* u :+ c′ :* δ) :+ j :* (c :* b :+ c′ :* δ) :=
            c :* (m :* u :+ j :* b) :+ c′ :* ((m :+ j) :* δ)) refl m′ j′ (1# + r) Q.error Q.b (1# + r′) δ)
          (+-cong refl (*-cong refl (*-cong (sym (fromℕ-+ M j)) refl)))
        bound : (G.w + (fromℕ (M +ℕ j) * G.b)) ≤ (((1# + r) * ((m′ * Q.error) + (j′ * Q.b))) + ((1# + r′) * (fromℕ (M +ℕ j) * δ)))
        bound = ≤-respˡ-≈ split (≤-respʳ-≈ join
          (+-mono-≤-≤ (*-monoˡ (0≤fromℕ M) (proj₁ both)) (*-monoˡ (0≤fromℕ j) (proj₂ both))))

through : Through
through law k c φ M tM z = trans (*-cong refl (trans (total-swap M k _) (total-cong k (λ i → total-*ˡ M (c i) _))))
  (trans (sym (total-*ˡ k tM _)) (total-cong k (λ i → solve 3 (λ t c x → t :* (c :* x) := c :* (t :* x)) refl tM (c i) _)))
