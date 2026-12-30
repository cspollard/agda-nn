{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- The finite model of UAT.Pairs.FeatureExampleStatements meets every
-- hypothesis of UAT.Pairs.Feature.quality, which is applied to it.
--
-- The laws are those of UAT.Pairs.FeatureExampleModel.  Every number is
-- decided from the fractions of UAT.Pairs.FeatureFractions; each head is
-- compared with another by a function l with 1 + l at least the ratio of the
-- two (change and jensen, UAT.Pairs.FeatureTools).
------------------------------------------------------------------------

open import Algebra.Core using (Op₁; Op₂)
open import Relation.Binary.Core using (Rel)
open import Data.Real.Abstract.Field.Structures using (IsOrderedHeytingField)
open import Data.Real.Abstract.Lattice.Structures using (IsPseudoOrderedLattice)
module UAT.Pairs.FeatureExample
  {a ℓ ℓ₂ ℓ₃} {A : Set a} {_≈_ : Rel A ℓ} {_#_ : Rel A ℓ₂} {_<_ : Rel A ℓ₃}
  {_+_ _*_ : Op₂ A} { -_ : Op₁ A} {0# 1# : A} {_⊔_ _⊓_ : Op₂ A}
  (F : IsOrderedHeytingField _≈_ _#_ _+_ _*_ -_ 0# 1# _<_)
  (L : IsPseudoOrderedLattice _≈_ _<_ _⊔_ _⊓_) where

open import Data.Bool.Base using (Bool; true; false; if_then_else_)
open import Data.Fin.Base using (Fin; zero; suc)
open import Data.Product.Base using (_×_; _,_; proj₁; proj₂)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Data.Unit.Base using (tt)
open import Relation.Binary.PropositionalEquality.Core using (_≡_; refl)

open IsOrderedHeytingField F hiding (zero; refl)
open import Data.Real.Abstract.Archimedean F using (fromℕ)
open IsOrderedHeytingField F using () renaming (refl to ≈refl)
open import Data.Real.Abstract.Field.Properties F using (+-mono-≤ˡ; *-mono-≤-nonneg)

open import UAT.Pairs.ScalingSizes F L using (*-monoˡ; ≤-addʳ)
open import UAT.Pairs.ScalingStatements F L using (Expectation)
open import UAT.Pairs.SmoothStatements F L using (Exp)
open import UAT.Pairs.Sandwich F L using (module Exponential)
open import UAT.Pairs.FeatureStatements F L
open import UAT.Pairs.Feature F L using (loosen; quality)
open import UAT.Pairs.FeatureTools F L using (jensen; change)
open import UAT.Pairs.FeatureExampleStatements F L
open import UAT.Pairs.FeatureFractions F
open import UAT.Pairs.FeatureExampleModel F L
open import UAT.Pairs.FeatureExampleSums F L

open Sum using (SV; SV-val; S-cong; S-zero)

------------------------------------------------------------------------
-- The laws

private
  w₁ wQ₀ wQ : Sign × Datum → V
  w₁ = ⊢truth₁
  wQ₀ = ⊢head₁ (⊢n/ 1 7)
  wQ = ⊢head₁ (⊢n/ 1 5)

  wᴮ wR wH : Sign × Data → V
  wᴮ = ⊢truthᴮ
  wR = ⊢headᴮ (⊢n/ 1 7)
  wH = ⊢headᴮ (⊢n/ 1 11)

private
  pos₁ : Positive (two ×ˢ data-sum) w₁
  pos₁ = decide-≤ (two ×ˢ data-sum) (λ _ → 0V) w₁ tt
  one₁ : Total (two ×ˢ data-sum) w₁
  one₁ = eq! tt
  posQ₀ : Positive (two ×ˢ data-sum) wQ₀
  posQ₀ = decide-≤ (two ×ˢ data-sum) (λ _ → 0V) wQ₀ tt
  oneQ₀ : Total (two ×ˢ data-sum) wQ₀
  oneQ₀ = eq! tt
  posQ : Positive (two ×ˢ data-sum) wQ
  posQ = decide-≤ (two ×ˢ data-sum) (λ _ → 0V) wQ tt
  oneQ : Total (two ×ˢ data-sum) wQ
  oneQ = eq! tt
  posᴮ : Positive (two ×ˢ (data-sum ×ˢ data-sum)) wᴮ
  posᴮ = decide-≤ (two ×ˢ (data-sum ×ˢ data-sum)) (λ _ → 0V) wᴮ tt
  oneᴮ : Total (two ×ˢ (data-sum ×ˢ data-sum)) wᴮ
  oneᴮ = eq! tt
  posR : Positive (two ×ˢ (data-sum ×ˢ data-sum)) wR
  posR = decide-≤ (two ×ˢ (data-sum ×ˢ data-sum)) (λ _ → 0V) wR tt
  oneR : Total (two ×ˢ (data-sum ×ˢ data-sum)) wR
  oneR = eq! tt
  posH : Positive (two ×ˢ (data-sum ×ˢ data-sum)) wH
  posH = decide-≤ (two ×ˢ (data-sum ×ˢ data-sum)) (λ _ → 0V) wH tt
  oneH : Total (two ×ˢ (data-sum ×ˢ data-sum)) wH
  oneH = eq! tt

P₁ Q₀ Q : Expectation (Sign × Datum)
P₁ = law (two ×ˢ data-sum) w₁ pos₁ one₁
Q₀ = law (two ×ˢ data-sum) wQ₀ posQ₀ oneQ₀
Q  = law (two ×ˢ data-sum) wQ posQ oneQ

Pᴮ R H : Expectation (Sign × Data)
Pᴮ = law (two ×ˢ (data-sum ×ˢ data-sum)) wᴮ posᴮ oneᴮ
R  = law (two ×ˢ (data-sum ×ˢ data-sum)) wR posR oneR
H  = law (two ×ˢ (data-sum ×ˢ data-sum)) wH posH oneH

private
  ok : ∀ {X} (s : Sum X) w p o (f : X → A) → Expectation.Ok (law s w p o) f
  ok = law-ok

------------------------------------------------------------------------
-- From the ratio of two laws to the loss of one against the other

private
  step : ∀ {X : Set} (exp : Op₁ A) → Exp exp → (s : Sum X) (wP wU wV l : X → V) (e : V)
         {pP : Positive s wP} {oP : Total s wP} {pU : Positive s wU} {oU : Total s wU}
         {pV : Positive s wV} {oV : Total s wV} →
         (∀ z → Le (wU z) (wV z *V (1V +V l z))) →
         Le (SV s (λ z → wP z *V l z)) e →
         ∀ k → Within exp (law s wP pP oP) (law s wU pU oU) k → Within exp (law s wP pP oP) (law s wV pV oV) (k + val e)
  step exp ex s wP wU wV l e {pP} {oP} {pU} {oU} {pV} {oV} ratio small k within =
    loosen exp ex P V′ (k + Expectation.mean P lf) (k + val e)
      (+-mono-≤ˡ k (≤-respˡ-≈ (sym (mean-V s wP pP oP lf l (λ _ → ≈refl))) (le small)))
      (change exp ex P U V′ lf (ok s wP pP oP) (ok s wU pU oU) density k within)
    where
    open Exp ex
    open Exponential ex
    P U V′ : Expectation _
    P = law s wP pP oP
    U = law s wU pU oU
    V′ = law s wV pV oV
    lf : _ → A
    lf z = val (l z)
    density : ∀ f → Expectation.mean U (λ z → exp (f z - lf z)) ≤ Expectation.mean V′ (λ z → exp (f z))
    density f = ≤-respˡ-≈ (sym (law-mean s wU pU oU _)) (≤-respʳ-≈ (sym (law-mean s wV pV oV _)) (Sum.S-mono s point))
      where
      point : ∀ z → (val (wU z) * exp (f z - lf z)) ≤ (val (wV z) * exp (f z))
      point z = ≤-trans (*-mono-≤-nonneg (0≤exp _) (le (ratio z)))
        (≤-respˡ-≈ (sym (*-assoc _ _ _)) (*-monoˡ (le (pV z))
          (≤-respʳ-≈ (trans (sym (exp-+ _ _)) (exp-cong (trans (+-comm _ _) (trans (+-assoc _ _ _)
              (trans (+-cong ≈refl (-‿inverseˡ _)) (+-identityʳ _))))))
            (*-mono-≤-nonneg (0≤exp _) (above (lf z))))))

------------------------------------------------------------------------
-- The ratios, less one

private
  _==_ : Fin 2 → Fin 2 → Bool
  zero  == zero  = true
  suc _ == suc _ = true
  _     == _     = false

  -- P₁ / Q₀ − 1: strong or weak, θ agreeing with the sign or not
  l-floor : Sign × Datum → V
  l-floor (θ , (s , zero))  = if θ == s then lit (4 / 1 - 0) else lit (2 / 0 - 1)
  l-floor (θ , (s , suc _)) = if θ == s then lit (4 / 0 - 1) else lit (2 / 1 - 0)

  -- Q₀ / Q − 1
  l-φ : Sign × Datum → V
  l-φ (θ , (s , _)) = if θ == s then lit (15 / 0 - 1) else lit (7 / 1 - 0)

  -- R / H − 1
  l-N : Sign × Data → V
  l-N (θ , ((s , _) , (s′ , _))) = if s == s′ then (if θ == s then lit (7 / 1 - 0) else lit (3 / 0 - 1)) else 0V

  -- Pᴮ / R − 1
  l-R : Sign × Data → V
  l-R (θ , ((s , zero) , (s′ , zero))) = if s == s′ then (if θ == s then lit (62 / 11 - 0) else lit (20 / 0 - 11)) else 0V
  l-R (θ , ((s , zero) , (s′ , suc _))) = if s == s′ then 0V else (if θ == s then lit (1 / 1 - 0) else lit (1 / 0 - 1))
  l-R (θ , ((s , suc _) , (s′ , zero))) = if s == s′ then 0V else (if θ == s′ then lit (1 / 1 - 0) else lit (1 / 0 - 1))
  l-R (θ , ((s , suc _) , (s′ , suc _))) = if s == s′ then (if θ == s then lit (2 / 0 - 1) else lit (0 / 1 - 0)) else 0V

------------------------------------------------------------------------
-- The ideal estimates

private
  signed : Sign → Frac → V
  signed zero    q = lit q
  signed (suc _) q = negV (lit q)

  c₁V : Datum → V
  c₁V (s , zero)  = signed s (1 / 1 - 0)
  c₁V (s , suc _) = 0V

  cᴮV : Data → V
  cᴮV ((s , zero) , (s′ , zero))   = if s == s′ then signed s (20 / 16 - 0) else 0V
  cᴮV ((s , zero) , (_ , suc _))   = signed s (1 / 1 - 0)
  cᴮV ((_ , suc _) , (s′ , zero))  = signed s′ (1 / 1 - 0)
  cᴮV ((_ , suc _) , (_ , suc _))  = 0V

  estV : Datum → V
  estV (s , _) = ⊢n/ 1 2 *V ±V s

  c₁ : Fin 1 → Datum → A
  c₁ _ x = val (c₁V x)

  cᴮ : Fin 1 → Data → A
  cᴮ _ y = val (cᴮV y)

  avgV : (Datum → V) → Data → V
  avgV f y = ½V *V Σ₂ (λ b → f (block b y))

  distV : (Data → V) → (Data → V) → V
  distV f g = SV (two ×ˢ (data-sum ×ˢ data-sum)) (λ z → wᴮ z *V (((g (proj₂ z) -V f (proj₂ z)) *V (g (proj₂ z) -V f (proj₂ z))) +V 0V))

  dist-value : ∀ f g → dist² Pᴮ {1} (λ _ y → val (f y)) (λ _ y → val (g y)) ≈ val (distV f g)
  dist-value f g = mean-V (two ×ˢ (data-sum ×ˢ data-sum)) wᴮ posᴮ oneᴮ _
    (λ z → ((g (proj₂ z) -V f (proj₂ z)) *V (g (proj₂ z) -V f (proj₂ z))) +V 0V) (λ _ → ≈refl)

------------------------------------------------------------------------
-- From M to N

private
  marginˡ : ∀ θ x → Eqv (SV data-sum (λ y → wᴮ (θ , (x , y)))) (w₁ (θ , x))
  marginˡ θ x = decide-≈ (two ×ˢ data-sum) (λ z → SV data-sum (λ y → wᴮ (proj₁ z , (proj₂ z , y)))) w₁ tt (θ , x)

  marginʳ : ∀ θ y → Eqv (SV data-sum (λ x → wᴮ (θ , (x , y)))) (w₁ (θ , y))
  marginʳ θ y = decide-≈ (two ×ˢ data-sum) (λ z → SV data-sum (λ x → wᴮ (proj₁ z , (x , proj₂ z)))) w₁ tt (θ , y)

  copies : Copies P₁ Pᴮ block
  copies zero f _ = ok (two ×ˢ (data-sum ×ˢ data-sum)) wᴮ posᴮ oneᴮ _ , firsts data-sum data-commutes w₁ wᴮ pos₁ one₁ posᴮ oneᴮ marginˡ marginʳ f
  copies (suc _) f _ = ok (two ×ˢ (data-sum ×ˢ data-sum)) wᴮ posᴮ oneᴮ _ , seconds data-sum data-commutes w₁ wᴮ pos₁ one₁ posᴮ oneᴮ marginˡ marginʳ f

------------------------------------------------------------------------
-- The tails, datum by datum

private
  condV : Datum → Sign → V
  condV x θ = ½V +V (⊢n/ 1 5 *V (±V θ *V ±V (proj₁ x)))

  zV : Datum → Sign → V
  zV x θ = ±V θ -V estV x

  quarter cV λV : V
  quarter = ½V *V ½V
  cV = ⊢n/ 4 2
  λV = ⊢n/ 64 8

  positive : ∀ x θ → Le 0V (condV x θ)
  positive x θ = decide-≤ (data-sum ×ˢ two) (λ _ → 0V) (λ z → condV (proj₁ z) (proj₂ z)) tt (x , θ)

  ones : ∀ x → Eqv (SV two (condV x)) 1V
  ones = decide-≈ data-sum (λ x → SV two (condV x)) (λ _ → 1V) tt

  upper : ∀ x θ → Le (zV x θ) cV
  upper x θ = decide-≤ (data-sum ×ˢ two) (λ z → zV (proj₁ z) (proj₂ z)) (λ _ → cV) tt (x , θ)

  lower : ∀ x θ → Le (negV cV) (zV x θ)
  lower x θ = decide-≤ (data-sum ×ˢ two) (λ _ → negV cV) (λ z → zV (proj₁ z) (proj₂ z)) tt (x , θ)

  centred : ∀ x → Eqv (SV two (λ θ → condV x θ *V zV x θ)) 0V
  centred = decide-≈ data-sum (λ x → SV two (λ θ → condV x θ *V zV x θ)) (λ _ → 0V) tt

  splits : ∀ θ x → Eqv (wQ (θ , x)) (quarter *V condV x θ)
  splits θ x = decide-≈ (two ×ˢ data-sum) wQ (λ z → quarter *V condV (proj₂ z) (proj₁ z)) tt (θ , x)

  light : ∀ exp → Exp exp → (d : Estimate P₁ {1}) →
    Expectation.mean Q (λ z → exp (probe P₁ exp T est λ′ d z)) ≤ 1#
  light exp ex d = mixture data-sum data-commutes wQ posQ oneQ (λ _ → quarter) condV splits (λ _ → le! tt) (eq! tt)
    (λ x θ → exp (probe P₁ exp T est λ′ d (θ , x))) at-datum
    where
    open Exp ex

    at-datum : ∀ x → Sum.S two (λ θ → val (condV x θ) * exp (probe P₁ exp T est λ′ d (θ , x))) ≤ 1#
    at-datum x = ≤-respˡ-≈ (Sum.S-cong two {λ θ → val (condV x θ) * exp ((D * val (zV x θ)) - c₂)}
        {λ θ → val (condV x θ) * exp (probe P₁ exp T est λ′ d (θ , x))} (λ θ → *-cong ≈refl (exp-cong (exponent θ))))
      (tail-two (condV x) (zV x) cV (positive x) (ones x) (le! tt) (upper x) (lower x) (centred x) exp ex D)
      where
      D c₂ : A
      D = d zero x
      c₂ = (½ * (fromℕ 4 * sq (val cV))) * sq D

      exponent : ∀ θ → ((D * val (zV x θ)) - c₂) ≈ probe P₁ exp T est λ′ d (θ , x)
      exponent θ = +-cong (sym (+-identityʳ _)) (-‿cong (*-cong (*-cong ≈refl (sym (eq {λV} {natV 4 *V (cV *V cV)} (eq! tt))))
        (sym (+-identityʳ _))))

------------------------------------------------------------------------
-- The example

exists-example : Exists
exists-example exp ex = record
  { P₁ = P₁ ; Q₀ = Q₀ ; Q = Q ; Pᴮ = Pᴮ ; R = R ; H = H
  ; is-P₁ = is₁ w₁ ; is-Q₀ = is₁ wQ₀ ; is-Q = is₁ wQ
  ; is-Pᴮ = isᴮ wᴮ ; is-R = isᴮ wR ; is-H = isᴮ wH
  ; copies = copies
  ; products₁ = products₁
  ; productsᴮ = productsᴮ
  ; at-floor = at-floor
  ; trained = trained
  ; trainedᴮ = trainedᴮ
  ; setting = setting
  ; features = (λ _ _ → ≈refl) , (λ _ _ → ≈refl)
  ; estimates = (λ _ _ → ≈refl) , (λ _ _ → ≈refl)
  ; mismatch≤ = mismatch≤
  ; error≤ = error≤
  ; gap≤ = gap≤
  ; quality = quality P₁ Pᴮ block ½ exp Embedded Pooled ex copies products₁ productsᴮ size
      Q₀ floor (inj₁ refl) at-floor Q eφ trained H eN trainedᴮ R S λ′ (inj₁ refl) setting
      p q 0# (le {0V} {pV} (le! tt)) (le {0V} {qV} (le! tt)) ≤-refl mismatch≤ error≤ gap≤
  }
  where
  is₁ : ∀ (w : Sign × Datum → V) {pos one} → IsLaw₁ (λ z → val (w z)) (law (two ×ˢ data-sum) w pos one)
  is₁ w {pos} {one} = ok (two ×ˢ data-sum) w pos one , law-mean (two ×ˢ data-sum) w pos one

  isᴮ : ∀ (w : Sign × Data → V) {pos one} → IsLawᴮ (λ z → val (w z)) (law (two ×ˢ (data-sum ×ˢ data-sum)) w pos one)
  isᴮ w {pos} {one} = ok (two ×ˢ (data-sum ×ˢ data-sum)) w pos one , law-mean (two ×ˢ (data-sum ×ˢ data-sum)) w pos one

  Embedded : Expectation (Sign × Datum) → Set _
  Embedded U = (U ≡ Q₀) ⊎ (U ≡ Q)

  Pooled : Expectation (Sign × Data) → Set _
  Pooled U = (U ≡ R) ⊎ (U ≡ H)

  floorV eφV eNV SVal pV qV : V
  floorV = ⊢n/ 1 14
  eφV = ⊢n/ 1 127
  eNV = ⊢n/ 27 2047
  SVal = ⊢n/ 1 15
  pV = ⊢n/ 5 23
  qV = ⊢n/ 25 23

  products₁ : Products P₁
  products₁ _ _ _ _ = ok (two ×ˢ data-sum) w₁ pos₁ one₁ _

  productsᴮ : Products Pᴮ
  productsᴮ _ _ _ _ = ok (two ×ˢ (data-sum ×ˢ data-sum)) wᴮ posᴮ oneᴮ _

  size : (½ * fromℕ 2) ≈ 1#
  size = eq {½V *V natV 2} {1V} (eq! tt)

  at-floor : Within exp P₁ Q₀ floor
  at-floor = loosen exp ex P₁ Q₀ (0# + floor) floor (≤-reflexive (+-identityˡ floor))
    (step exp ex (two ×ˢ data-sum) w₁ w₁ wQ₀ l-floor floorV (decide-≤ (two ×ˢ data-sum) w₁ (λ z → wQ₀ z *V (1V +V l-floor z)) tt) (le! tt) 0# (jensen exp ex P₁ (ok (two ×ˢ data-sum) w₁ pos₁ one₁)))

  trained : Excess exp P₁ Embedded Q eφ
  trained _ (inj₁ refl) k within = step exp ex (two ×ˢ data-sum) w₁ wQ₀ wQ l-φ eφV (decide-≤ (two ×ˢ data-sum) wQ₀ (λ z → wQ z *V (1V +V l-φ z)) tt) (le! tt) k within
  trained _ (inj₂ refl) k within = loosen exp ex P₁ Q k (k + eφ) (≤-addʳ k (le {0V} {eφV} (le! tt))) within

  trainedᴮ : Excess exp Pᴮ Pooled H eN
  trainedᴮ _ (inj₁ refl) k within = step exp ex (two ×ˢ (data-sum ×ˢ data-sum)) wᴮ wR wH l-N eNV (decide-≤ (two ×ˢ (data-sum ×ˢ data-sum)) wR (λ z → wH z *V (1V +V l-N z)) tt) (le! tt) k within
  trainedᴮ _ (inj₂ refl) k within = loosen exp ex Pᴮ H k (k + eN) (≤-addʳ k (le {0V} {eNV} (le! tt))) within

  zeros₁ : ∀ x → Eqv (Σ₂ (λ θ → w₁ (θ , x) *V (±V θ -V c₁V x))) 0V
  zeros₁ = decide-≈ data-sum (λ x → Σ₂ (λ θ → w₁ (θ , x) *V (±V θ -V c₁V x))) (λ _ → 0V) tt

  zerosᴮ : ∀ y → Eqv (Σ₂ (λ θ → wᴮ (θ , y) *V (±V θ -V cᴮV y))) 0V
  zerosᴮ = decide-≈ (data-sum ×ˢ data-sum) (λ y → Σ₂ (λ θ → wᴮ (θ , y) *V (±V θ -V cᴮV y))) (λ _ → 0V) tt

  centre₁ : Centre P₁ T c₁
  centre₁ = record
    { square-T = λ _ → ok (two ×ˢ data-sum) w₁ pos₁ one₁ _ , ok (two ×ˢ data-sum) w₁ pos₁ one₁ _
    ; square-c = λ _ → ok (two ×ˢ data-sum) w₁ pos₁ one₁ _ , ok (two ×ˢ data-sum) w₁ pos₁ one₁ _
    ; orthogonal = λ _ g _ → orthogonal data-sum data-commutes w₁ c₁V pos₁ one₁ zeros₁ g
    }

  centreᴮ : Centre Pᴮ T cᴮ
  centreᴮ = record
    { square-T = λ _ → ok (two ×ˢ (data-sum ×ˢ data-sum)) wᴮ posᴮ oneᴮ _ , ok (two ×ˢ (data-sum ×ˢ data-sum)) wᴮ posᴮ oneᴮ _
    ; square-c = λ _ → ok (two ×ˢ (data-sum ×ˢ data-sum)) wᴮ posᴮ oneᴮ _ , ok (two ×ˢ (data-sum ×ˢ data-sum)) wᴮ posᴮ oneᴮ _
    ; orthogonal = λ _ g _ → orthogonal (data-sum ×ˢ data-sum)
        (×-commutes data-sum data-sum data-commutes data-commutes) wᴮ cᴮV posᴮ oneᴮ zerosᴮ g
    }

  eR : V
  eR = SV (two ×ˢ (data-sum ×ˢ data-sum)) (λ z → wᴮ z *V l-R z)

  regret : Regret Pᴮ exp cᴮ s R S
  regret = loosen exp ex Pᴮ R (0# + val eR) (S + (½ * dist² Pᴮ cᴮ s)) bound
    (step exp ex (two ×ˢ (data-sum ×ˢ data-sum)) wᴮ wᴮ wR l-R eR (decide-≤ (two ×ˢ (data-sum ×ˢ data-sum)) wᴮ (λ z → wR z *V (1V +V l-R z)) tt) (le! tt) 0# (jensen exp ex Pᴮ (ok (two ×ˢ (data-sum ×ˢ data-sum)) wᴮ posᴮ oneᴮ)))
    where
    bound : (0# + val eR) ≤ (S + (½ * dist² Pᴮ cᴮ s))
    bound = ≤-respˡ-≈ (sym (+-identityˡ _)) (≤-respʳ-≈ (+-cong ≈refl (*-cong ≈refl (sym (dist-value cᴮV (avgV estV)))))
      (le {eR} {SVal +V (½V *V distV cᴮV (avgV estV))} (le! tt)))

  setting : Setting P₁ Pᴮ block {1} ½ exp Q R S λ′
  setting = record
    { T = T ; U = T ; cᴮ = cᴮ ; s = s ; c₁ = c₁ ; est = est
    ; centre₁ = centre₁
    ; centreᴮ = centreᴮ
    ; square-est = λ _ → ok (two ×ˢ data-sum) w₁ pos₁ one₁ _ , ok (two ×ˢ data-sum) w₁ pos₁ one₁ _
    ; square-s = λ _ → ok (two ×ˢ (data-sum ×ˢ data-sum)) wᴮ posᴮ oneᴮ _ , ok (two ×ˢ (data-sum ×ˢ data-sum)) wᴮ posᴮ oneᴮ _
    ; 0<λ = <-≤-trans 0<1 (le {1V} {λV} (le! tt))
    ; tails = record { ok = λ _ _ → ok (two ×ˢ data-sum) wQ posQ oneQ _ ; light = λ d _ → light exp ex d }
    ; regret = regret
    }

  mismatch≤ : Setting.mismatch setting ≤ sq p
  mismatch≤ = ≤-respˡ-≈ (sym (dist-value cᴮV (avgV c₁V))) (le {distV cᴮV (avgV c₁V)} {pV *V pV} (le! tt))

  error≤ : (λ′ * ((floor + eφ) + (floor + eφ))) ≤ sq q
  error≤ = le {λV *V ((floorV +V eφV) +V (floorV +V eφV))} {qV *V qV} (le! tt)

  gap≤ : Setting.gap setting ≤ sq 0#
  gap≤ = ≤-respˡ-≈ (sym (dist-value (avgV estV) (avgV estV))) (le {distV (avgV estV) (avgV estV)} {0V *V 0V} (le! tt))
