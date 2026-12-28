{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- The example of Stats.Pairs.FinalExample: N data and two posteriors.
--
--   𝒳 = Wᴺ, P the law of N independent data under θ = true, of mass 1
--   𝒵 = W ∋ the pool z = Σᵢ min (xᵢ , 1), with the coordinate
--       zᵗ z = min (z , N), bounded everywhere and equal to z on pools
--   r   the posterior given the pool, log-weights (0 , z − N a); the
--       true posterior is p = r ∘ T
--   q   a head that is wrong at θ = true by d: log-weights (d , z − N a)
--
-- For every N, KL(r ‖ q) lies between c d² / 16, with c > 0, and d²;
-- here d = e^{−1} is the error of q.
------------------------------------------------------------------------

open import QBS.Classical using (LEM₁; lemOf)

module Stats.Pairs.FinalExampleData (lem₁ : LEM₁) where

open import Data.Empty using (⊥)
open import Data.Fin.Base using (Fin; zero; suc)
open import Data.Nat.Base using (ℕ; zero; suc)
open import Data.Product.Base using (Σ-syntax; _×_; _,_; proj₁; proj₂)
open import Function.Bundles using (_⟨$⟩_)

open import QBS.Core
open import QBS.Analysis.Lebesgue using (module Lebesgue)
open import QBS.Analysis.LowerReals using (Cut; mk⊑; module _⊑_)
open import QBS.Analysis.LowerRealsMin using (_⊓_)
open import QBS.Analysis.Meas using (module Meas)
open import QBS.Analysis.Omega using (module OmegaSemiring)
open import QBS.Analysis.SgLinAlg using (module SgLinAlg)
open import QBS.Analysis.Signed using (SubSemiring)
open import QBS.Analysis.SignedOmega using (module Bounded)
open import QBS.Continuous.FinProd using (module FinProd)
open import QBS.Continuous.Product using (module Product)
open import QBS.Continuous.SFiniteReweight using (module SFiniteReweight)
open import QBS.Continuous.SignedOrderTotal using (module SignedOrderTotal)
open import QBS.Continuous.SupTest using (module SupTest)
open import QBS.Continuous.Sample using (S)
open import QBS.Continuous.SFinite using (module SFinite)
open import QBS.Continuous.ExpWeight using (module ExpWeight)
open import QBS.Continuous.SFiniteStrong using (module SFiniteStrong)
open import QBS.Continuous.SignedTest using (module SignedTest)
open import QBS.Continuous.Weights using (module Weights)
open import QBS.Inference.EmbeddingSizeStatements using (module EmbeddingSizeStatements)
open import QBS.Reals.EmbeddingSize using (module EmbeddingSizeReals)
open import QBS.BoolQ using (module BoolOn)
open import QBS.Reals.SignedInstance using (module SignedInstance)

open Lebesgue (lemOf lem₁) using (A)
open OmegaSemiring A using (_≈_; _≤_; 0#; 1#; sym; trans; +-cong; +-identityʳ; +-mono; ≤-trans; ≤-reflexive;
  ≤-antisym;
  *-cong; *-identityʳ; *-mono)
  renaming (_+_ to _⊕_; _*_ to _·_; refl to ≈refl)
open Bounded A using (Bnd; Sg; _≃_; _+S_; _*S_; -S_; 0S; 1S; finite; signedRing)
open Sg
open SubSemiring finite using (Is-0; Is-1; Is-+)
open SgLinAlg signedRing using () renaming (Σ to ΣS)
open Meas (lemOf lem₁) using (Meas-⊓; Meas-const)
open FinProd lem₁ using (ΠQ; projQ; prodⁿ; mass-prodⁿ)
open Weights (lemOf lem₁) using (WQ; constW)
open SFinite (lemOf lem₁) using (module C; XW; ∫ᴹ; ∫ᴹ-cong)
open SFiniteStrong (lemOf lem₁) using (fixH)
open SFiniteReweight (lemOf lem₁) using (mulH)
open Product (lemOf lem₁) using (cmul)
open SupTest (lemOf lem₁) using (∫ᴹ-monoX)
open SignedOrderTotal lem₁ using (_<S_; ≤S-stable; ≤S⇒≯S)
open ExpWeight lem₁ using (expW; expWT; atSg; expW-cong; expW-0)
open SignedTest lem₁ using (SgT; FinT)
open EmbeddingSizeStatements lem₁ using (at)
open EmbeddingSizeReals lem₁ using (expS; isNaturalExp)
open BoolOn S using (trueQ)
open SignedInstance lem₁ using (isArchimedean)
  renaming (isOrderedHeytingField to F; isPseudoOrderedLattice to L)
open Hom using (map)
open QBS using () renaming (∣_∣ to Pt)

open import Data.Real.Abstract.Field.Structures using (module IsOrderedHeytingField)
open IsOrderedHeytingField F using (_-_; <⇒≤; 0<1; *-pos) renaming (_≤_ to _≤F_; refl to refl-S; sym to sym-S;
  trans to trans-S; +-cong to +S-cong; -‿cong to -S-cong; ≤-respˡ-≈ to ≤F-respˡ;
  +-identityˡ to +S-identityˡ)
open IsOrderedHeytingField F using () renaming (≤-respʳ-≈ to ≤F-respʳ)
open import Data.Real.Abstract.Field.Properties F using (0≤+0≤; square-nonneg; -‿anti-≤)
open import Data.Real.Abstract.Field.Abs F L using (0≤*0≤; -0≈0)
open import Data.Real.Abstract.Exp.Natural using (module IsNaturalExp)
open IsNaturalExp isNaturalExp using (isExp; exp-0)
open import Data.Real.Abstract.Exp.Properties isExp using (exp-pos; exp-mono-≤)
open import Data.Real.Abstract.Exp.Cosh isNaturalExp isArchimedean using (cosh-square)

open import UAT.Pairs.SmallStatements F L isNaturalExp using (sumᶠ; sixteen; Normalises)
open import UAT.Pairs.SmallSquare F L isNaturalExp using (sum-cong)
open import UAT.Pairs.FinalAlgebra F L isNaturalExp using (cosh-four)
open import UAT.Pairs.FinalArithmetic F L isNaturalExp using (two-point; sum-shift; sum-range)
import UAT.Pairs.SplitStatements F L isNaturalExp as Alg

open import Stats.Pairs.AverageFreeBase lem₁ using (FT; ft; val; _⊕ᵗ_; negᵗ; κᵗ; _∘ᵗ_; val-+; val-κ)
open import Stats.Pairs.LossBase lem₁ using (Val; val-*; val-le; nn; nn-val)
import Stats.Pairs.PerfectExample lem₁ as PE
open import Stats.Pairs.SplitStatements lem₁
open import Stats.Pairs.SplitParts lem₁ using (ΣH; val-sum; val-same)
open import Stats.Pairs.SmallUniform lem₁ using (val-reflect)
open import Stats.Pairs.Split lem₁ using (normal-exists; kl-exists; nothing-lost)
open import Stats.Pairs.TrainedStatements lem₁ using (pool)
open import Stats.Pairs.FinalStatements lem₁
open import Stats.Pairs.SmallExampleModel lem₁
open import Stats.Pairs.SmallExampleLoss lem₁ using (expsq; normaliser)

------------------------------------------------------------------------
-- min (z , m)

private
  meet≤ˡ : ∀ (x y : Cut) → (x ⊓ y) ≤ x
  meet≤ˡ x y = mk⊑ (λ _ m → proj₁ m)

  meet≤ʳ : ∀ (x y : Cut) → (x ⊓ y) ≤ y
  meet≤ʳ x y = mk⊑ (λ _ m → proj₂ m)

  meet-glb : ∀ {z x y : Cut} → z ≤ x → z ≤ y → z ≤ (x ⊓ y)
  meet-glb f g = mk⊑ (λ q m → _⊑_.ap f q m , _⊑_.ap g q m)

  meet-cong : ∀ {x y : Cut} (m : Cut) → x ≈ y → (x ⊓ m) ≈ (y ⊓ m)
  meet-cong {x} {y} m e =
    ≤-antisym (meet-glb (≤-trans (meet≤ˡ x m) (≤-reflexive e)) (meet≤ʳ x m))
              (meet-glb (≤-trans (meet≤ˡ y m) (≤-reflexive (sym e))) (meet≤ʳ y m))

capH : Cut → Hom S WQ WQ
capH m = record
  { map = record { to = λ x → x ⊓ m ; cong = meet-cong m }
  ; map-random = λ mα → Meas-⊓ mα (Meas-const m)
  }

-- the error of the head q.  Abstract: unfolding an exponential of signed
-- values does not end
abstract
  d : Sg
  d = expS (-S 1S)

  0<d : 0S <S d
  0<d = exp-pos _

  d≤1 : d ≤F 1S
  d≤1 = ≤F-respʳ exp-0 (exp-mono-≤ (≤F-respʳ -0≈0F (-‿anti-≤ (<⇒≤ 0<1))))
    where
    -0≈0F : (-S 0S) ≃ 0S
    -0≈0F = -0≈0

private
  0≤square : 0S ≤F (d *S d)
  0≤square = square-nonneg d

  0≤sixteen : 0S ≤F sixteen
  0≤sixteen = 0≤*0≤ (0≤+0≤ 0≤two 0≤two) (0≤+0≤ 0≤two 0≤two)
    where
    0≤two : 0S ≤F (1S +S 1S)
    0≤two = 0≤+0≤ (<⇒≤ 0<1) (<⇒≤ 0<1)

-- two-point for heads of the pool, over variables: at the terms of the
-- example the heap is exhausted
two-heads : ∀ (y : Pt WQ) (r q J B : Logs {2} WQ) (ur uq : FT WQ) (w t M e′ : Sg) →
  Density {2} {WQ} r → Density {2} {WQ} q →
  (∀ i → val (r i) y ≃ (val (J i) y - val ur y)) → (∀ i → val (q i) y ≃ (val (B i) y - val uq y)) →
  val (J zero) y ≃ 0S → val (J (suc zero)) y ≃ t → val (B zero) y ≃ e′ → val (B (suc zero)) y ≃ t →
  0S ≤F e′ → e′ ≤F 1S → 0S ≤F M → t ≤F M → (-S t) ≤F M → ((expS (0S - w) +S (expS (M - w) +S 0S)) ≃ 1S) →
  (Alg.kl (λ i → val (r i) y) (λ i → val (q i) y) ≤F (e′ *S e′)) ×
  ((expS ((-S M) - w) *S (e′ *S e′)) ≤F (sixteen *S Alg.kl (λ i → val (r i) y) (λ i → val (q i) y)))
two-heads y r q J B ur uq w t M e′ Dr Dq r≈ q≈ J0 J1 B0 B1 0≤e e≤1 0≤M t≤M -t≤M nw =
  two-point expsq (cosh-four cosh-square) (λ i → val (r i) y) (λ i → val (q i) y) (λ i → val (J i) y)
    (λ i → val (B i) y) (val ur y) (val uq y) w t M e′ (Dr y) (Dq y) r≈ q≈ J0 J1 B0 B1 0≤e e≤1 0≤M t≤M -t≤M nw

------------------------------------------------------------------------
-- N data

module At (N : ℕ) where

  𝒳 𝒵 : QBS S
  𝒳 = ΠQ N (λ _ → WQ)
  𝒵 = WQ

  sets : Pt 𝒳 → Fin N → Datum
  sets x i = map (projQ N (λ _ → WQ) i) ⟨$⟩ x

  P : C.Pre (XW 𝒳)
  P = prodⁿ N (λ _ → WQ) (λ _ → PE.ν)

  private
    ν-mass : ∫ᴹ {WQ} PE.ν (constW {WQ} 1#) ≈ 1#
    ν-mass = trans (∫ᴹ-cong {WQ} PE.ν {constW {WQ} 1#} {fixH {BoolOn.BoolQ S} {WQ} trueQ (expWT PE.draw)}
        (λ x → sym (trans (expW-cong {at s fin x trueQ} {0S} (sv-true x)) expW-0)))
      (PE.normalised trueQ)

  T : Hom S 𝒳 𝒵
  T = ΣH {𝒳} N (λ i → _∘H_ S PE.clampH (projQ N (λ _ → WQ) i))

  -- N, the largest pool
  most : ℕ → Cut
  most zero    = 0#
  most (suc n) = 1# ⊕ most n

  private
    most-bnd : ∀ n → Bnd (most n)
    most-bnd zero    = Is-0
    most-bnd (suc n) = Is-+ Is-1 (most-bnd n)

    sum≤ : ∀ n (g : Fin n → Hom S 𝒳 WQ) x → (∀ i → (map (g i) ⟨$⟩ x) ≤ 1#) →
      (map (ΣH {𝒳} n g) ⟨$⟩ x) ≤ most n
    sum≤ zero    g x le = ≤-reflexive ≈refl
    sum≤ (suc n) g x le = +-mono (le zero) (sum≤ n (λ i → g (suc i)) x (λ i → le (suc i)))

  zᵗ : FT 𝒵
  zᵗ = ft (capH (most N) , constW {WQ} 0#)
          (λ z → (let m , h = most-bnd N in m , ≤-trans (meet≤ʳ z (most N)) h) , Is-0)

  pooled : Pt 𝒳 → Sg
  pooled x = sumᶠ (λ k → tv (sets x k))

  zᵗ-pool : ∀ x → val zᵗ (map T ⟨$⟩ x) ≃ pooled x
  zᵗ-pool x = val-same {val zᵗ (map T ⟨$⟩ x)} {pooled x} left right
    where
    Tx = map T ⟨$⟩ x

    right : Val (pooled x) Tx
    right = val-sum {𝒳} (λ k → tv (sets x k)) (λ i → _∘H_ S PE.clampH (projQ N (λ _ → WQ) i)) x
      (λ i → sym (+-identityʳ _))

    le : Tx ≤ most N
    le = sum≤ N (λ i → _∘H_ S PE.clampH (projQ N (λ _ → WQ) i)) x (λ i → mk⊑ (λ _ m → proj₂ m))

    left : Val (val zᵗ Tx) Tx
    left = trans (≤-antisym (meet≤ˡ Tx (most N)) (meet-glb (≤-reflexive ≈refl) le)) (sym (+-identityʳ Tx))

  private
    ΣS-sum : ∀ n (f : Fin n → Sg) → ΣS n f ≃ sumᶠ f
    ΣS-sum zero    f = refl-S
    ΣS-sum (suc n) f = +S-cong refl-S (ΣS-sum n (λ i → f (suc i)))

  coords : PoolCoords s fin θs α sets T P PE.t
  coords = (λ _ → zᵗ) , λ { zero x → trans-S (zᵗ-pool x) (sym-S (ΣS-sum N (λ k → tv (sets x k))))
                          ; (suc ()) x }

  mass≈1 : mass s fin θs α sets T P ≈ 1#
  mass≈1 = mass-prodⁿ N (λ _ → WQ) (λ _ → PE.ν) (λ _ → ν-mass)

  ----------------------------------------------------------------------
  -- the two heads of the pool

  total : Sg
  total = sumᶠ {N} (λ _ → a)

  bound : Sg
  bound = sumᶠ {N} (λ _ → 1S) +S total

  -- log-weights (b , z − N a)
  logs : Sg → Logs {2} 𝒵
  logs b zero    = κᵗ b
  logs b (suc _) = zᵗ ⊕ᵗ κᵗ (-S total)

  private
    top : Fin 2 → Sg
    top zero    = 0S
    top (suc _) = bound

  abstract
    w : Σ[ u ∈ Sg ] Normalises top u
    w = normaliser top

  private

    normalised : ∀ b → Σ[ r ∈ Logs {2} 𝒵 ] (Density {2} {𝒵} r × Normal {2} {𝒵} (logs b) r)
    normalised b = normal-exists {2} 𝒵 zero (logs b)

  r q : Logs {2} 𝒵
  r = proj₁ (normalised 0S)
  q = proj₁ (normalised d)

  Dr : Density {2} {𝒵} r
  Dr = proj₁ (proj₂ (normalised 0S))

  Dq : Density {2} {𝒵} q
  Dq = proj₁ (proj₂ (normalised d))

  p : Logs {2} 𝒳
  p = pull {2} T r

  private
    value : ∀ b x → val (logs b (suc zero)) (map T ⟨$⟩ x) ≃ (pooled x - total)
    value b x = trans-S (val-+ zᵗ (κᵗ (-S total)) (map T ⟨$⟩ x))
      (+S-cong (zᵗ-pool x) (val-κ (-S total) (map T ⟨$⟩ x)))

  posteriors : Posteriorsᴺ s fin θs α sets T P p r
  posteriors = (λ x → Dr (map T ⟨$⟩ x)) , Dr , proj₁ (nothing-lost {2} T P p r (λ _ _ → refl-S)) ,
    J , joint , (u ∘ᵗ T , λ i x → proj₂ (proj₂ (proj₂ (normalised 0S))) i (map T ⟨$⟩ x))
    where
    u : FT 𝒵
    u = proj₁ (proj₂ (proj₂ (normalised 0S)))

    J : Logs {2} 𝒳
    J = pull {2} T (logs 0S)

    ΣS-0S : ∀ n (f : Fin n → Sg) → (∀ i → f i ≃ 0S) → ΣS n f ≃ 0S
    ΣS-0S zero    f h = refl-S
    ΣS-0S (suc n) f h = trans-S (+S-cong (h zero) (ΣS-0S n (λ i → f (suc i)) (λ i → h (suc i)))) (+S-identityˡ 0S)

    joint : LogJoint s fin θs α sets T P J
    joint zero x = trans-S (val-κ {𝒵} 0S (map T ⟨$⟩ x)) (sym-S (trans-S (+S-identityˡ _)
      (ΣS-0S N (λ k → at s fin (sets x k) (θs zero)) (λ k → sv-true (sets x k)))))
    joint (suc zero) x = trans-S (value 0S x) (sym-S (trans-S (+S-identityˡ _)
      (trans-S (ΣS-sum N (λ k → at s fin (sets x k) (θs (suc zero))))
        (trans-S (sum-cong (λ k → sv-false (sets x k))) (sum-shift (λ k → tv (sets x k)) a)))))

  lossless : ∀ kpr → KLIs {2} {𝒳} p (pull {2} T r) kpr → ∫ᴹ {𝒳} P kpr ≈ 0#
  lossless = proj₂ (nothing-lost {2} T P p r (λ _ _ → refl-S))

  private
    exists : Σ[ k ∈ Hom S 𝒳 WQ ] KLIs {2} {𝒳} p (pull {2} T q) k
    exists = kl-exists {2} 𝒳 p (pull {2} T q) (λ x → Dr (map T ⟨$⟩ x)) (λ x → Dq (map T ⟨$⟩ x))

  k : Hom S 𝒳 WQ
  k = proj₁ exists

  k-is : KLIs {2} {𝒳} p (pull {2} T q) k
  k-is = proj₂ exists

  -- c of two-point: a lower bound for both posterior masses
  floor : Sg
  floor = expS ((-S bound) +S (-S (proj₁ w)))

  KLof : Pt 𝒳 → Sg
  KLof x = Alg.kl (λ i → val (r i) (map T ⟨$⟩ x)) (λ i → val (q i) (map T ⟨$⟩ x))

  -- c e² / 16 ≤ KL(r ‖ q) ≤ e²
  kl-bounds : ∀ x → (KLof x ≤F (d *S d)) × ((floor *S (d *S d)) ≤F (sixteen *S KLof x))
  kl-bounds x = two-heads y r q (logs 0S) (logs d) (u 0S) (u d) (proj₁ w) t bound d Dr Dq
      (is 0S) (is d) (val-κ {𝒵} 0S y) (value 0S x) (val-κ {𝒵} d y) (value d x)
      (<⇒≤ 0<d) d≤1 (proj₁ range) (proj₁ (proj₂ range)) (proj₂ (proj₂ range)) (proj₂ w)
    where
    y = map T ⟨$⟩ x

    t : Sg
    t = pooled x - total

    range = sum-range (λ k → tv (sets x k)) a (λ k → tv≥0 (sets x k)) (λ k → tv≤1 (sets x k)) 0≤a

    u : Sg → FT 𝒵
    u b = proj₁ (proj₂ (proj₂ (normalised b)))

    is : ∀ b i → val (proj₁ (normalised b) i) y ≃ (val (logs b i) y - val (u b) y)
    is b i = proj₂ (proj₂ (proj₂ (normalised b))) i y

  abstract
    k-upper : ∫ᴹ {𝒳} P k ≤ nn (d *S d)
    k-upper = ≤-trans (∫ᴹ-monoX P {k} {constW {𝒳} (nn (d *S d))} (λ x →
        val-le {KLof x} {d *S d} (k-is x) (nn-val (d *S d) (≤S-stable 0≤square)) (≤S-stable (proj₁ (kl-bounds x)))))
      (≤-reflexive (∫const (nn (d *S d))))
      where
      ∫const : ∀ c → ∫ᴹ {𝒳} P (constW {𝒳} c) ≈ c
      ∫const c = trans (∫ᴹ-cong {𝒳} P {constW {𝒳} c} {mulH {𝒳} (constW {𝒳} c) (constW {𝒳} 1#)}
                          (λ _ → sym (*-identityʳ c)))
                   (trans (cmul P c (constW {𝒳} 1#)) (trans (*-cong ≈refl mass≈1) (*-identityʳ c)))

    k-positive : ∫ᴹ {𝒳} P k ≤ 0# → ⊥
    k-positive none = ≤S⇒≯S (val-reflect {gap} {0S} (nn-val gap (≤S-stable (<⇒≤ 0<gap)))
        (sym (+-identityʳ 0#)) below) 0<gap
      where
      gap : Sg
      gap = floor *S (d *S d)

      0<gap : 0S <S gap
      0<gap = *-pos (exp-pos _) (*-pos 0<d 0<d)

      g : Cut
      g = nn gap

      pointwise : ∀ x → g ≤ (nn sixteen · (map k ⟨$⟩ x))
      pointwise x = val-le {gap} {sixteen *S KLof x} (nn-val gap (≤S-stable (<⇒≤ 0<gap)))
        (val-* {sixteen} {KLof x} (nn-val sixteen (≤S-stable 0≤sixteen)) (k-is x)) (≤S-stable (proj₂ (kl-bounds x)))

      below : g ≤ 0#
      below = ≤-trans (≤-reflexive (sym (trans (*-cong ≈refl mass≈1) (*-identityʳ g))))
        (≤-trans (≤-reflexive (sym (cmul P g (constW {𝒳} 1#))))
          (≤-trans (∫ᴹ-monoX P {mulH {𝒳} (constW {𝒳} g) (constW {𝒳} 1#)} {mulH {𝒳} (constW {𝒳} (nn sixteen)) k}
                      (λ x → ≤-trans (≤-reflexive (*-identityʳ g)) (pointwise x)))
            (≤-trans (≤-reflexive (cmul P (nn sixteen) k))
              (≤-trans (*-mono (nn sixteen) none) (≤-reflexive (OmegaSemiring.zeroʳ A _))))))
