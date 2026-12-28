{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- The arithmetic of the example of the bound at size N
-- (Stats.Pairs.FinalExample), kept here over abstract scalars so that no
-- step of it is done at the signed values of qbs.
--
--   mesh-bounds     (1 + m) h = 1 gives 0 ≤ h ≤ 1
--   fine-margin     if 64 κ < c, then 64 ((2 L h)² + κ) < c for every
--                   h ∈ [0 , 1] with (1 + 256 L²) h small enough
--   lipschitz-two   two parameters at distance ≥ 1 with log-likelihoods
--                   0 and t − a, t ∈ [0 , 1], are (1 + a)-Lipschitz
--   sum-shift, sum-range   the log-likelihood of N such data and its range
--   two-point       the KL divergence of the posteriors of (0 , t) and
--                   (e , t): at most e², and at least c e² / 16 for a c
--                   that depends only on a bound on ∣t∣
------------------------------------------------------------------------

open import Algebra.Core using (Op₁; Op₂)
open import Relation.Binary.Core using (Rel)
open import Data.Real.Abstract.Field.Structures using (IsOrderedHeytingField)
open import Data.Real.Abstract.Lattice.Structures using (IsPseudoOrderedLattice)
open import Data.Real.Abstract.Exp.Natural using (IsNaturalExp; module IsNaturalExp)

module UAT.Pairs.FinalArithmetic
  {a ℓ ℓ₂ ℓ₃} {A : Set a} {_≈_ : Rel A ℓ} {_#_ : Rel A ℓ₂} {_<_ : Rel A ℓ₃}
  {_+_ _*_ : Op₂ A} { -_ : Op₁ A} {0# 1# : A} {_⊔_ _⊓_ : Op₂ A}
  (F : IsOrderedHeytingField _≈_ _#_ _+_ _*_ -_ 0# 1# _<_)
  (L : IsPseudoOrderedLattice _≈_ _<_ _⊔_ _⊓_)
  {exp : Op₁ A} (E : IsNaturalExp F exp) where

open import Algebra.Bundles using (CommutativeRing)
open import Data.Fin.Base using (Fin; zero; suc)
open import Data.Integer.Base using (+_)
open import Data.Nat.Base using (ℕ; zero; suc)
open import Data.Product.Base using (Σ-syntax; _×_; _,_; proj₁; proj₂)

open IsOrderedHeytingField F hiding (zero)
open IsNaturalExp E using (exp-cong; exp-+; isExp; exp-0; exp-mono-<)
open import Data.Real.Abstract.Field.Abs F L using (∣_∣; ∣∣≤-intro; 0≤*0≤; *-mono-≤ˡ; ≤⇒0≤-; -0≈0)
open import Data.Real.Abstract.Field.Properties F using (+-mono-≤; +-mono-≤ˡ; +-mono-≤-≤; +-mono-<-≤;
  *-mono-<-pos; 0<+0<; 0≤+0≤; -‿anti-≤; x<y⇔0<y-x; square-nonneg; 0<⇒-<0)
open import Data.Real.Abstract.Exp.Properties isExp using (exp-mono-≤; exp-reflects-≤; exp-pos)
open import Data.Real.Abstract.Archimedean F using (fromℕ)
open import Function.Bundles using (module Equivalence)

open import UAT.Pairs.SmallStatements F L E using (sumᶠ; four; sixteen; sixtyfour; mean; Normalises; posterior;
  logodds; ExpSquare)
open import UAT.Pairs.SmallSquare F L E using (sum-cong; sum-mono; sum-+; sum-nonneg; posteriors; ratio-square;
  normalises-exp)
open import UAT.Pairs.FinalStatements F L E using (CoshSquare)
open import UAT.Pairs.FinalAlgebra F L E using (kl-square)
import UAT.Pairs.SplitStatements F L E as Split

private
  CR : CommutativeRing a ℓ
  CR = record { isCommutativeRing = isCommutativeRing }

open import Data.Real.Abstract.Solver.Ring CR using (solve; _:+_; _:*_; :-_; _:=_; con)

private
  0≤1 : 0# ≤ 1#
  0≤1 = <⇒≤ 0<1

  0≤two : 0# ≤ (1# + 1#)
  0≤two = 0≤+0≤ 0≤1 0≤1

  0≤four : 0# ≤ four
  0≤four = 0≤+0≤ 0≤two 0≤two

  0≤sixtyfour : 0# ≤ sixtyfour
  0≤sixtyfour = 0≤*0≤ 0≤four (0≤*0≤ 0≤four 0≤four)

  0≤fromℕ : ∀ n → 0# ≤ fromℕ n
  0≤fromℕ zero    = ≤-refl
  0≤fromℕ (suc n) = 0≤+0≤ 0≤1 (0≤fromℕ n)

  -- x ≤ x + y for y ≥ 0
  ≤-add : ∀ {x y} → 0# ≤ y → x ≤ (x + y)
  ≤-add {x} 0≤y = ≤-respˡ-≈ (+-identityʳ x) (+-mono-≤ˡ x 0≤y)

  neg≤0 : ∀ {x} → 0# ≤ x → (- x) ≤ 0#
  neg≤0 0≤x = ≤-respʳ-≈ -0≈0 (-‿anti-≤ 0≤x)

mesh-bounds : ∀ m h → (fromℕ (suc m) * h) ≈ 1# → (0# ≤ h) × (h ≤ 1#)
mesh-bounds m h one = low , high
  where
  low : 0# ≤ h
  low neg = irrefl refl (<-≤-trans 0<1
    (≤-respˡ-≈ one (≤-respʳ-≈ (zeroʳ (fromℕ (suc m))) (*-mono-≤ˡ (0≤fromℕ (suc m)) (<⇒≤ neg)))))

  high : h ≤ 1#
  high = ≤-respʳ-≈ (trans (solve 2 (λ h k → h :+ (k :* h) := (con (+ 1) :+ k) :* h) refl h (fromℕ m)) one)
    (≤-add (0≤*0≤ (0≤fromℕ m) low))

fine-margin : ∀ (Lip κ c : A) → (sixtyfour * κ) < c →
  Σ[ M ∈ A ] Σ[ ε ∈ A ] ((0# ≤ M) × (0# < ε) × (∀ h → 0# ≤ h → h ≤ 1# → (M * h) ≤ ε →
    (sixtyfour * ((((Lip * h) + (Lip * h)) * ((Lip * h) + (Lip * h))) + κ)) < c))
fine-margin Lip κ c margin = 1# + K , δ * s , 0≤+0≤ 0≤1 0≤K , *-pos 0<δ (exp-pos (- 1#)) , bound
  where
  K δ s : A
  K = sixtyfour * (four * (Lip * Lip))
  δ = c - (sixtyfour * κ)
  s = exp (- 1#)

  0≤square : 0# ≤ (Lip * Lip)
  0≤square = square-nonneg Lip

  0≤K : 0# ≤ K
  0≤K = 0≤*0≤ 0≤sixtyfour (0≤*0≤ 0≤four 0≤square)

  0<δ : 0# < δ
  0<δ = Equivalence.to x<y⇔0<y-x margin

  s<1 : s < 1#
  s<1 = <-respʳ-≈ exp-0 (exp-mono-< -1<0)
    where
    -1<0 : (- 1#) < 0#
    -1<0 = 0<⇒-<0 0<1

  small : (δ * s) < δ
  small = <-respˡ-≈ (*-comm s δ) (<-respʳ-≈ (*-identityˡ δ) (*-mono-<-pos 0<δ s<1))

  bound : ∀ h → 0# ≤ h → h ≤ 1# → ((1# + K) * h) ≤ (δ * s) →
    (sixtyfour * ((((Lip * h) + (Lip * h)) * ((Lip * h) + (Lip * h))) + κ)) < c
  bound h 0≤h h≤1 fine = <-respˡ-≈ (sym split) (<-respʳ-≈ back (+-mono-<-≤ (≤-<-trans Khh≤ small) ≤-refl))
    where
    split : (sixtyfour * ((((Lip * h) + (Lip * h)) * ((Lip * h) + (Lip * h))) + κ)) ≈ ((K * (h * h)) + (sixtyfour * κ))
    split = solve 4 (λ s l h k →
        s :* (((l :* h) :+ (l :* h)) :* ((l :* h) :+ (l :* h)) :+ k)
        := (s :* (((con (+ 1) :+ con (+ 1)) :+ (con (+ 1) :+ con (+ 1))) :* (l :* l))) :* (h :* h) :+ s :* k)
      refl sixtyfour Lip h κ

    back : (δ + (sixtyfour * κ)) ≈ c
    back = solve 2 (λ c k → (c :+ (:- k)) :+ k := c) refl c (sixtyfour * κ)

    Khh≤ : (K * (h * h)) ≤ (δ * s)
    Khh≤ = ≤-trans (*-mono-≤ˡ 0≤K (≤-respʳ-≈ (*-identityʳ h) (*-mono-≤ˡ 0≤h h≤1)))
      (≤-trans (≤-respʳ-≈ (solve 2 (λ k h → k :* h :+ h := (con (+ 1) :+ k) :* h) refl K h) (≤-add 0≤h)) fine)

lipschitz-two : ∀ (t a e : A) → 0# ≤ t → t ≤ 1# → 0# ≤ a → 1# ≤ e →
  (0# ≤ ((t - a) + ((1# + a) * e))) × ((t - a) ≤ (0# + ((1# + a) * e)))
lipschitz-two t a e 0≤t t≤1 0≤a 1≤e =
  ≤-trans 0≤t (≤-respʳ-≈ (solve 3 (λ t a x → t :+ ((:- a) :+ x) := (t :+ (:- a)) :+ x) refl t a ((1# + a) * e))
    (≤-add 0≤rest)) ,
  ≤-respʳ-≈ (sym (+-identityˡ _)) (≤-trans (≤-trans (≤-respʳ-≈ (+-identityʳ t) (+-mono-≤ˡ t (neg≤0 0≤a)))
    (≤-trans t≤1 (≤-add 0≤a))) big)
  where
  0≤1+a : 0# ≤ (1# + a)
  0≤1+a = 0≤+0≤ 0≤1 0≤a

  big : (1# + a) ≤ ((1# + a) * e)
  big = ≤-respˡ-≈ (*-identityʳ (1# + a)) (*-mono-≤ˡ 0≤1+a 1≤e)

  0≤rest : 0# ≤ ((- a) + ((1# + a) * e))
  0≤rest = ≤-respʳ-≈ (+-comm _ _) (≤⇒0≤- (≤-trans (≤-respˡ-≈ (+-identityˡ a) (+-mono-≤ a 0≤1)) big))

sum-shift : ∀ {n} (f : Fin n → A) a → sumᶠ (λ i → f i - a) ≈ (sumᶠ f - sumᶠ {n = n} (λ _ → a))
sum-shift {zero}  f a = sym (-‿inverseʳ 0#)
sum-shift {suc n} f a = trans (+-cong refl (sum-shift (λ i → f (suc i)) a))
  (solve 4 (λ x a y b → (x :+ (:- a)) :+ (y :+ (:- b)) := (x :+ y) :+ (:- (a :+ b))) refl _ _ _ _)

sum-range : ∀ {n} (f : Fin n → A) a → (∀ i → 0# ≤ f i) → (∀ i → f i ≤ 1#) → 0# ≤ a →
  let M = sumᶠ {n = n} (λ _ → 1#) + sumᶠ {n = n} (λ _ → a) ; t = sumᶠ f - sumᶠ {n = n} (λ _ → a)
  in (0# ≤ M) × (t ≤ M) × ((- t) ≤ M)
sum-range {n} f a low high 0≤a = 0≤+0≤ 0≤one 0≤A ,
  ≤-trans (≤-respʳ-≈ (+-identityʳ _) (+-mono-≤ˡ (sumᶠ f) (neg≤0 0≤A)))
    (≤-trans (sum-mono high) (≤-add 0≤A)) ,
  ≤-respˡ-≈ (solve 2 (λ z A → A :+ (:- z) := :- (z :+ (:- A))) refl (sumᶠ f) (sumᶠ {n = n} (λ _ → a)))
    (≤-trans (≤-respʳ-≈ (+-identityʳ _) (+-mono-≤ˡ (sumᶠ {n = n} (λ _ → a)) (neg≤0 (sum-nonneg low))))
      (≤-respʳ-≈ (+-comm _ _) (≤-add 0≤one)))
  where
  0≤one : 0# ≤ sumᶠ {n = n} (λ _ → 1#)
  0≤one = sum-nonneg {n} {λ _ → 1#} (λ _ → 0≤1)
  0≤A : 0# ≤ sumᶠ {n = n} (λ _ → a)
  0≤A = sum-nonneg {n} {λ _ → a} (λ _ → 0≤a)

-- P and Q are the normalised log-weights of J = (0 , t) and B = (e , t),
-- and w the log-evidence of (0 , M)
two-point : ExpSquare → CoshSquare → ∀ (P Q J B : Fin 2 → A) (u v w t M e : A) →
  Split.Density P → Split.Density Q → (∀ i → P i ≈ (J i - u)) → (∀ i → Q i ≈ (B i - v)) →
  J zero ≈ 0# → J (suc zero) ≈ t → B zero ≈ e → B (suc zero) ≈ t →
  0# ≤ e → e ≤ 1# → 0# ≤ M → t ≤ M → (- t) ≤ M → ((exp (0# - w) + (exp (M - w) + 0#)) ≈ 1#) →
  (Split.kl P Q ≤ (e * e)) × ((exp ((- M) - w) * (e * e)) ≤ (sixteen * Split.kl P Q))
two-point expsq cosh P Q J B u v w t M e dP dQ p≈ q≈ J0 J1 B0 B1 0≤e e≤1 0≤M t≤M -t≤M nw =
  ≤-respˡ-≈ kl≈ (kl-square cosh J B u v 0# e nu nv close) ,
  ≤-respˡ-≈ (*-cong refl gap) (≤-respʳ-≈ (*-cong refl kl≈)
    (ratio-square expsq (posterior J u) (logodds J u B v) (posteriors J B u v nu nv) l≤1
       (exp ((- M) - w)) (<⇒≤ (exp-pos _)) mass (suc zero) zero))
  where
  nu : Normalises J u
  nu = trans (sum-cong (λ i → exp-cong (sym (p≈ i)))) dP

  nv : Normalises B v
  nv = trans (sum-cong (λ i → exp-cong (sym (q≈ i)))) dQ

  kl≈ : mean (posterior J u) (logodds J u B v) ≈ Split.kl P Q
  kl≈ = sym (sum-cong (λ i → *-cong (exp-cong (p≈ i)) (+-cong (p≈ i) (-‿cong (q≈ i)))))

  close : ∀ i → ∣ J i - (B i + 0#) ∣ ≤ e
  close zero = ∣∣≤-intro (≤-respˡ-≈ (sym d0) (≤-trans (neg≤0 0≤e) 0≤e))
    (≤-respˡ-≈ (sym (trans (-‿cong d0) (solve 1 (λ e → :- (:- e) := e) refl e))) ≤-refl)
    where
    d0 : (J zero - (B zero + 0#)) ≈ (- e)
    d0 = trans (+-cong J0 (-‿cong (trans (+-identityʳ _) B0))) (+-identityˡ _)
  close (suc zero) = ∣∣≤-intro (≤-respˡ-≈ (sym d1) 0≤e) (≤-respˡ-≈ (sym (trans (-‿cong d1) -0≈0)) 0≤e)
    where
    d1 : (J (suc zero) - (B (suc zero) + 0#)) ≈ 0#
    d1 = trans (+-cong J1 (-‿cong (trans (+-identityʳ _) B1))) (-‿inverseʳ t)

  -- the evidences differ by at most e
  eu : exp u ≈ (exp 0# + (exp t + 0#))
  eu = trans (sym (normalises-exp J u nu)) (+-cong (exp-cong J0) (+-cong (exp-cong J1) refl))

  v≤ : v ≤ (e + u)
  v≤ = exp-reflects-≤ (≤-respˡ-≈ (normalises-exp B v nv)
    (≤-respʳ-≈ (sym (trans (exp-+ e u) (trans (*-cong refl (trans eu (+-cong refl (+-identityʳ _))))
                  (distribˡ (exp e) (exp 0#) (exp t)))))
      (+-mono-≤-≤ (≤-reflexive (trans (exp-cong (trans B0 (sym (+-identityʳ e)))) (exp-+ e 0#)))
        (≤-respˡ-≈ (sym (+-identityʳ _)) (≤-respˡ-≈ (sym (exp-cong B1))
          (≤-respˡ-≈ (*-identityˡ (exp t)) (≤-respʳ-≈ (*-comm (exp t) (exp e))
            (≤-respˡ-≈ (*-comm (exp t) 1#)
              (*-mono-≤ˡ (<⇒≤ (exp-pos t)) (≤-respˡ-≈ exp-0 (exp-mono-≤ 0≤e)))))))))))

  0≤diff : (J zero - B zero) ≤ 0#
  0≤diff = ≤-respˡ-≈ (sym (trans (+-cong J0 (-‿cong B0)) (+-identityˡ _))) (neg≤0 0≤e)

  odds : ∀ i → logodds J u B v i ≈ ((J i - B i) + (v - u))
  odds i = solve 4 (λ j u b v → (j :+ (:- u)) :+ (:- (b :+ (:- v))) := (j :+ (:- b)) :+ (v :+ (:- u)))
    refl (J i) u (B i) v

  diff≤0 : ∀ i → (J i - B i) ≤ 0#
  diff≤0 zero = 0≤diff
  diff≤0 (suc zero) = ≤-reflexive (trans (+-cong J1 (-‿cong B1)) (-‿inverseʳ t))

  l≤1 : ∀ i → logodds J u B v i ≤ 1#
  l≤1 i = ≤-respˡ-≈ (sym (odds i)) (≤-respʳ-≈ (+-identityˡ 1#) (+-mono-≤-≤ (diff≤0 i) (≤-trans v-u e≤1)))
    where
    v-u : (v - u) ≤ e
    v-u = ≤-respʳ-≈ (solve 2 (λ e u → (e :+ u) :+ (:- u) := e) refl e u) (+-mono-≤ (- u) v≤)

  -- every posterior mass is at least e^{−M − w}
  u≤w : u ≤ w
  u≤w = exp-reflects-≤ (≤-respˡ-≈ (sym eu) (≤-respʳ-≈ (normalises-exp (λ i → pick i) w nw)
    (+-mono-≤-≤ ≤-refl (+-mono-≤-≤ (exp-mono-≤ t≤M) ≤-refl))))
    where
    pick : Fin 2 → A
    pick zero = 0#
    pick (suc _) = M

  mass : ∀ i → exp ((- M) - w) ≤ posterior J u i
  mass i = exp-mono-≤ (+-mono-≤-≤ (low i) (-‿anti-≤ u≤w))
    where
    low : ∀ i → (- M) ≤ J i
    low zero = ≤-respʳ-≈ (sym J0) (neg≤0 0≤M)
    low (suc zero) = ≤-respʳ-≈ (sym J1)
      (≤-respʳ-≈ (solve 1 (λ t → :- (:- t) := t) refl t) (-‿anti-≤ -t≤M))

  gap : ((logodds J u B v (suc zero) - logodds J u B v zero) * (logodds J u B v (suc zero) - logodds J u B v zero))
        ≈ (e * e)
  gap = *-cong value value
    where
    value : (logodds J u B v (suc zero) - logodds J u B v zero) ≈ e
    value = trans (+-cong (odds (suc zero)) (-‿cong (odds zero)))
      (trans (+-cong (+-cong (trans (+-cong J1 (-‿cong B1)) (-‿inverseʳ t)) refl)
                     (-‿cong (+-cong (trans (+-cong J0 (-‿cong B0)) (+-identityˡ _)) refl)))
        (solve 2 (λ d e → (con (+ 0) :+ d) :+ (:- ((:- e) :+ d)) := e) refl (v - u) e))
