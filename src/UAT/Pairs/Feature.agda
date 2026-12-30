{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- The quality of PAIRS for any head and θ in any space: the proofs of
-- the parts in UAT.Pairs.FeatureStatements, and Quality from them.
--
--   loosen         exp is monotone
--   transport      test with d = (c − est) / λ: the mean of the probe is
--                  dist² / 2λ (orthogonal), and Within with light gives
--                  mean ≤ k
--   triangle       for two terms, young with weights q′/p′ and p′/q′,
--                  p′ = p + δ, then δ → 0; twice
--   regret-normal  test R₀ with f + tilt; the mean of the tilt is −½ dist²
--   average-square each block is Square by Copies, then a finite sum
--   averages       t Σ (h − m)² ≥ 0 with m = t Σ h, then each block has
--                  the law of size M
--   quality        trained at M and transport bound the error of the
--                  features; averages and triangle carry it to N
------------------------------------------------------------------------

open import Algebra.Core using (Op₁; Op₂)
open import Relation.Binary.Core using (Rel)
open import Data.Real.Abstract.Field.Structures using (IsOrderedHeytingField)
open import Data.Real.Abstract.Lattice.Structures using (IsPseudoOrderedLattice)
module UAT.Pairs.Feature
  {a ℓ ℓ₂ ℓ₃} {A : Set a} {_≈_ : Rel A ℓ} {_#_ : Rel A ℓ₂} {_<_ : Rel A ℓ₃}
  {_+_ _*_ : Op₂ A} { -_ : Op₁ A} {0# 1# : A} {_⊔_ _⊓_ : Op₂ A}
  (F : IsOrderedHeytingField _≈_ _#_ _+_ _*_ -_ 0# 1# _<_)
  (L : IsPseudoOrderedLattice _≈_ _<_ _⊔_ _⊓_) where

open import Algebra.Bundles using (CommutativeRing)
open import Data.Fin.Base using (Fin; zero; suc)
open import Data.Nat.Base using (ℕ; zero; suc)
open import Data.Product.Base using (_×_; _,_; proj₁; proj₂)
open import Function.Base using (_∘_)
open import Level using (Level)

open IsOrderedHeytingField F hiding (zero)
open import Data.Real.Abstract.Archimedean F using (fromℕ; 0≤fromℕ)
open import Data.Real.Abstract.Complete F using (0<1/[1+]; 1/[1+]-inverse)
open import Data.Real.Abstract.Field.Properties F using (+-mono-≤; +-mono-≤ˡ; +-mono-≤-≤; +-mono-<-≤;
  *-mono-≤-nonneg; square-nonneg; 0<⇒#0; 0<⇒0<⁻¹; 0<+0≤; 0<*0<; _⁻¹[_]; ⁻¹-inverse)
import Data.Real.Abstract.Solver.Ring

open import UAT.Pairs.MetricStatements F L using (total)
open import UAT.Pairs.Floor F L using (0≤+; 0≤*; total-cong; total-+)
open import UAT.Pairs.ScalingSizes F L using (*-monoˡ; ≤-addʳ; total-mono)
open import UAT.Pairs.ScalingStatements F L using (Expectation)
open import UAT.Pairs.ScalingMeans F L using (module Means)
open import UAT.Pairs.SmoothStatements F L using (Exp)
open import UAT.Pairs.LinearHead F L using (young)
open import UAT.Pairs.Quality F L using (exp-mono)
open import UAT.Pairs.FeatureStatements F L

private
  CR : CommutativeRing a ℓ
  CR = record { isCommutativeRing = isCommutativeRing }

  variable
    w : Level

open Data.Real.Abstract.Solver.Ring CR using (solve; _:+_; _:*_; :-_; _:=_)

------------------------------------------------------------------------
-- Scalars and finite sums

private
  total-* : ∀ n c (f : Fin n → A) → total n (λ i → c * f i) ≈ (c * total n f)
  total-* zero    c f = sym (trans (*-comm c 0#) (zeroˡ c))
  total-* (suc n) c f = trans (+-cong refl (total-* n c (f ∘ suc))) (sym (distribˡ c _ _))

  total-const : ∀ n c → total n (λ _ → c) ≈ (fromℕ n * c)
  total-const zero    c = sym (zeroˡ c)
  total-const (suc n) c = trans (+-cong (sym (*-identityˡ c)) (total-const n c)) (sym (distribʳ c 1# (fromℕ n)))

  two-halves : (½ + ½) ≈ 1#
  two-halves = trans (+-cong (sym (*-identityˡ ½)) (sym (*-identityˡ ½))) (trans (sym (distribʳ ½ 1# 1#))
    (trans (*-cong (+-cong refl (sym (+-identityʳ 1#))) refl) (1/[1+]-inverse 1)))

  halves : ∀ x → ((½ * x) + (½ * x)) ≈ x
  halves x = trans (sym (distribʳ x ½ ½)) (trans (*-cong two-halves refl) (*-identityˡ x))

  cancel : ∀ x y → ((x + y) + (- y)) ≈ x
  cancel = solve 2 (λ x y → (x :+ y) :+ (:- y) := x) refl

  neg-anti : ∀ {x y} → x ≤ y → (- y) ≤ (- x)
  neg-anti {x} {y} le = ≤-respˡ-≈ (solve 2 (λ x y → x :+ ((:- x) :+ (:- y)) := :- y) refl x y)
    (≤-respʳ-≈ (solve 2 (λ x y → y :+ ((:- x) :+ (:- y)) := :- x) refl x y)
      (+-mono-≤ ((- x) + (- y)) le))

  sq-mono : ∀ {x y} → 0# ≤ x → x ≤ y → sq x ≤ sq y
  sq-mono 0≤x le = ≤-trans (*-monoˡ 0≤x le) (*-mono-≤-nonneg (≤-trans 0≤x le) le)

------------------------------------------------------------------------
-- Square functions are closed under sums, multiples and finite sums

module _ {Ω : Set w} (P : Expectation Ω) (prod : Products P) where

  open Expectation P
  open Means P

  private
    sq-ok : ∀ {f} → Square P f → Ok (λ r → sq (f r))
    sq-ok = proj₂

  square-+ : ∀ {f g} → Square P f → Square P g → Square P (λ r → f r + g r)
  square-+ {f} {g} sf sg = ok-+ (proj₁ sf) (proj₁ sg) ,
    ok-cong (λ r → solve 2 (λ x y → (x :* x :+ x :* y) :+ (x :* y :+ y :* y) := (x :+ y) :* (x :+ y)) refl (f r) (g r))
      (ok-+ (ok-+ (sq-ok sf) (prod f g sf sg)) (ok-+ (prod f g sf sg) (sq-ok sg)))

  square-* : ∀ c {f} → Square P f → Square P (λ r → c * f r)
  square-* c {f} sf = ok-* c (proj₁ sf) ,
    ok-cong (λ r → solve 2 (λ c x → (c :* c) :* (x :* x) := (c :* x) :* (c :* x)) refl c (f r)) (ok-* (c * c) (sq-ok sf))

  square-neg : ∀ {f} → Square P f → Square P (λ r → - f r)
  square-neg {f} sf = ok-neg (proj₁ sf) ,
    ok-cong (λ r → solve 1 (λ x → x :* x := (:- x) :* (:- x)) refl (f r)) (sq-ok sf)

  square-− : ∀ {f g} → Square P f → Square P g → Square P (λ r → f r - g r)
  square-− sf sg = square-+ sf (square-neg sg)

  square-total : ∀ n {f : Fin n → Ω → A} → (∀ i → Square P (f i)) → Square P (λ r → total n (λ i → f i r))
  square-total zero    h = ok-const 0# , ok-const (0# * 0#)
  square-total (suc n) h = square-+ (h zero) (square-total n (h ∘ suc))

------------------------------------------------------------------------
-- Loosen

loosen : ∀ {w} (exp : Op₁ A) {Ω : Set w} → Loosen exp {Ω}
loosen exp ex P Q k k′ le within f okf okq =
  ≤-trans (exp-mono ex (+-mono-≤ˡ (Expectation.mean P f) (neg-anti le))) (within f okf okq)

------------------------------------------------------------------------
-- Transport

transport : ∀ {w} {Θ X : Set w} P {m} (exp : Op₁ A) → Transport {Θ = Θ} {X} P {m} exp
transport {Θ = Θ} {X} P {m} exp ex prod Q U c est λ′ 0<λ centre sq-est tails k within = bound
  where
  open Exp ex
  open Expectation P
  open Means P
  open Centre centre

  λ#0 : λ′ # 0#
  λ#0 = 0<⇒#0 0<λ
  ι : A
  ι = λ′ ⁻¹[ λ#0 ]
  λι : (λ′ * ι) ≈ 1#
  λι = ⁻¹-inverse λ#0

  d : Estimate P
  d i x = ι * (c i x - est i x)

  sq-diff : SquareE P (λ i x → c i x - est i x)
  sq-diff i = square-− P prod (square-c i) (sq-est i)

  sq-d : SquareE P d
  sq-d i = square-* P prod ι (sq-diff i)

  dev : Fin m → Θ × X → A
  dev i (θ , x) = U i θ - est i x
  sq-dev : ∀ i → Square P (dev i)
  sq-dev i = square-− P prod (square-T i) (sq-est i)

  term size : Fin m → Θ × X → A
  term i (θ , x) = d i x * dev i (θ , x)
  size i (θ , x) = sq (d i x)

  ok-term : ∀ i → Ok (term i)
  ok-term i = prod _ _ (sq-d i) (sq-dev i)
  ok-size : ∀ i → Ok (size i)
  ok-size i = proj₂ (sq-d i)

  f : Θ × X → A
  f = probe P exp U est λ′ d

  ok-first : Ok (λ z → total m (λ i → term i z))
  ok-first = ok-total m ok-term
  ok-sizes : Ok (λ z → total m (λ i → size i z))
  ok-sizes = ok-total m ok-size
  ok-second : Ok (λ z → - ((½ * λ′) * total m (λ i → size i z)))
  ok-second = ok-neg (ok-* (½ * λ′) ok-sizes)

  δ : Fin m → A
  δ i = mean (λ (θ , x) → sq (est i x - c i x))
  ok-δ : ∀ i → Ok (λ (θ , x) → sq (est i x - c i x))
  ok-δ i = proj₂ (square-− P prod (sq-est i) (square-c i))

  D : A
  D = dist² P c est

  D≈ : D ≈ total m δ
  D≈ = mean-total m ok-δ

  mean-term : ∀ i → mean (term i) ≈ (ι * δ i)
  mean-term i = trans (mean-cong (ok-term i) split)
    (trans (mean-+ ok-o ok-r) (trans (+-cong (orthogonal i (d i) (sq-d i)) (mean-* ι (ok-δ i))) (+-identityˡ _)))
    where
    orth : Θ × X → A
    orth (θ , x) = d i x * (U i θ - c i x)
    ok-o : Ok orth
    ok-o = prod _ _ (sq-d i) (square-− P prod (square-T i) (square-c i))
    ok-r : Ok (λ (θ , x) → ι * sq (est i x - c i x))
    ok-r = ok-* ι (ok-δ i)
    split : ∀ z → term i z ≈ (orth z + (ι * sq (est i (proj₂ z) - c i (proj₂ z))))
    split (θ , x) = solve 4 (λ i c e u → (i :* (c :+ (:- e))) :* (u :+ (:- e)) :=
      (i :* (c :+ (:- e))) :* (u :+ (:- c)) :+ i :* ((e :+ (:- c)) :* (e :+ (:- c)))) refl ι (c i x) (est i x) (U i θ)

  mean-size : ∀ i → mean (size i) ≈ ((ι * ι) * δ i)
  mean-size i = trans (mean-cong (ok-size i) (λ (θ , x) → solve 3 (λ i c e →
      (i :* (c :+ (:- e))) :* (i :* (c :+ (:- e))) := (i :* i) :* ((e :+ (:- c)) :* (e :+ (:- c)))) refl ι (c i x) (est i x)))
    (mean-* (ι * ι) (ok-δ i))

  firsts : mean (λ z → total m (λ i → term i z)) ≈ (ι * D)
  firsts = trans (mean-total m ok-term) (trans (total-cong m mean-term)
    (trans (total-* m ι δ) (*-cong refl (sym D≈))))

  sizes : mean (λ z → total m (λ i → size i z)) ≈ ((ι * ι) * D)
  sizes = trans (mean-total m ok-size) (trans (total-cong m mean-size)
    (trans (total-* m (ι * ι) δ) (*-cong refl (sym D≈))))

  y : A
  y = ½ * (ι * D)

  mean-f : mean f ≈ y
  mean-f = trans (mean-+ ok-first ok-second)
    (trans (+-cong firsts (trans (mean-neg (ok-* (½ * λ′) ok-sizes))
      (-‿cong (trans (mean-* (½ * λ′) ok-sizes) (trans (*-cong refl sizes) collapse)))))
    (trans (+-cong (sym (halves (ι * D))) refl) (cancel y y)))
    where
    collapse : ((½ * λ′) * ((ι * ι) * D)) ≈ y
    collapse = trans (solve 4 (λ h l i D → (h :* l) :* ((i :* i) :* D) := (l :* i) :* (h :* (i :* D))) refl ½ λ′ ι D)
      (trans (*-cong λι refl) (*-identityˡ _))

  below : exp (mean f - k) ≤ 1#
  below = ≤-trans (within f (ok-+ ok-first ok-second) (SubGauss.ok tails d sq-d)) (SubGauss.light tails d sq-d)

  mean≤k : mean f ≤ k
  mean≤k = ≤-respˡ-≈ (solve 2 (λ x k → (x :+ (:- k)) :+ k := x) refl (mean f) k)
    (≤-respʳ-≈ (+-identityˡ k) (+-mono-≤ k gap≤0))
    where
    gap≤0 : (mean f - k) ≤ 0#
    gap≤0 = ≤-respˡ-≈ (trans (+-cong (+-comm 1# _) refl) (cancel _ 1#))
      (≤-respʳ-≈ (-‿inverseʳ 1#) (+-mono-≤ (- 1#) (≤-trans (above (mean f - k)) below)))

  y≤k : y ≤ k
  y≤k = ≤-respˡ-≈ mean-f mean≤k

  bound : D ≤ (λ′ * (k + k))
  bound = ≤-respˡ-≈ undo (*-monoˡ (<⇒≤ 0<λ)
      (≤-respˡ-≈ (halves (ι * D)) (≤-trans (+-mono-≤ y y≤k) (+-mono-≤ˡ k y≤k))))
    where
    undo : (λ′ * (ι * D)) ≈ D
    undo = trans (sym (*-assoc _ _ _)) (trans (*-cong λι refl) (*-identityˡ D))

------------------------------------------------------------------------
-- Triangle

private
  -- ≤ (M + 2δ)² for every δ > 0 gives ≤ M²
  limit : ∀ {M X} → 0# ≤ M → (∀ δ → 0# < δ → X ≤ sq (M + (δ + δ))) → X ≤ sq M
  limit {M} {X} 0≤M h M²<X = ≤-trans (h δ 0<δ) upper Y<X
    where
    G k K j δ : A
    G = X - sq M
    0<G : 0# < G
    0<G = <-respˡ-≈ (-‿inverseʳ (sq M)) (+-mono-< (- sq M) M²<X)
    k = (M + 1#) + G
    0<M1 : 0# < (M + 1#)
    0<M1 = <-respʳ-≈ (+-comm 1# M) (0<+0≤ 0<1 0≤M)
    0<k : 0# < k
    0<k = 0<+0≤ 0<M1 (<⇒≤ 0<G)
    K = (k + k) + (k + k)
    0<K : 0# < K
    0<K = 0<+0≤ (0<+0≤ 0<k (<⇒≤ 0<k)) (<⇒≤ (0<+0≤ 0<k (<⇒≤ 0<k)))
    j = K ⁻¹[ 0<⇒#0 0<K ]
    0<j : 0# < j
    0<j = 0<⇒0<⁻¹ 0<K (0<⇒#0 0<K)
    δ = j * G
    0<δ : 0# < δ
    0<δ = 0<*0< 0<j 0<G
    Kδ : (K * δ) ≈ G
    Kδ = trans (sym (*-assoc _ _ _)) (trans (*-cong (⁻¹-inverse (0<⇒#0 0<K)) refl) (*-identityˡ G))
    G≤K : G ≤ K
    G≤K = ≤-trans G≤k (≤-trans (≤-addʳ k (<⇒≤ 0<k)) (≤-addʳ (k + k) (0≤+ (<⇒≤ 0<k) (<⇒≤ 0<k))))
      where
      G≤k : G ≤ k
      G≤k = ≤-respʳ-≈ (+-comm G (M + 1#)) (≤-addʳ G (<⇒≤ 0<M1))
    δ≤1 : δ ≤ 1#
    δ≤1 = ≤-respʳ-≈ (trans (*-comm j K) (⁻¹-inverse (0<⇒#0 0<K))) (*-monoˡ (<⇒≤ 0<j) G≤K)
    four : A → A
    four z = (z + z) + (z + z)
    Z Y : A
    Z = four (δ * (M + 1#))
    Y = sq M + Z
    expand : sq (M + (δ + δ)) ≈ (sq M + four (δ * (M + δ)))
    expand = solve 2 (λ M d → (M :+ (d :+ d)) :* (M :+ (d :+ d)) :=
      M :* M :+ ((d :* (M :+ d) :+ d :* (M :+ d)) :+ (d :* (M :+ d) :+ d :* (M :+ d)))) refl M δ
    le-four : ∀ {p q} → p ≤ q → four p ≤ four q
    le-four le = +-mono-≤-≤ (+-mono-≤-≤ le le) (+-mono-≤-≤ le le)
    upper : sq (M + (δ + δ)) ≤ Y
    upper = ≤-respˡ-≈ (sym expand) (+-mono-≤ˡ _ (le-four (*-monoˡ (<⇒≤ 0<δ) (+-mono-≤ˡ M δ≤1))))
    X≈ : X ≈ (Y + four (δ * G))
    X≈ = trans (solve 2 (λ x m → x := m :+ (x :+ (:- m))) refl X (sq M))
      (trans (+-cong refl (sym Kδ)) (trans (+-cong refl (solve 4 (λ M o G d →
          (((((M :+ o) :+ G) :+ ((M :+ o) :+ G)) :+ (((M :+ o) :+ G) :+ ((M :+ o) :+ G))) :* d) :=
          (((d :* (M :+ o) :+ d :* (M :+ o)) :+ (d :* (M :+ o) :+ d :* (M :+ o))) :+
            ((d :* G :+ d :* G) :+ (d :* G :+ d :* G)))) refl M 1# G δ))
        (sym (+-assoc _ _ _))))
    0<two : ∀ {z} → 0# < z → 0# < (z + z)
    0<two p = 0<+0≤ p (<⇒≤ p)
    Y<X : Y < X
    Y<X = <-respˡ-≈ (+-identityʳ Y) (<-respʳ-≈ (sym X≈) (<-respˡ-≈ (+-comm 0# Y)
      (<-respʳ-≈ (+-comm _ Y) (+-mono-< Y (0<two (0<two (0<*0< 0<δ 0<G)))))))

module _ {Ω : Set w} (P : Expectation Ω) (prod : Products P) {m : ℕ} where

  open Expectation P
  open Means P

  private
    N : (Fin m → Ω → A) → A
    N u = mean (λ r → total m (λ i → sq (u i r)))

    ok-N : ∀ {u : Fin m → Ω → A} → (∀ i → Square P (u i)) → Ok (λ r → total m (λ i → sq (u i r)))
    ok-N su = ok-total m (λ i → proj₂ (su i))

    two-terms : ∀ u v → (∀ i → Square P (u i)) → (∀ i → Square P (v i)) → ∀ p q → 0# ≤ p → 0# ≤ q →
      N u ≤ sq p → N v ≤ sq q → N (λ i r → u i r + v i r) ≤ sq (p + q)
    two-terms u v su sv p q 0≤p 0≤q nu nv = limit (0≤+ 0≤p 0≤q) step
      where
      step : ∀ δ → 0# < δ → N (λ i r → u i r + v i r) ≤ sq ((p + q) + (δ + δ))
      step δ 0<δ = ≤-respʳ-≈ value (≤-trans split
          (+-mono-≤-≤ (*-monoˡ 0≤1r (≤-trans nu (sq-mono 0≤p (≤-addʳ p (<⇒≤ 0<δ)))))
                      (*-monoˡ 0≤1r′ (≤-trans nv (sq-mono 0≤q (≤-addʳ q (<⇒≤ 0<δ)))))))
        where
        p′ q′ : A
        p′ = p + δ
        q′ = q + δ
        pos : ∀ {x} → 0# ≤ x → 0# < (x + δ)
        pos {x} 0≤x = <-respʳ-≈ (+-comm δ x) (0<+0≤ 0<δ 0≤x)
        0<p′ = pos 0≤p
        0<q′ = pos 0≤q
        ip iq r r′ : A
        ip = p′ ⁻¹[ 0<⇒#0 0<p′ ]
        iq = q′ ⁻¹[ 0<⇒#0 0<q′ ]
        r = q′ * ip
        r′ = p′ * iq
        pip : (p′ * ip) ≈ 1#
        pip = ⁻¹-inverse (0<⇒#0 0<p′)
        qiq : (q′ * iq) ≈ 1#
        qiq = ⁻¹-inverse (0<⇒#0 0<q′)
        0≤r : 0# ≤ r
        0≤r = 0≤* (<⇒≤ 0<q′) (<⇒≤ (0<⇒0<⁻¹ 0<p′ (0<⇒#0 0<p′)))
        0≤r′ : 0# ≤ r′
        0≤r′ = 0≤* (<⇒≤ 0<p′) (<⇒≤ (0<⇒0<⁻¹ 0<q′ (0<⇒#0 0<q′)))
        rr′ : (r * r′) ≈ 1#
        rr′ = trans (solve 4 (λ q i p j → (q :* i) :* (p :* j) := (p :* i) :* (q :* j)) refl q′ ip p′ iq)
          (trans (*-cong pip qiq) (*-identityˡ 1#))
        0≤1r : 0# ≤ (1# + r)
        0≤1r = 0≤+ (<⇒≤ 0<1) 0≤r
        0≤1r′ : 0# ≤ (1# + r′)
        0≤1r′ = 0≤+ (<⇒≤ 0<1) 0≤r′

        U V : Ω → A
        U z = total m (λ i → sq (u i z))
        V z = total m (λ i → sq (v i z))
        ok-U = ok-N {u} su
        ok-V = ok-N {v} sv
        ok-rU = ok-* (1# + r) ok-U
        ok-rV = ok-* (1# + r′) ok-V

        split : N (λ i z → u i z + v i z) ≤ (((1# + r) * N u) + ((1# + r′) * N v))
        split = ≤-respʳ-≈ (trans (mean-+ ok-rU ok-rV) (+-cong (mean-* _ ok-U) (mean-* _ ok-V)))
          (mean-mono (ok-N {λ i z → u i z + v i z} (λ i → square-+ P prod {u i} {v i} (su i) (sv i))) (ok-+ ok-rU ok-rV)
            (λ z → ≤-respʳ-≈ (trans (total-+ m _ _) (+-cong (total-* m _ _) (total-* m _ _)))
              (total-mono m (λ i → young 0≤r 0≤r′ rr′ (u i z) (v i z) _ refl))))

        value : (((1# + r) * sq p′) + ((1# + r′) * sq q′)) ≈ sq ((p + q) + (δ + δ))
        value = trans (+-cong (part r p′ q′ ip pip refl) (part r′ q′ p′ iq qiq refl))
          (trans (solve 2 (λ a b → (a :* a :+ b :* a) :+ (b :* b :+ a :* b) := (a :+ b) :* (a :+ b)) refl p′ q′)
            (let e = solve 3 (λ p q d → (p :+ d) :+ (q :+ d) := (p :+ q) :+ (d :+ d)) refl p q δ in *-cong e e))
          where
          part : ∀ s a b i → (a * i) ≈ 1# → s ≈ (b * i) → ((1# + s) * sq a) ≈ (sq a + (b * a))
          part s a b i ai e = trans (distribʳ _ 1# s) (+-cong (*-identityˡ _)
            (trans (*-cong e refl) (trans (solve 3 (λ b i a → (b :* i) :* (a :* a) := (a :* i) :* (b :* a)) refl b i a)
              (trans (*-cong ai refl) (*-identityˡ _)))))

  three-terms : ∀ u v t → (∀ i → Square P (u i)) → (∀ i → Square P (v i)) → (∀ i → Square P (t i)) →
    ∀ p q r → 0# ≤ p → 0# ≤ q → 0# ≤ r → N u ≤ sq p → N v ≤ sq q → N t ≤ sq r →
    N (λ i z → (u i z + v i z) + t i z) ≤ sq ((p + q) + r)
  three-terms u v t su sv st p q r 0≤p 0≤q 0≤r nu nv nt =
    two-terms (λ i z → u i z + v i z) t (λ i → square-+ P prod {u i} {v i} (su i) (sv i)) st (p + q) r (0≤+ 0≤p 0≤q) 0≤r
      (two-terms u v su sv p q 0≤p 0≤q nu nv) nt

triangle : ∀ {w} {Θ X : Set w} P {m} → Triangle {Θ = Θ} {X} P {m}
triangle P {m} prod e f g h se sf sg sh p q r 0≤p 0≤q 0≤r ef fg gh =
  ≤-respˡ-≈ (sym (mean-cong ok-eh (λ (θ , x) → total-cong m (λ i →
      let eq = tele (e i x) (f i x) (g i x) (h i x) in *-cong eq eq))))
    (three-terms P prod _ _ _ (diff se sf) (diff sf sg) (diff sg sh) p q r 0≤p 0≤q 0≤r ef fg gh)
  where
  open Means P
  diff : ∀ {f g} → SquareE P f → SquareE P g → SquareE P (λ i x → g i x - f i x)
  diff sf sg i = square-− P prod (sg i) (sf i)
  ok-eh = ok-total m (λ i → proj₂ (diff se sh i))
  tele : ∀ e f g h → (h - e) ≈ (((f - e) + (g - f)) + (h - g))
  tele = solve 4 (λ e f g h → h :+ (:- e) := ((f :+ (:- e)) :+ (g :+ (:- f))) :+ (h :+ (:- g))) refl

------------------------------------------------------------------------
-- A head with a normal law

regret-normal : ∀ {w} {Θ X : Set w} P {m} (exp : Op₁ A) → RegretNormal {Θ = Θ} {X} P {m} exp
regret-normal {Θ = Θ} {X} P {m} exp ex prod T c s R₀ R S centre sq-s tilted within f okf okR =
  ≤-respʳ-≈ (sym (Tilted.same tilted f okR))
    (≤-respˡ-≈ (exp-cong value) (within g ok-g (Tilted.ok tilted f okR)))
  where
  open Exp ex
  open Expectation P
  open Means P
  open Centre centre

  off : SquareE P (λ i x → s i x - c i x)
  off i = square-− P prod (sq-s i) (square-c i)

  cross size : Fin m → Θ × X → A
  cross i (θ , x) = (s i x - c i x) * (T i θ - c i x)
  size i (θ , x) = sq (s i x - c i x)

  sq-res : ∀ i → Square P (λ (θ , x) → T i θ - c i x)
  sq-res i = square-− P prod (square-T i) (square-c i)

  ok-cross : ∀ i → Ok (cross i)
  ok-cross i = prod _ _ (off i) (sq-res i)
  ok-size : ∀ i → Ok (size i)
  ok-size i = proj₂ (off i)

  ok-crosses : Ok (λ z → total m (λ i → cross i z))
  ok-crosses = ok-total m ok-cross
  ok-sizes : Ok (λ z → total m (λ i → size i z))
  ok-sizes = ok-total m ok-size
  ok-half : Ok (λ z → - (½ * total m (λ i → size i z)))
  ok-half = ok-neg (ok-* ½ ok-sizes)

  t g : Θ × X → A
  t = tilt P exp T c s
  g z = f z + t z

  ok-t : Ok t
  ok-t = ok-+ ok-crosses ok-half
  ok-g : Ok g
  ok-g = ok-+ okf ok-t

  zero-total : ∀ n → total n (λ _ → 0#) ≈ 0#
  zero-total n = trans (total-const n 0#) (trans (*-comm _ _) (zeroˡ _))

  crosses : mean (λ z → total m (λ i → cross i z)) ≈ 0#
  crosses = trans (mean-total m ok-cross)
    (trans (total-cong m (λ i → orthogonal i (λ x → s i x - c i x) (off i))) (zero-total m))

  mean-t : mean t ≈ (- (½ * dist² P c s))
  mean-t = trans (mean-+ ok-crosses ok-half) (trans (+-cong crosses
      (trans (mean-neg (ok-* ½ ok-sizes)) (-‿cong (mean-* ½ ok-sizes)))) (+-identityˡ _))

  value : (mean g - S) ≈ (mean f - (S + (½ * dist² P c s)))
  value = trans (+-cong (trans (mean-+ okf ok-t) (+-cong refl mean-t)) refl)
    (solve 3 (λ f h S → (f :+ (:- h)) :+ (:- S) := f :+ (:- (S :+ h))) refl (mean f) (½ * dist² P c s) S)

------------------------------------------------------------------------
-- From M to N

average-square : ∀ {w} {Θ X Y : Set w} P₁ Pᴮ {B} block {m} t → AverageSquare {Θ = Θ} {X} {Y} P₁ Pᴮ {B} block {m} t
average-square P₁ Pᴮ {B} block t copies prod f sf i =
  square-* Pᴮ prod t (square-total Pᴮ prod B (λ b →
    proj₁ (copies b _ (proj₁ (sf i))) , proj₁ (copies b _ (proj₂ (sf i)))))

private
  -- the square of an average is at most the average of the squares
  jensen-square : ∀ B t → (t * fromℕ B) ≈ 1# → (h : Fin B → A) → sq (t * total B h) ≤ (t * total B (λ b → sq (h b)))
  jensen-square B t size h = ≤-respʳ-≈ identity (≤-addʳ (sq μ) (0≤* 0≤t 0≤spread))
    where
    0≤t : 0# ≤ t
    0≤t t<0 = ≤-respˡ-≈ (trans (*-comm _ _) size) (≤-respʳ-≈ (trans (*-comm _ _) (zeroˡ _))
      (*-monoˡ (0≤fromℕ B) (<⇒≤ t<0))) 0<1
    μ s₁ s₂ : A
    s₁ = total B h
    s₂ = total B (λ b → sq (h b))
    μ = t * s₁
    spread : A
    spread = total B (λ b → sq (h b - μ))
    0≤spread : 0# ≤ spread
    0≤spread = ≤-respˡ-≈ (trans (total-const B 0#) (trans (*-comm _ _) (zeroˡ _)))
      (total-mono B (λ b → square-nonneg (h b - μ)))
    opened : spread ≈ (s₂ + (((- (μ + μ)) * s₁) + (fromℕ B * sq μ)))
    opened = trans (total-cong B (λ b → solve 2 (λ x m → (x :+ (:- m)) :* (x :+ (:- m)) :=
        x :* x :+ ((:- (m :+ m)) :* x :+ m :* m)) refl (h b) μ))
      (trans (total-+ B _ _) (+-cong refl (trans (total-+ B _ _)
        (+-cong (total-* B _ _) (total-const B _)))))
    identity : (sq μ + (t * spread)) ≈ (t * s₂)
    identity = trans (+-cong refl (trans (*-cong refl opened)
        (trans (solve 5 (λ t s₂ s n q → t :* (s₂ :+ ((:- ((t :* s) :+ (t :* s))) :* s :+ n :* q)) :=
            t :* s₂ :+ ((:- ((t :* s) :* (t :* s) :+ (t :* s) :* (t :* s))) :+ (t :* n) :* q)) refl t s₂ s₁ (fromℕ B) (sq μ))
          (+-cong refl (+-cong refl (trans (*-cong size refl) (*-identityˡ _)))))))
      (solve 2 (λ q x → q :+ (x :+ ((:- (q :+ q)) :+ q)) := x) refl (sq μ) (t * s₂))

averages : ∀ {w} {Θ X Y : Set w} P₁ Pᴮ {B} block {m} t → Averages {Θ = Θ} {X} {Y} P₁ Pᴮ {B} block {m} t
averages {Θ = Θ} {X} {Y} P₁ Pᴮ {B} block {m} t copies prod₁ prodᴮ size f g sf sg =
  ≤-respˡ-≈ (sym (Bm.mean-total m okᴮ)) (≤-respʳ-≈ (sym (P.mean-total m ok₁)) (total-mono m each))
  where
  module E₁ = Expectation P₁
  module Eᴮ = Expectation Pᴮ
  module P = Means P₁
  module Bm = Means Pᴮ

  avg : (Fin m → X → A) → Fin m → Y → A
  avg = average P₁ Pᴮ block t

  h : Fin m → Θ × X → A
  h i (θ , x) = g i x - f i x
  H : Fin m → Θ × Y → A
  H i (θ , y) = avg g i y - avg f i y

  sqh : ∀ i → Square P₁ (h i)
  sqh i = square-− P₁ prod₁ (sg i) (sf i)
  ok₁ : ∀ i → E₁.Ok (λ z → sq (h i z))
  ok₁ i = proj₂ (sqh i)
  okᴮ : ∀ i → Eᴮ.Ok (λ z → sq (H i z))
  okᴮ i = proj₂ (square-− Pᴮ prodᴮ (average-square P₁ Pᴮ block t copies prodᴮ g sg i)
    (average-square P₁ Pᴮ block t copies prodᴮ f sf i))

  each : ∀ i → Eᴮ.mean (λ z → sq (H i z)) ≤ E₁.mean (λ z → sq (h i z))
  each i = ≤-respʳ-≈ value (Eᴮ.mean-mono (okᴮ i) ok-mix point)
    where
    one : Fin B → Θ × Y → A
    one b (θ , y) = sq (h i (θ , block b y))
    ok-one : ∀ b → Eᴮ.Ok (one b)
    ok-one b = proj₁ (copies b _ (ok₁ i))
    ok-all = Bm.ok-total B ok-one
    ok-mix = Eᴮ.ok-* t ok-all
    point : ∀ z → sq (H i z) ≤ (t * total B (λ b → one b z))
    point (θ , y) = ≤-respˡ-≈ (let e = sym linear in *-cong e e) (jensen-square B t size _)
      where
      u v : Fin B → A
      u b = g i (block b y)
      v b = f i (block b y)
      linear : H i (θ , y) ≈ (t * total B (λ b → u b - v b))
      linear = sym (trans (*-cong refl (trans (total-+ B u (λ b → - v b)) (+-cong refl negs)))
        (solve 3 (λ t a b → t :* (a :+ (:- b)) := t :* a :+ (:- (t :* b))) refl t (total B u) (total B v)))
        where
        negs : total B (λ b → - v b) ≈ (- total B v)
        negs = trans (total-cong B (λ b → solve 1 (λ x → :- x := (:- x)) refl (v b)))
          (trans (total-cong B (λ b → neg-times (v b))) (trans (total-* B (- 1#) v) (sym (neg-times _))))
          where
          neg-times : ∀ x → (- x) ≈ ((- 1#) * x)
          neg-times x = trans (-‿cong (sym (*-identityˡ x))) (solve 2 (λ o x → :- (o :* x) := (:- o) :* x) refl 1# x)
    c : A
    c = E₁.mean (λ z → sq (h i z))
    value : Eᴮ.mean (λ z → t * total B (λ b → one b z)) ≈ c
    value = trans (Eᴮ.mean-* t ok-all) (trans (*-cong refl (trans (Bm.mean-total B ok-one)
        (trans (total-cong B (λ b → proj₂ (copies b _ (ok₁ i)))) (total-const B c))))
      (trans (sym (*-assoc _ _ _)) (trans (*-cong size refl) (*-identityˡ c))))

------------------------------------------------------------------------
-- The quality

quality : ∀ {w v} {Θ X Y : Set w} P₁ Pᴮ {B} block {m} t (exp : Op₁ A) Embedded Pooled →
  Quality {Θ = Θ} {X} {Y} P₁ Pᴮ {B} block {m} t {v} exp Embedded Pooled
quality P₁ Pᴮ block t exp Embedded Pooled ex copies prod₁ prodᴮ size
        Q₀ floor in₀ at₀ Q eφ trained H eN trainedᴮ R S λ′ inR X p q r 0≤p 0≤q 0≤r small-mis small-loss small-gap =
  trainedᴮ R inR _ (loosen exp ex Pᴮ R _ _ (+-mono-≤ˡ S (*-monoˡ (λ lt → asym lt (0<1/[1+] 1)) carried)) regret)
  where
  open Setting X
  module C₁ = Centre centre₁
  module Cᴮ = Centre centreᴮ
  square-avg : ∀ f → SquareE P₁ f → SquareE Pᴮ (average P₁ Pᴮ block t f)
  square-avg = average-square P₁ Pᴮ block t copies prodᴮ
  -- the loss at M bounds the error of the features there, and so on average at N
  error₁ : dist² P₁ c₁ est ≤ sq q
  error₁ = ≤-trans (transport P₁ exp ex prod₁ Q U c₁ est λ′ 0<λ centre₁ square-est tails _
    (trained Q₀ in₀ floor at₀)) small-loss
  carried : dist² Pᴮ cᴮ s ≤ sq ((p + q) + r)
  carried = triangle Pᴮ prodᴮ cᴮ (average P₁ Pᴮ block t c₁) (average P₁ Pᴮ block t est) s
    Cᴮ.square-c (square-avg c₁ C₁.square-c) (square-avg est square-est) square-s p q r 0≤p 0≤q 0≤r
    small-mis (≤-trans (averages P₁ Pᴮ block t copies prod₁ prodᴮ size c₁ est C₁.square-c square-est) error₁) small-gap
