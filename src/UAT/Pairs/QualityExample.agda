{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- UAT.Pairs.Quality applies, so that nothing there is vacuous.
--
-- The truths are θ = 2 and θ = − 2, each with probability ½.  A block is one
-- sign, that of θ with probability ¾.  There are B = 2 blocks, t = ½.
--
--   one block   the posterior mean is the sign, ± 1, with mean square error 3
--   two blocks  it is ± 8/5 for two equal signs and 0 otherwise, with mean
--               square error 12/5
--   posteriors  h = 0, info = 1, the spread constant (3, resp. 12/5)
--   the head    q = ± 2 on one block, so off² = 1; at size N it is
--               α · average q with α = 8/5: mismatch 0 and gap 0
--   blocks off  ½ + ½ · ¼ = 5/8
--   from-loss   q has error 4 ≤ exp 3, so κ = 3/2 is enough
------------------------------------------------------------------------

open import Algebra.Core using (Op₁; Op₂)
open import Relation.Binary.Core using (Rel)
open import Data.Real.Abstract.Field.Structures using (IsOrderedHeytingField)
open import Data.Real.Abstract.Lattice.Structures using (IsPseudoOrderedLattice)
module UAT.Pairs.QualityExample
  {a ℓ ℓ₂ ℓ₃} {A : Set a} {_≈_ : Rel A ℓ} {_#_ : Rel A ℓ₂} {_<_ : Rel A ℓ₃}
  {_+_ _*_ : Op₂ A} { -_ : Op₁ A} {0# 1# : A} {_⊔_ _⊓_ : Op₂ A}
  (F : IsOrderedHeytingField _≈_ _#_ _+_ _*_ -_ 0# 1# _<_)
  (L : IsPseudoOrderedLattice _≈_ _<_ _⊔_ _⊓_) where

open import Algebra.Bundles using (CommutativeRing)
open import Data.Fin.Base using (Fin; zero; suc; finToFun)
open import Data.Integer.Base using (+_)
open import Data.Nat.Base using (_^_)
open import Data.Product.Base using (_,_; proj₁; proj₂)

open IsOrderedHeytingField F hiding (zero)
open import Data.Real.Abstract.Complete F using (1/[1+_]; 1/[1+]-inverse; 0<1/[1+])
import Data.Real.Abstract.Solver.Ring

open import UAT.Pairs.MetricStatements F L using (total)
open import UAT.Pairs.SpreadStatements F L using (Law)
open import UAT.Pairs.Floor F L using (0≤+)
open import UAT.Pairs.ScalingSizes F L using (≤-addʳ)
open import UAT.Pairs.ScalingStatements F L using (Expectation)
open import UAT.Pairs.ScalingMeans F L using (finite-law)
open import UAT.Pairs.SmoothStatements F L using (Exp)
open import UAT.Pairs.SandwichStatements F L using (Posterior)
open import UAT.Pairs.Sandwich F L using (module Exponential)
open import UAT.Pairs.PowerLaw F L using (power)
open import UAT.Pairs.Joint F L using (Weighted; joint)
open import UAT.Pairs.QualityStatements F L
open import UAT.Pairs.Quality F L

private
  CR : CommutativeRing a ℓ
  CR = record { isCommutativeRing = isCommutativeRing }

  sq : A → A
  sq x = x * x

open Data.Real.Abstract.Solver.Ring CR using (solve; con; _:+_; _:*_; :-_; _:=_)

private
  two three n2 n4 n5 : A
  two = 1# + 1#
  three = 1# + (1# + 1#)
  n2 = 1# + (1# + 0#)
  n4 = 1# + (1# + (1# + (1# + 0#)))
  n5 = 1# + (1# + (1# + (1# + (1# + 0#))))

  -- ½, ¼ and 1/5; abstract, so that nothing unfolds the inverses
  abstract
    h u f : A
    h = 1/[1+ 1 ]
    u = 1/[1+ 3 ]
    f = 1/[1+ 4 ]

    0≤h : 0# ≤ h
    0≤h = <⇒≤ (0<1/[1+] 1)
    0≤u : 0# ≤ u
    0≤u = <⇒≤ (0<1/[1+] 3)
    0≤f : 0# ≤ f
    0≤f = <⇒≤ (0<1/[1+] 4)

    h-two : (h * n2) ≈ 1#
    h-two = trans (*-comm h _) (1/[1+]-inverse 1)

    quarters : (n4 * u) ≈ 1#
    quarters = 1/[1+]-inverse 3

    fifths : (n5 * f) ≈ 1#
    fifths = 1/[1+]-inverse 4

  halves : (h + h) ≈ 1#
  halves = trans (solve 1 (λ h → h :+ h := h :* (con (+ 1) :+ (con (+ 1) :+ con (+ 0)))) refl h) h-two

  p : A
  p = u + (u + u)

  0≤p : 0# ≤ p
  0≤p = 0≤+ 0≤u (0≤+ 0≤u 0≤u)

  p+u : (p + u) ≈ 1#
  p+u = trans (solve 1 (λ u → (u :+ (u :+ u)) :+ u := (con (+ 1) :+ (con (+ 1) :+ (con (+ 1) :+ (con (+ 1) :+ con (+ 0))))) :* u) refl u) quarters

  coin : ∀ x y → 0# ≤ x → 0# ≤ y → (x + y) ≈ 1# → Law 2
  coin x y 0≤x 0≤y e = record { weight = weight ; positive = positive ; one = trans (+-cong refl (+-identityʳ y)) e }
    where
    weight : Fin 2 → A
    weight zero    = x
    weight (suc _) = y
    positive : ∀ r → 0# ≤ weight r
    positive zero    = 0≤x
    positive (suc _) = 0≤y

------------------------------------------------------------------------
-- The model

truths : Law 2
truths = coin h h 0≤h 0≤h halves

-- abstract: if Π unfolds, comparing two of the types below takes minutes
abstract
  Π : Expectation (Fin 2)
  Π = proj₁ (finite-law 2 truths)

  ok-Π : ∀ k → Expectation.Ok Π k
  ok-Π = proj₁ (proj₂ (finite-law 2 truths))

  mean-Π : ∀ k → Expectation.mean Π k ≈ ((h * k zero) + ((h * k (suc zero)) + 0#))
  mean-Π k = proj₂ (proj₂ (finite-law 2 truths)) k

private
  module Π = Expectation Π

θ : Fin 2 → A
θ zero    = two
θ (suc _) = - two

datum : Fin 2 → Law 2
datum zero    = coin p u 0≤p 0≤u p+u
datum (suc _) = coin u p 0≤u 0≤p (trans (+-comm u p) p+u)

okw : Weighted Π datum
okw _ = ok-Π _

okwB : Weighted Π (λ ω → power (datum ω) 2)
okwB _ = ok-Π _

sign : Fin 2 → A
sign zero    = 1#
sign (suc _) = - 1#

centre₁ q : Fin 2 → A
centre₁ = sign
q z = two * sign z

centreᴮ : Fin (2 ^ 2) → A
centreᴮ z = (f * n4) * total 2 (λ i → sign (finToFun {2} {2} z i))

α : A
α = (f * n4) * two

g : Fin (2 ^ 2) → A
g z = (α * (h * total 2 (λ i → q (finToFun {2} {2} z i)))) + 0#

V₁ Vᴮ : A
V₁ = three
Vᴮ = (f * n4) * three

private
  1≤V₁ : 1# ≤ V₁
  1≤V₁ = ≤-addʳ 1# (0≤+ (<⇒≤ 0<1) (<⇒≤ 0<1))

  -- 12/5 = 1 + 7 · (1/5)
  1≤Vᴮ : 1# ≤ Vᴮ
  1≤Vᴮ = ≤-respʳ-≈ (sym value) (≤-addʳ 1# (0≤+ 0≤f (0≤+ 0≤f (0≤+ 0≤f (0≤+ 0≤f (0≤+ 0≤f (0≤+ 0≤f 0≤f)))))))
    where
    value : Vᴮ ≈ (1# + (f + (f + (f + (f + (f + (f + f)))))))
    value = trans (solve 1 (λ f → let o = con (+ 1); z = con (+ 0) in
        (f :* (o :+ (o :+ (o :+ (o :+ z))))) :* (o :+ (o :+ o)) :=
        (o :+ (o :+ (o :+ (o :+ (o :+ z))))) :* f :+ (f :+ (f :+ (f :+ (f :+ (f :+ (f :+ f))))))) refl f)
      (+-cong fifths refl)

------------------------------------------------------------------------
-- The posteriors and the ideal estimates

module _ (exp : Op₁ A) (ex : Exp exp) where

  open Exp ex
  open Exponential ex

  private
    flat : ∀ {Δ : Set} (E : Expectation Δ) (v : A) → 1# ≤ v → Posterior exp E
    flat E v 1≤v = record
      { h = λ _ → 0# ; spread = λ _ → v ; info = λ _ → 1#
      ; ok-h = Expectation.ok-const E 0# ; ok-spread = Expectation.ok-const E v ; ok-info = Expectation.ok-const E 1#
      ; widest = λ _ → ≤-respˡ-≈ (sym (trans (exp-cong (+-identityˡ 0#)) exp0)) 1≤v
      ; sharpest = λ _ → ≤-reflexive (trans (exp-cong (trans (-‿cong (+-identityˡ 0#)) minus0)) exp0)
      }
      where
      minus0 : (- 0#) ≈ 0#
      minus0 = trans (sym (+-identityˡ _)) (-‿inverseʳ 0#)

  X₁ : Posterior exp (joint Π datum okw)
  X₁ = flat (joint Π datum okw) V₁ 1≤V₁

  Xᴮ : Posterior exp (joint Π (λ ω → power (datum ω) 2) okwB)
  Xᴮ = flat (joint Π (λ ω → power (datum ω) 2) okwB) Vᴮ 1≤Vᴮ

  private
    module E₁ = Expectation (joint Π datum okw)
    module Eᴮ = Expectation (joint Π (λ ω → power (datum ω) 2) okwB)

  ideal₁ : Ideal exp Π θ datum okw X₁ centre₁
  ideal₁ = record
    { ok-θ = λ _ → ok-Π _ ; ok-θθ = λ _ → ok-Π _
    ; orthogonal = λ k → trans (mean-Π _) (solve 4 (λ h u x y → let o = con (+ 1); n = :- o; z = con (+ 0); t = o :+ o; p = u :+ (u :+ u) in
        h :* (p :* (x :* (o :+ (:- t))) :+ (u :* (y :* (n :+ (:- t))) :+ z)) :+
        (h :* (u :* (x :* (o :+ (:- (:- t)))) :+ (p :* (y :* (n :+ (:- (:- t)))) :+ z)) :+ z) := z) refl h u (k zero) (k (suc zero)))
    ; spreads = trans value (sym (E₁.mean-const V₁))
    }
    where
    value : error exp Π θ datum okw X₁ centre₁ ≈ V₁
    value = trans (mean-Π _) (trans (solve 2 (λ h u → let o = con (+ 1); n = :- o; z = con (+ 0); t = o :+ o; p = u :+ (u :+ u); s = λ x → x :* x in
          h :* (p :* s (o :+ (:- t)) :+ (u :* s (n :+ (:- t)) :+ z)) :+
          (h :* (u :* s (o :+ (:- (:- t))) :+ (p :* s (n :+ (:- (:- t))) :+ z)) :+ z) :=
          (h :+ h) :* ((o :+ (o :+ o)) :* ((o :+ (o :+ (o :+ (o :+ z)))) :* u))) refl h u)
      (trans (*-cong halves (*-cong refl quarters)) (trans (*-identityˡ _) (*-identityʳ _))))

  idealᴮ : Ideal exp Π θ (λ ω → power (datum ω) 2) okwB Xᴮ centreᴮ
  idealᴮ = record
    { ok-θ = λ _ → ok-Π _ ; ok-θθ = λ _ → ok-Π _
    ; orthogonal = orth
    ; spreads = trans value (sym (Eᴮ.mean-const Vᴮ))
    }
    where
    orth : ∀ (k : Fin (2 ^ 2) → A) → Eᴮ.mean (λ (ω , z) → k z * (centreᴮ z - θ ω)) ≈ 0#
    orth k = trans (mean-Π _) (trans (solve 7 (λ h u f a b c d → let
            o = con (+ 1); n = :- o; z = con (+ 0); t = o :+ o; p = u :+ (u :+ u); m = :- t
            four = o :+ (o :+ (o :+ (o :+ z))); five = o :+ four
            e = λ x y → (f :* four) :* (x :+ (y :+ z))
            w = λ x y → x :* (y :* o)
            K = h :* ((four :* u) :* (four :* u) :* (a :+ (:- d)))
          in
          h :* (w p p :* (a :* (e o o :+ (:- t))) :+ (w p u :* (b :* (e o n :+ (:- t))) :+
            (w u p :* (c :* (e n o :+ (:- t))) :+ (w u u :* (d :* (e n n :+ (:- t))) :+ z)))) :+
          (h :* (w u u :* (a :* (e o o :+ (:- m))) :+ (w u p :* (b :* (e o n :+ (:- m))) :+
            (w p u :* (c :* (e n o :+ (:- m))) :+ (w p p :* (d :* (e n n :+ (:- m))) :+ z)))) :+ z)
          := K :* (five :* f) :+ (:- K))
          refl h u f (k zero) (k (suc zero)) (k (suc (suc zero))) (k (suc (suc (suc zero)))))
      (trans (+-cong (trans (*-cong refl fifths) (*-identityʳ _)) refl) (-‿inverseʳ _)))

    value : error exp Π θ (λ ω → power (datum ω) 2) okwB Xᴮ centreᴮ ≈ Vᴮ
    value = trans (mean-Π _) (trans (solve 3 (λ h u f → let
            o = con (+ 1); n = :- o; z = con (+ 0); t = o :+ o; p = u :+ (u :+ u); m = :- t
            four = o :+ (o :+ (o :+ (o :+ z))); five = o :+ four
            e = λ x y → (f :* four) :* (x :+ (y :+ z))
            w = λ x y → x :* (y :* o)
            s = λ x → x :* x
            c64 = four :* four :* four
            K = (u :* u) :* ((c64 :+ c64) :* f :+ (:- c64))
          in
          h :* (w p p :* s (e o o :+ (:- t)) :+ (w p u :* s (e o n :+ (:- t)) :+
            (w u p :* s (e n o :+ (:- t)) :+ (w u u :* s (e n n :+ (:- t)) :+ z)))) :+
          (h :* (w u u :* s (e o o :+ (:- m)) :+ (w u p :* s (e o n :+ (:- m)) :+
            (w p u :* s (e n o :+ (:- m)) :+ (w p p :* s (e n n :+ (:- m)) :+ z)))) :+ z)
          := (h :+ h) :* (((four :* u) :* (four :* u)) :* ((f :* four) :* (o :+ (o :+ o))) :+ (K :* (five :* f) :+ (:- K))))
          refl h u f)
      (trans (*-cong halves (trans (+-cong (trans (*-cong (trans (*-cong quarters quarters) (*-identityˡ 1#)) refl) (*-identityˡ _))
            (trans (+-cong (trans (*-cong refl fifths) (*-identityʳ _)) refl) (-‿inverseʳ _))) (+-identityʳ _)))
        (*-identityˡ _)))

  ----------------------------------------------------------------------
  -- The setting

  private
    offs : Fin 2 → A
    offs = off exp Π θ datum okw 2 h okwB X₁ Xᴮ centre₁ centreᴮ q g α 0#

  setting : Setting exp Π θ datum okw 2 h okwB X₁ Xᴮ centre₁ centreᴮ q g α 0#
  setting = record
    { size = h-two
    ; 0≤t = 0≤h
    ; t≤1 = ≤-respʳ-≈ halves (≤-addʳ h 0≤h)
    ; ideal₁ = ideal₁
    ; idealᴮ = idealᴮ
    ; ok-common = ok-Π _
    }

  private
    zero-square : ∀ {x y} → x ≈ y → sq (x - y) ≈ 0#
    zero-square e = trans (*-cong (trans (+-cong e refl) (-‿inverseʳ _)) refl) (zeroˡ _)

    zero-mean : ∀ (k : Fin (2 ^ 2) → A) → (∀ z → k z ≈ 0#) → Eᴮ.mean (λ (ω , z) → k z) ≈ 0#
    zero-mean k e = trans (≤-antisym
        (Eᴮ.mean-mono (λ _ → ok-Π _) (λ _ → ok-Π _) (λ (ω , z) → ≤-reflexive (e z)))
        (Eᴮ.mean-mono (λ _ → ok-Π _) (λ _ → ok-Π _) (λ (ω , z) → ≤-reflexive (sym (e z)))))
      (Eᴮ.mean-const 0#)

  no-mismatch : mismatch exp Π θ datum okw 2 h okwB X₁ Xᴮ centre₁ centreᴮ q g α 0# ≈ 0#
  no-mismatch = zero-mean (λ z → sq (((α * (h * total 2 (λ i → sign (finToFun {2} {2} z i)))) + 0#) - centreᴮ z))
    (λ z → zero-square (equal (total 2 (λ i → sign (finToFun {2} {2} z i)))))
    where
    equal : ∀ s → ((α * (h * s)) + 0#) ≈ ((f * n4) * s)
    equal s = trans (+-identityʳ _) (trans (solve 3 (λ c h s → (c :* (con (+ 1) :+ con (+ 1))) :* (h :* s) := (c :* s) :* (h :+ h)) refl (f * n4) h s)
      (trans (*-cong refl halves) (*-identityʳ _)))

  no-gap : gap exp Π θ datum okw 2 h okwB X₁ Xᴮ centre₁ centreᴮ q g α 0# ≈ 0#
  no-gap = zero-mean (λ z → sq (g z - g z)) (λ z → zero-square refl)

  -- ½ · 1 + ½ · ¼
  value-off : blocks exp Π θ datum okw 2 h okwB offs ≈ (h + (h * u))
  value-off = +-cong (trans (*-cong refl square) (*-identityʳ h)) (*-cong one-minus common)
    where
    one-minus : (1# - h) ≈ h
    one-minus = trans (+-cong (sym halves) refl) (trans (+-assoc h h (- h)) (trans (+-cong refl (-‿inverseʳ h)) (+-identityʳ h)))

    square : E₁.mean (λ (ω , z) → sq (offs z)) ≈ 1#
    square = trans (mean-Π _) (trans (solve 2 (λ h u → let o = con (+ 1); n = :- o; z = con (+ 0); t = o :+ o; p = u :+ (u :+ u); s = λ x → x :* x; d = λ x → s ((t :* x) :+ (:- x)) in
            h :* (p :* d o :+ (u :* d n :+ z)) :+ (h :* (u :* d o :+ (p :* d n :+ z)) :+ z) :=
            (h :+ h) :* ((o :+ (o :+ (o :+ (o :+ z)))) :* u)) refl h u)
      (trans (*-cong halves quarters) (*-identityˡ 1#)))

    common : shared exp Π θ datum okw 2 h okwB offs ≈ u
    common = trans (mean-Π _) (trans (solve 2 (λ h u → let o = con (+ 1); n = :- o; z = con (+ 0); t = o :+ o; p = u :+ (u :+ u); s = λ x → x :* x; d = λ x → (t :* x) :+ (:- x) in
            h :* s (p :* d o :+ (u :* d n :+ z)) :+ (h :* s (u :* d o :+ (p :* d n :+ z)) :+ z) :=
            (h :+ h) :* (((o :+ (o :+ (o :+ (o :+ z)))) :* u) :* u)) refl h u)
      (trans (*-cong halves (trans (*-cong quarters refl) (*-identityˡ u))) (*-identityˡ u)))

  ----------------------------------------------------------------------
  -- What the theorems say

  private
    J-one : J exp Π θ (λ ω → power (datum ω) 2) okwB Xᴮ ≈ 1#
    J-one = Eᴮ.mean-const 1#

    V-value : v exp Π θ (λ ω → power (datum ω) 2) okwB Xᴮ ≈ Vᴮ
    V-value = Eᴮ.mean-const Vᴮ

    V₁-value : v exp Π θ datum okw X₁ ≈ V₁
    V₁-value = E₁.mean-const V₁

    -- only the second term of excess is left
    simplify : ∀ r r′ p′ p x → ((J exp Π θ (λ ω → power (datum ω) 2) okwB Xᴮ) * (v exp Π θ (λ ω → power (datum ω) 2) okwB Xᴮ +
      excess exp Π θ datum okw 2 h okwB X₁ Xᴮ centre₁ centreᴮ q g α 0# r r′ p p′ x)) ≈
      (Vᴮ + ((1# + r′) * ((1# + p) * (sq α * x))))
    simplify r r′ p′ p x = trans (*-cong J-one (+-cong V-value (trans
        (+-cong (trans (*-cong refl no-mismatch) (zeroʳ _))
          (*-cong refl (trans (+-cong refl (trans (*-cong refl no-gap) (zeroʳ _))) (+-identityʳ _))))
        (+-identityˡ _)))) (*-identityˡ _)

  quality-here : ∀ r r′ → Weights r r′ → ∀ p′ p″ → Weights p′ p″ → ∀ D →
    AtMost exp Π θ (λ ω → power (datum ω) 2) okwB Xᴮ D (error exp Π θ (λ ω → power (datum ω) 2) okwB Xᴮ g) →
    exp (D + D) ≤ (Vᴮ + ((1# + r′) * ((1# + p′) * (sq α * (h + (h * u))))))
  quality-here r r′ W p′ p″ W′ D le = ≤-respʳ-≈
    (trans (simplify r r′ p″ p′ _) (+-cong refl (*-cong refl (*-cong refl (*-cong refl value-off)))))
    (quality exp Π θ datum okw 2 h okwB X₁ Xᴮ centre₁ centreᴮ q g α 0# ex setting r r′ W p′ p″ W′ D le)

  -- the loss at one block: q has error 4 ≤ exp 3
  κ : A
  κ = three * h

  private
    error-q : error exp Π θ datum okw X₁ q ≈ (1# + three)
    error-q = trans (mean-Π _) (trans (solve 2 (λ h u → let o = con (+ 1); n = :- o; z = con (+ 0); t = o :+ o; p = u :+ (u :+ u); s = λ x → x :* x in
          h :* (p :* s ((t :* o) :+ (:- t)) :+ (u :* s ((t :* n) :+ (:- t)) :+ z)) :+
          (h :* (u :* s ((t :* o) :+ (:- (:- t))) :+ (p :* s ((t :* n) :+ (:- (:- t))) :+ z)) :+ z) :=
          (h :+ h) :* ((o :+ (o :+ (o :+ o))) :* ((o :+ (o :+ (o :+ (o :+ z)))) :* u))) refl h u)
      (trans (*-cong halves (*-cong refl quarters)) (trans (*-identityˡ _) (*-identityʳ _))))

  at-least : AtLeast exp Π θ datum okw X₁ κ (error exp Π θ datum okw X₁ q)
  at-least = ≤-respˡ-≈ (sym error-q) (≤-respʳ-≈ (exp-cong (sym double)) (above three))
    where
    e : A
    e = E₁.mean (λ _ → 0#)
    twice : (κ + κ) ≈ three
    twice = trans (sym (distribˡ three h h)) (trans (*-cong refl halves) (*-identityʳ three))
    double : ((κ + e) + (κ + e)) ≈ three
    double = trans (let e′ = trans (+-cong refl (E₁.mean-const 0#)) (+-identityʳ κ) in +-cong e′ e′) twice

  from-loss-here : ∀ r r′ → Weights r r′ → ∀ p′ p″ → Weights p′ p″ → ∀ D →
    AtMost exp Π θ (λ ω → power (datum ω) 2) okwB Xᴮ D (error exp Π θ (λ ω → power (datum ω) 2) okwB Xᴮ g) →
    exp (D + D) ≤ (Vᴮ + ((1# + r′) * ((1# + p′) * (sq α * (V₁ * (exp (κ + κ) - 1#))))))
  from-loss-here r r′ W p′ p″ W′ D le = ≤-respʳ-≈
    (trans (simplify r r′ p″ p′ _) (+-cong refl (*-cong refl (*-cong refl (*-cong refl (*-cong V₁-value refl))))))
    (from-loss exp Π θ datum okw 2 h okwB X₁ Xᴮ centre₁ centreᴮ q g α 0# ex setting r r′ W p′ p″ W′ D le κ at-least)
