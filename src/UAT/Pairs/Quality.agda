{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- The quality of PAIRS at size N: the proofs of UAT.Pairs.QualityStatements.
--
--   pythagoras  g − θ = (centre − θ) + (g − centre), and the cross term has
--               mean 0 (orthogonal)
--   excessM     v + x is at most exp (2κ) exp (2 E h) ≤ exp (2κ) v
--   averaged    drawn-sum of LinearHead: at each truth the mean square of the
--               average is m² + t var
--   quality     g − centre = mismatch + (α average (q − centre) + gap), young
--               twice, then averaged
--   from-loss   averaged and excessM
--   main        exp is monotone, and 1 + y ≤ exp y
------------------------------------------------------------------------

open import Algebra.Core using (Op₁; Op₂)
open import Relation.Binary.Core using (Rel)
open import Data.Real.Abstract.Field.Structures using (IsOrderedHeytingField)
open import Data.Real.Abstract.Lattice.Structures using (IsPseudoOrderedLattice)
module UAT.Pairs.Quality
  {a ℓ ℓ₂ ℓ₃} {A : Set a} {_≈_ : Rel A ℓ} {_#_ : Rel A ℓ₂} {_<_ : Rel A ℓ₃}
  {_+_ _*_ : Op₂ A} { -_ : Op₁ A} {0# 1# : A} {_⊔_ _⊓_ : Op₂ A}
  (F : IsOrderedHeytingField _≈_ _#_ _+_ _*_ -_ 0# 1# _<_)
  (L : IsPseudoOrderedLattice _≈_ _<_ _⊔_ _⊓_) where

open import Algebra.Bundles using (CommutativeRing)
open import Data.Fin.Base using (Fin; finToFun)
open import Data.Nat.Base using (ℕ; _^_)
open import Data.Product.Base using (_×_; _,_; proj₁; proj₂)
open import Level using (Level)

open IsOrderedHeytingField F
open import Data.Real.Abstract.Field.Properties F using (+-mono-≤; +-mono-≤ˡ; +-mono-≤-≤; square-nonneg)
import Data.Real.Abstract.Solver.Ring

open import UAT.Pairs.MetricStatements F L using (total)
open import UAT.Pairs.SpreadStatements F L using (Law)
open import UAT.Pairs.Floor F L using (0≤+; 0≤*; total-cong; total-+)
  renaming (mean-cong to law-cong)
open import UAT.Pairs.ScalingSizes F L using (*-monoˡ; ≤-addʳ)
open import UAT.Pairs.ScalingStatements F L using (Expectation)
open import UAT.Pairs.ScalingMeans F L using (module Means)
open import UAT.Pairs.SmoothStatements F L using (Exp)
open import UAT.Pairs.SandwichStatements F L using (Posterior; Excess)
open import UAT.Pairs.Sandwich F L using (module Exponential; module Bounds)
open import UAT.Pairs.LinearHead F L using (young; drawn-sum)
open import UAT.Pairs.PowerLaw F L using (power; sum; mean-sum; square-mean)
open import UAT.Pairs.Joint F L using (Weighted; joint)
open import UAT.Pairs.QualityStatements F L

private
  CR : CommutativeRing a ℓ
  CR = record { isCommutativeRing = isCommutativeRing }

  sq : A → A
  sq x = x * x

  variable
    w₁ : Level

open Data.Real.Abstract.Solver.Ring CR using (solve; _:+_; _:*_; :-_; _:=_)

private
  0≤minus : ∀ {x y} → x ≤ y → 0# ≤ (y - x)
  0≤minus {x} le = ≤-respˡ-≈ (-‿inverseʳ x) (+-mono-≤ (- x) le)

  0≤one+ : ∀ {r} → 0# ≤ r → 0# ≤ (1# + r)
  0≤one+ = 0≤+ (<⇒≤ 0<1)

-- exp is monotone
exp-mono : ∀ {exp : Op₁ A} → Exp exp → ∀ {x y} → x ≤ y → exp x ≤ exp y
exp-mono {exp} ex {x} {y} le = ≤-trans
  (≤-respˡ-≈ (*-identityʳ (exp x)) (*-monoˡ (0≤exp x) (≤-addʳ 1# (0≤minus le))))
  (tangent x y)
  where open Exponential ex

module _ (exp : Op₁ A) {Ω : Set w₁} (Π : Expectation Ω) (θ : Ω → A) where

  private
    module Π = Expectation Π

  ----------------------------------------------------------------------
  -- One size

  module _ {K : ℕ} (law : Ω → Law K) (okw : Weighted Π law) (X : Posterior exp (joint Π law okw)) where

    private
      E : Expectation (Ω × Fin K)
      E = joint Π law okw
      module E = Expectation E
      open Means E using (mean-cong)

      -- every function of the data has a mean
      ok-data : ∀ (f : Fin K → A) → E.Ok (λ p → f (proj₂ p))
      ok-data f z = Π.ok-cong (λ ω → *-comm (f z) _) (Π.ok-* (f z) (okw z))

    pythagoras : Pythagoras exp Π θ law okw X
    pythagoras centre I g = trans (mean-cong ok-whole split)
        (trans (E.mean-+ ok-first ok-rest) (+-cong spreads
          (trans (E.mean-+ ok-cross ok-last) (trans (+-cong cross-zero refl) (+-identityˡ _)))))
      where
      open Ideal I

      -- a(z) + b(z) θ + c(z) θ² has a mean
      ok-quad : (a b c : Fin K → A) → E.Ok (λ (ω , z) → a z + ((b z * θ ω) + (c z * sq (θ ω))))
      ok-quad a b c = E.ok-cong (λ (ω , z) → refl) (E.ok-+ (ok-data a) (E.ok-+ (times b ok-θ) (times c ok-θθ)))
        where
        times : ∀ (b : Fin K → A) {h : Ω × Fin K → A} → E.Ok h → E.Ok (λ p → b (proj₂ p) * h p)
        times b okh z = Π.ok-cong (λ ω → solve 3 (λ b w h → b :* (w :* h) := w :* (b :* h)) refl (b z) _ _) (Π.ok-* (b z) (okh z))

      d : Fin K → A
      d z = g z - centre z

      first cross last : Ω × Fin K → A
      first (ω , z) = sq (centre z - θ ω)
      cross (ω , z) = d z * (centre z - θ ω)
      last (ω , z) = sq (d z)

      twice : Ω × Fin K → A
      twice p = cross p + cross p

      ok-first : E.Ok first
      ok-first = E.ok-cong (λ (ω , z) → solve 3 (λ c t o → o :* (c :* c) :+ ((o :* (:- (c :+ c))) :* t :+ o :* (t :* t)) := o :* ((c :+ (:- t)) :* (c :+ (:- t)))) refl (centre z) (θ ω) 1# ⟨trans⟩ *-identityˡ _)
        (ok-quad (λ z → 1# * (centre z * centre z)) (λ z → 1# * (- (centre z + centre z))) (λ _ → 1#))
        where
        _⟨trans⟩_ = trans
        infixr 2 _⟨trans⟩_

      ok-c : E.Ok cross
      ok-c = E.ok-cong (λ (ω , z) → solve 3 (λ d c t → d :* c :+ ((:- d) :* t :+ (d :+ (:- d)) :* (t :* t)) := d :* (c :+ (:- t)) :+ (d :+ (:- d)) :* (t :* t)) refl (d z) (centre z) (θ ω)
            ⟨trans⟩ (+-cong refl (trans (*-cong (-‿inverseʳ _) refl) (zeroˡ _)) ⟨trans⟩ +-identityʳ _))
        (ok-quad (λ z → d z * centre z) (λ z → - d z) (λ z → d z - d z))
        where
        _⟨trans⟩_ = trans
        infixr 2 _⟨trans⟩_

      ok-cross : E.Ok twice
      ok-cross = E.ok-+ ok-c ok-c

      ok-last : E.Ok last
      ok-last = ok-data (λ z → sq (d z))

      ok-rest : E.Ok (λ p → twice p + last p)
      ok-rest = E.ok-+ ok-cross ok-last

      split : ∀ ((ω , z) : Ω × Fin K) →
        sq (g z - θ ω) ≈ (sq (centre z - θ ω) + (((d z * (centre z - θ ω)) + (d z * (centre z - θ ω))) + sq (d z)))
      split (ω , z) = solve 3 (λ g c t → (g :+ (:- t)) :* (g :+ (:- t)) :=
        (c :+ (:- t)) :* (c :+ (:- t)) :+ (((g :+ (:- c)) :* (c :+ (:- t)) :+ (g :+ (:- c)) :* (c :+ (:- t))) :+ (g :+ (:- c)) :* (g :+ (:- c)))) refl
        (g z) (centre z) (θ ω)

      ok-whole : E.Ok (λ (ω , z) → sq (g z - θ ω))
      ok-whole = E.ok-cong (λ (ω , z) → sym (split (ω , z))) (E.ok-+ ok-first ok-rest)

      cross-zero : E.mean twice ≈ 0#
      cross-zero = trans (E.mean-+ ok-c ok-c) (trans (+-cong (orthogonal d) (orthogonal d)) (+-identityˡ _))

    excessM : ExcessM exp Π θ law okw X
    excessM ex centre I q κ le = ≤-respˡ-≈ left (≤-respʳ-≈ right (+-mono-≤ (- V) bound))
      where
      open Exp ex
      open Bounds exp E ex
      V x e k : A
      V = v exp Π θ law okw X
      x = from exp Π θ law okw X q centre
      e = E.mean (Posterior.h X)
      k = exp (κ + κ)
      bound : (V + x) ≤ (k * V)
      bound = ≤-respˡ-≈ (pythagoras centre I q) (≤-trans le
        (≤-respˡ-≈ (sym (trans (exp-cong (solve 2 (λ k e → (k :+ e) :+ (k :+ e) := (k :+ k) :+ (e :+ e)) refl κ e)) (exp-+ _ _)))
          (*-monoˡ (0≤exp _) (wide X))))
      left : ((V + x) + (- V)) ≈ x
      left = trans (solve 3 (λ v x m → (v :+ x) :+ m := x :+ (v :+ m)) refl V x (- V))
        (trans (+-cong refl (-‿inverseʳ V)) (+-identityʳ x))
      right : ((k * V) + (- V)) ≈ (V * (k - 1#))
      right = trans (+-cong refl (-‿cong (sym (*-identityˡ V))))
        (solve 3 (λ k v o → k :* v :+ (:- (o :* v)) := v :* (k :+ (:- o))) refl k V 1#)

  ----------------------------------------------------------------------
  -- Blocks

  module _ {K : ℕ} (law : Ω → Law K) (okw : Weighted Π law) (B : ℕ) (t : A)
    (okwB : Weighted Π (λ ω → power (law ω) B)) where

    private
      E₁ : Expectation (Ω × Fin K)
      E₁ = joint Π law okw
      Eᴮ : Expectation (Ω × Fin (K ^ B))
      Eᴮ = joint Π (λ ω → power (law ω) B) okwB
      module E₁ = Expectation E₁
      module Eᴮ = Expectation Eᴮ
      open Means Π using (mean-cong; ok-total)

      -- the average over the blocks, as a function of the data alone
      avg : (Fin K → A) → Fin (K ^ B) → A
      avg f z = t * total B (λ i → f (finToFun {K} {B} z i))

      ok-dataᴮ : ∀ (f : Fin (K ^ B) → A) → Eᴮ.Ok (λ p → f (proj₂ p))
      ok-dataᴮ f z = Π.ok-cong (λ ω → *-comm (f z) _) (Π.ok-* (f z) (okwB z))

    averaged : Averaged exp Π θ law okw B t okwB
    averaged size 0≤t t≤1 f ok-s = equal , below
      where
      m q : Ω → A
      m ω = Law.mean (law ω) f
      q ω = Law.mean (law ω) (λ z → sq (f z))

      ok-q : Π.Ok q
      ok-q = ok-total K (λ z → Π.ok-cong (λ ω → *-comm (sq (f z)) _) (Π.ok-* (sq (f z)) (okw z)))

      u : A
      u = 1# - t

      mix : Ω → A
      mix ω = (t * q ω) + (u * sq (m ω))

      ok-mix : Π.Ok mix
      ok-mix = Π.ok-+ (Π.ok-* t ok-q) (Π.ok-* u ok-s)

      one : ∀ ω → Law.mean (power (law ω) B) (λ z → sq (avg f z)) ≈ mix ω
      one ω = trans (law-cong (power (law ω) B) (λ z → shape (sum (law ω) f B z)))
        (trans (mean-sum (law ω) f B (λ y → sq ((1# * (t * y)) - 0#)) (λ e → let e′ = +-cong (*-cong refl (*-cong refl e)) refl in *-cong e′ e′))
          (trans (drawn-sum (law ω) f B t 1# 0# size) value))
        where
        drop : ∀ y → (y - 0#) ≈ y
        drop y = trans (+-cong refl (trans (sym (+-identityˡ _)) (-‿inverseʳ 0#))) (+-identityʳ y)
        shape : ∀ y → sq (t * y) ≈ sq ((1# * (t * y)) - 0#)
        shape y = let e = sym (trans (drop _) (*-identityˡ (t * y))) in *-cong e e
        value : (sq ((1# * m ω) - 0#) + ((1# * 1#) * (t * Law.var (law ω) f))) ≈ mix ω
        value = trans (+-cong (let e = trans (drop _) (*-identityˡ (m ω)) in *-cong e e)
            (trans (*-cong (*-identityˡ 1#) refl) (*-identityˡ _)))
          (trans (+-cong (sym (*-identityˡ _)) refl)
            (solve 4 (λ o t q m → o :* (m :* m) :+ t :* (q :+ (:- (m :* m))) := t :* q :+ (o :+ (:- t)) :* (m :* m)) refl 1# t (q ω) (m ω)))

      mean-mix : Π.mean mix ≈ blocks exp Π θ law okw B t okwB f
      mean-mix = trans (Π.mean-+ (Π.ok-* t ok-q) (Π.ok-* u ok-s)) (+-cong (Π.mean-* t ok-q) (Π.mean-* u ok-s))

      equal : Eᴮ.mean (λ (ω , z) → sq (average exp Π θ law okw B t okwB f ω z)) ≈ blocks exp Π θ law okw B t okwB f
      equal = trans (sym (mean-cong ok-mix (λ ω → sym (one ω)))) mean-mix

      shared-le : shared exp Π θ law okw B t okwB f ≤ Π.mean q
      shared-le = Π.mean-mono ok-s ok-q (λ ω → ≤-respˡ-≈ (let e = drop (m ω) in *-cong e e)
        (≤-respʳ-≈ (law-cong (law ω) (λ z → let e = drop (f z) in *-cong e e)) (square-mean (law ω) f 0#)))
        where
        drop : ∀ y → (y - 0#) ≈ y
        drop y = trans (+-cong refl (trans (sym (+-identityˡ _)) (-‿inverseʳ 0#))) (+-identityʳ y)

      below : blocks exp Π θ law okw B t okwB f ≤ Π.mean q
      below = ≤-respʳ-≈ whole (+-mono-≤ˡ _ (*-monoˡ (0≤minus t≤1) shared-le))
        where
        whole : ((t * Π.mean q) + (u * Π.mean q)) ≈ Π.mean q
        whole = trans (sym (distribʳ _ t u)) (trans (*-cong (trans (solve 3 (λ t o m → t :+ (o :+ m) := o :+ (t :+ m)) refl t 1# (- t))
          (trans (+-cong refl (-‿inverseʳ t)) (+-identityʳ 1#))) refl) (*-identityˡ _))

    ------------------------------------------------------------------
    -- From M to N

    module _ (X₁ : Posterior exp (joint Π law okw)) (Xᴮ : Posterior exp (joint Π (λ ω → power (law ω) B) okwB))
      (centre₁ : Fin K → A) (centreᴮ : Fin (K ^ B) → A) (q : Fin K → A) (g : Fin (K ^ B) → A) (α c : A) where

      private
        lawᴮ : Ω → Law (K ^ B)
        lawᴮ ω = power (law ω) B

        offs : Fin K → A
        offs = off exp Π θ law okw B t okwB X₁ Xᴮ centre₁ centreᴮ q g α c

        V₁ Vᴮ I : A
        V₁ = v exp Π θ law okw X₁
        Vᴮ = v exp Π θ lawᴮ okwB Xᴮ
        I = J exp Π θ lawᴮ okwB Xᴮ

        exc : A → A → A → A → A → A
        exc = excess exp Π θ law okw B t okwB X₁ Xᴮ centre₁ centreᴮ q g α c

        0≤I : Exp exp → 0# ≤ I
        0≤I ex = ≤-trans (0≤exp _) (sharp Xᴮ)
          where open Bounds exp Eᴮ ex

        excess-mono : ∀ r r′ → Weights r r′ → ∀ p p′ → Weights p p′ →
          ∀ {x y} → x ≤ y → exc r r′ p p′ x ≤ exc r r′ p p′ y
        excess-mono r r′ W p p′ W′ le = +-mono-≤ˡ _ (*-monoˡ (0≤one+ (Weights.0≤r′ W))
          (+-mono-≤ _ (*-monoˡ (0≤one+ (Weights.0≤r W′)) (*-monoˡ (square-nonneg α) le))))

      quality : Quality exp Π θ law okw B t okwB X₁ Xᴮ centre₁ centreᴮ q g α c
      quality ex S r r′ W p p′ W′ D le =
        ≤-trans informed (*-monoˡ (0≤I ex) total-error)
        where
        open Exp ex
        open Bounds exp Eᴮ ex
        open Setting S
        e : A
        e = Eᴮ.mean (Posterior.h Xᴮ)

        err : A
        err = error exp Π θ lawᴮ okwB Xᴮ g

        informed : exp (D + D) ≤ (I * err)
        informed = ≤-respˡ-≈ (trans (sym (exp-+ _ _)) (exp-cong
            (solve 2 (λ d e → (:- (e :+ e)) :+ ((d :+ e) :+ (d :+ e)) := d :+ d) refl D e)))
          (≤-trans (*-monoˡ (0≤exp _) le)
            (≤-respˡ-≈ (*-comm _ _) (≤-respʳ-≈ (*-comm _ _)
              (*-monoˡ (≤-trans (0≤exp _) le) (sharp Xᴮ)))))

        M G H : Fin (K ^ B) → A
        M z = sq (((α * avg centre₁ z) + c) - centreᴮ z)
        G z = sq (g z - ((α * avg q z) + c))
        H z = sq (avg offs z)

        inner bound : Fin (K ^ B) → A
        inner z = ((1# + p) * (sq α * H z)) + ((1# + p′) * G z)
        bound z = ((1# + r) * M z) + ((1# + r′) * inner z)

        linear : ∀ z → avg q z ≈ (avg centre₁ z + avg offs z)
        linear z = trans (*-cong refl (trans (total-cong B (λ i → split (finToFun {K} {B} z i))) (total-+ B _ _))) (distribˡ t _ _)
          where
          split : ∀ x → q x ≈ (centre₁ x + offs x)
          split x = sym (trans (solve 3 (λ c q m → c :+ (q :+ m) := q :+ (c :+ m)) refl (centre₁ x) (q x) (- centre₁ x))
            (trans (+-cong refl (-‿inverseʳ _)) (+-identityʳ _)))

        point : ∀ z → sq (g z - centreᴮ z) ≤ bound z
        point z = ≤-trans (young (Weights.0≤r W) (Weights.0≤r′ W) (Weights.inverse W) x y (g z - centreᴮ z) sum-xy)
          (+-mono-≤ˡ _ (*-monoˡ (0≤one+ (Weights.0≤r′ W)) second))
          where
          x y gp : A
          x = ((α * avg centre₁ z) + c) - centreᴮ z
          gp = g z - ((α * avg q z) + c)
          y = (α * avg offs z) + gp
          sum-xy : (x + y) ≈ (g z - centreᴮ z)
          sum-xy = trans (+-cong refl (+-cong refl (+-cong refl (-‿cong (+-cong (*-cong refl (linear z)) refl)))))
            (solve 6 (λ α c m n g b → ((α :* m :+ c) :+ (:- b)) :+ (α :* n :+ (g :+ (:- (α :* (m :+ n) :+ c)))) := g :+ (:- b)) refl
              α c (avg centre₁ z) (avg offs z) (g z) (centreᴮ z))
          second : sq y ≤ inner z
          second = ≤-respʳ-≈ (+-cong (*-cong refl (solve 2 (λ a h → (a :* h) :* (a :* h) := (a :* a) :* (h :* h)) refl α (avg offs z))) refl)
            (young (Weights.0≤r W′) (Weights.0≤r′ W′) (Weights.inverse W′) (α * avg offs z) gp y refl)

        ok-M = ok-dataᴮ M
        ok-G = ok-dataᴮ G
        ok-H = ok-dataᴮ H
        ok-αH = Eᴮ.ok-* (sq α) ok-H
        ok-PH = Eᴮ.ok-* (1# + p) ok-αH
        ok-PG = Eᴮ.ok-* (1# + p′) ok-G
        ok-inner = Eᴮ.ok-+ ok-PH ok-PG
        ok-rM = Eᴮ.ok-* (1# + r) ok-M
        ok-ri = Eᴮ.ok-* (1# + r′) ok-inner

        mean-H : Eᴮ.mean (λ p → H (proj₂ p)) ≈ blocks exp Π θ law okw B t okwB offs
        mean-H = proj₁ (averaged size 0≤t t≤1 offs ok-common)

        mean-bound : Eᴮ.mean (λ p → bound (proj₂ p)) ≈ exc r r′ p p′ (blocks exp Π θ law okw B t okwB offs)
        mean-bound = trans (Eᴮ.mean-+ ok-rM ok-ri) (+-cong (Eᴮ.mean-* _ ok-M)
          (trans (Eᴮ.mean-* _ ok-inner) (*-cong refl (trans (Eᴮ.mean-+ ok-PH ok-PG)
            (+-cong (trans (Eᴮ.mean-* _ ok-αH) (*-cong refl (trans (Eᴮ.mean-* _ ok-H) (*-cong refl mean-H))))
              (Eᴮ.mean-* _ ok-G))))))

        gap-le : from exp Π θ lawᴮ okwB Xᴮ g centreᴮ ≤ exc r r′ p p′ (blocks exp Π θ law okw B t okwB offs)
        gap-le = ≤-respʳ-≈ mean-bound (Eᴮ.mean-mono (ok-dataᴮ (λ z → sq (g z - centreᴮ z))) (Eᴮ.ok-+ ok-rM ok-ri)
          (λ (ω , z) → point z))

        total-error : err ≤ (Vᴮ + exc r r′ p p′ (blocks exp Π θ law okw B t okwB offs))
        total-error = ≤-respˡ-≈ (sym (pythagoras lawᴮ okwB Xᴮ centreᴮ idealᴮ g)) (+-mono-≤ˡ _ gap-le)

      from-loss : FromLoss exp Π θ law okw B t okwB X₁ Xᴮ centre₁ centreᴮ q g α c
      from-loss ex S r r′ W p p′ W′ D le κ le₁ = ≤-trans (quality ex S r r′ W p p′ W′ D le)
        (*-monoˡ (0≤I ex) (+-mono-≤ˡ _ (excess-mono r r′ W p p′ W′ small)))
        where
        open Setting S
        small : blocks exp Π θ law okw B t okwB offs ≤ (V₁ * (exp (κ + κ) - 1#))
        small = ≤-trans (proj₂ (averaged size 0≤t t≤1 offs ok-common))
          (excessM law okw X₁ ex centre₁ ideal₁ q κ le₁)

      main : Main exp Π θ law okw B t okwB X₁ Xᴮ centre₁ centreᴮ q g α c
      main ex S r r′ W p p′ W′ D le κ le₁ floor eφ eM eN lossN κ≤ loss≤ S′ exS y small =
        ≤-respʳ-≈ refl (≤-trans (+-mono-≤-≤ loss≤ loss≤)
          (≤-respˡ-≈ (solve 2 (λ d e → (d :+ d) :+ (e :+ e) := (d :+ e) :+ (d :+ e)) refl D eN) (+-mono-≤ _ DD)))
        where
        open Exp ex
        open Exponential ex using (0≤exp; reflects)
        κ′ : A
        κ′ = (floor + eφ) + eM
        0≤V₁ : 0# ≤ V₁
        0≤V₁ = ≤-trans (0≤exp _) (wide X₁)
          where open Bounds exp E₁ ex using (wide)
        grow : (V₁ * (exp (κ + κ) - 1#)) ≤ (V₁ * (exp (κ′ + κ′) - 1#))
        grow = *-monoˡ 0≤V₁ (+-mono-≤ _ (exp-mono ex (+-mono-≤-≤ κ≤ κ≤)))
        high : exp (D + D) ≤ (I * (Vᴮ + (y * Vᴮ)))
        high = ≤-trans (from-loss ex S r r′ W p p′ W′ D le κ le₁)
          (*-monoˡ (0≤I ex) (+-mono-≤ˡ _ (≤-trans (excess-mono r r′ W p p′ W′ grow) small)))
        shape : (I * (Vᴮ + (y * Vᴮ))) ≈ (exp (S′ + S′) * (1# + y))
        shape = trans (*-cong refl (+-cong (sym (*-identityˡ Vᴮ)) refl))
          (trans (solve 4 (λ i v o y → i :* (o :* v :+ y :* v) := (i :* v) :* (o :+ y)) refl I Vᴮ 1# y)
            (*-cong (sym exS) refl))
        DD : (D + D) ≤ ((S′ + S′) + y)
        DD = reflects (≤-trans high (≤-respˡ-≈ (sym shape)
          (≤-respʳ-≈ (sym (exp-+ _ _)) (*-monoˡ (0≤exp _) (above y)))))
