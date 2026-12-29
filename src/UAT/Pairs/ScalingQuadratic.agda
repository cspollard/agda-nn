{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- The mean and variance of the quadratic form: the proofs of MeanLaw and
-- VarianceLaw of UAT.Pairs.ScalingStatements.
--
--   mean-bilin      E (Σ cᵢ ξᵢ) (Σ dⱼ ξⱼ) = form C c d
--   trace-sum       tr (GC GC) is the sum of Gᵢⱼ Gₖₙ Cᵢₖ Cⱼₙ
--   Q-split         Q r = ½ H₀₀ + Σ bᵢ ξᵢ + ½ Σ Gᵢⱼ ξᵢ ξⱼ
------------------------------------------------------------------------

open import Algebra.Core using (Op₁; Op₂)
open import Relation.Binary.Core using (Rel)
open import Data.Real.Abstract.Field.Structures using (IsOrderedHeytingField)
open import Data.Real.Abstract.Lattice.Structures using (IsPseudoOrderedLattice)

module UAT.Pairs.ScalingQuadratic
  {a ℓ ℓ₂ ℓ₃} {A : Set a} {_≈_ : Rel A ℓ} {_#_ : Rel A ℓ₂} {_<_ : Rel A ℓ₃}
  {_+_ _*_ : Op₂ A} { -_ : Op₁ A} {0# 1# : A} {_⊔_ _⊓_ : Op₂ A}
  (F : IsOrderedHeytingField _≈_ _#_ _+_ _*_ -_ 0# 1# _<_)
  (L : IsPseudoOrderedLattice _≈_ _<_ _⊔_ _⊓_) where

open import Algebra.Bundles using (CommutativeRing)
open import Data.Empty using (⊥)
open import Data.Fin.Base using (Fin; zero; suc)
open import Data.Nat.Base using (ℕ; suc)
open import Level using (Level)

open IsOrderedHeytingField F hiding (zero)
open import Data.Real.Abstract.Archimedean F using (fromℕ)
open import Data.Real.Abstract.Complete F using (1/[1+_]; 1/[1+]-inverse; 0<1/[1+])
open import Data.Real.Abstract.Field.Properties F using (+-mono-≤; +-mono-≤ˡ; +-mono-≤-≤;
  *-mono-≤-nonneg; *-mono-<-pos; square-nonneg; <0⇒0<-; 0<+0<)
import Data.Real.Abstract.Solver.Ring

open import UAT.Pairs.MetricStatements F L using (total)
open import UAT.Pairs.SpreadStatements F L using (Vector; Matrix; Symmetric; Nonnegative; form; trace; _⊗_)
open import UAT.Pairs.Floor F L using (0≤+; 0≤*; total-cong; total-+; total-*ˡ; total-zero)
open import UAT.Pairs.ScalingSizes F L using (*-monoˡ; ≤-addʳ; total-*ʳ; total-swap; total-*-total;
  sum₂; sum₂-cong; sum₂-+; sum₂-*ˡ; sum₂-total)
open import UAT.Pairs.ScalingStatements F L
open import UAT.Pairs.ScalingMeans F L using (module Means)
open import UAT.Pairs.ScalingCauchy F L using (half+half; twice-half)

private
  CR : CommutativeRing a ℓ
  CR = record { isCommutativeRing = isCommutativeRing }

  ½ : A
  ½ = 1/[1+ 1 ]

  sq : A → A
  sq x = x * x

  variable
    w : Level

open Data.Real.Abstract.Solver.Ring CR using (solve; _:+_; _:*_; :-_; _:=_)

------------------------------------------------------------------------
-- Moments of the quadratic form

module Form {Ω : Set w} (E : Expectation Ω) (p : ℕ) (ξ : Ω → Fin p → A) where

  open Expectation E
  open Means E

  dot : Vector p → Ω → A
  dot c r = total p (λ i → c i * ξ r i)

  quad : Matrix p → Ω → A
  quad G r = sum₂ p (λ i j → G i j * (ξ r i * ξ r j))

  module Laws (C : Matrix p) (K₃ : Fin p → Matrix p) (K₄ : Fin p → Fin p → Matrix p)
           (moments : Moments E p ξ C K₃ K₄) where

    open Moments moments

    C-sym : Symmetric p C
    C-sym i j = trans (sym (second i j)) (trans (mean-cong (ok₂ i j) (λ r → *-comm _ _)) (second j i))

    ok-dot : ∀ c → Ok (dot c)
    ok-dot c = ok-total p (λ i → ok-* (c i) (ok₁ i))

    mean-dot : ∀ c → mean (dot c) ≈ 0#
    mean-dot c = trans (mean-total p (λ i → ok-* (c i) (ok₁ i))) (total-zero p (λ i →
      trans (mean-scaled (c i) (ok₁ i) (first i)) (zeroʳ _)))

    ok-sum₂ : (f : Fin p → Fin p → Ω → A) → (∀ i j → Ok (f i j)) → Ok (λ r → sum₂ p (λ i j → f i j r))
    ok-sum₂ f h = ok-total p (λ i → ok-total p (h i))

    mean-sum₂ : (f : Fin p → Fin p → Ω → A) → (∀ i j → Ok (f i j)) →
      mean (λ r → sum₂ p (λ i j → f i j r)) ≈ sum₂ p (λ i j → mean (f i j))
    mean-sum₂ f h = trans (mean-total p (λ i → ok-total p (h i))) (total-cong p (λ i → mean-total p (h i)))

    ok-quad : ∀ (G : Matrix p) → Ok (quad G)
    ok-quad G = ok-sum₂ (λ i j r → G i j * (ξ r i * ξ r j)) (λ i j → ok-* (G i j) (ok₂ i j))

    mean-quad : ∀ (G : Matrix p) → mean (quad G) ≈ trace p (_⊗_ p G C)
    mean-quad G = trans (mean-sum₂ (λ i j r → G i j * (ξ r i * ξ r j)) (λ i j → ok-* (G i j) (ok₂ i j)))
      (sum₂-cong p (λ i j → trans (mean-scaled (G i j) (ok₂ i j) (second i j)) (*-cong refl (C-sym i j))))

    -- products of two linear functions
    private
      prod : ∀ c d r → (dot c r * dot d r) ≈ sum₂ p (λ i j → (c i * d j) * (ξ r i * ξ r j))
      prod c d r = trans (total-*-total p p _ _) (sum₂-cong p (λ i j → four (c i) (ξ r i) (d j) (ξ r j)))
        where
        four : ∀ a b c d → ((a * b) * (c * d)) ≈ ((a * c) * (b * d))
        four = solve 4 (λ a b c d → (a :* b) :* (c :* d) := (a :* c) :* (b :* d)) refl

    ok-bilin : ∀ c d → Ok (λ r → dot c r * dot d r)
    ok-bilin c d = ok-cong (λ r → sym (prod c d r))
      (ok-sum₂ (λ i j r → (c i * d j) * (ξ r i * ξ r j)) (λ i j → ok-* _ (ok₂ i j)))

    mean-bilin : ∀ c d → mean (λ r → dot c r * dot d r) ≈ form p C c d
    mean-bilin c d = trans (mean-cong (ok-bilin c d) (prod c d))
      (trans (mean-sum₂ (λ i j r → (c i * d j) * (ξ r i * ξ r j)) (λ i j → ok-* _ (ok₂ i j)))
        (sum₂-cong p (λ i j → trans (mean-scaled _ (ok₂ i j) (second i j)) (swap (c i) (d j) (C i j)))))
      where
      swap : ∀ x y z → ((x * y) * z) ≈ ((x * z) * y)
      swap = solve 3 (λ x y z → (x :* y) :* z := (x :* z) :* y) refl

    -- a linear function times a quadratic one
    third-sum : Vector p → Matrix p → A
    third-sum b G = total p (λ i → b i * total p (λ j → total p (λ k → G j k * K₃ i j k)))

    private
      cube : ∀ (b : Vector p) (G : Matrix p) r → (dot b r * quad G r) ≈
        total p (λ i → b i * sum₂ p (λ j k → G j k * ((ξ r i * ξ r j) * ξ r k)))
      cube b G r = trans (sym (total-*ʳ p (quad G r) (λ i → b i * ξ r i))) (total-cong p (λ i →
        trans (*-assoc (b i) (ξ r i) (quad G r)) (*-cong refl (trans (sym (sum₂-*ˡ p (ξ r i) _))
          (sum₂-cong p (λ j k → move (ξ r i) (G j k) (ξ r j) (ξ r k)))))))
        where
        move : ∀ x g y z → (x * (g * (y * z))) ≈ (g * ((x * y) * z))
        move = solve 4 (λ x g y z → x :* (g :* (y :* z)) := g :* ((x :* y) :* z)) refl

      ok-inner₃ : ∀ (G : Matrix p) i → Ok (λ r → sum₂ p (λ j k → G j k * ((ξ r i * ξ r j) * ξ r k)))
      ok-inner₃ G i = ok-sum₂ (λ j k r → G j k * ((ξ r i * ξ r j) * ξ r k)) (λ j k → ok-* (G j k) (ok₃ i j k))

    ok-cube : ∀ (b : Vector p) (G : Matrix p) → Ok (λ r → dot b r * quad G r)
    ok-cube b G = ok-cong (λ r → sym (cube b G r)) (ok-total p (λ i → ok-* (b i) (ok-inner₃ G i)))

    mean-cube : ∀ (b : Vector p) (G : Matrix p) → mean (λ r → dot b r * quad G r) ≈ third-sum b G
    mean-cube b G = trans (mean-cong (ok-cube b G) (cube b G))
      (trans (mean-total p (λ i → ok-* (b i) (ok-inner₃ G i))) (total-cong p (λ i →
        mean-scaled (b i) (ok-inner₃ G i) (trans (mean-sum₂ (λ j k r → G j k * ((ξ r i * ξ r j) * ξ r k)) (λ j k → ok-* (G j k) (ok₃ i j k)))
          (sum₂-cong p (λ j k → mean-scaled (G j k) (ok₃ i j k) (third i j k)))))))

    -- two quadratic ones
    Σ₄ : (Fin p → Fin p → Fin p → Fin p → A) → A
    Σ₄ f = sum₂ p (λ i j → sum₂ p (f i j))

    private
      Σ₄-cong : ∀ {f g} → (∀ i j k n → f i j k n ≈ g i j k n) → Σ₄ f ≈ Σ₄ g
      Σ₄-cong h = sum₂-cong p (λ i j → sum₂-cong p (h i j))

      Σ₄-+ : ∀ f g → Σ₄ (λ i j k n → f i j k n + g i j k n) ≈ (Σ₄ f + Σ₄ g)
      Σ₄-+ f g = trans (sum₂-cong p (λ i j → sum₂-+ p (f i j) (g i j))) (sum₂-+ p _ _)

    fourth-sum : Matrix p → A
    fourth-sum G = total p (λ i → total p (λ j → G i j *
      total p (λ k → total p (λ n → G k n * K₄ i j k n))))

    private
      square : ∀ (G : Matrix p) r → (quad G r * quad G r) ≈
        Σ₄ (λ i j k n → (G i j * G k n) * ((ξ r i * ξ r j) * (ξ r k * ξ r n)))
      square G r = trans (sym (total-*ʳ p (quad G r) _)) (total-cong p (λ i →
        trans (sym (total-*ʳ p (quad G r) _)) (total-cong p (λ j →
          trans (sym (sum₂-*ˡ p (G i j * (ξ r i * ξ r j)) _))
            (sum₂-cong p (λ k n → four (G i j) _ (G k n) _))))))
        where
        four : ∀ a b c d → ((a * b) * (c * d)) ≈ ((a * c) * (b * d))
        four = solve 4 (λ a b c d → (a :* b) :* (c :* d) := (a :* c) :* (b :* d)) refl

      term : Matrix p → Fin p → Fin p → Fin p → Fin p → Ω → A
      term G i j k n r = (G i j * G k n) * ((ξ r i * ξ r j) * (ξ r k * ξ r n))

      ok-term : ∀ (G : Matrix p) i j k n → Ok (term G i j k n)
      ok-term G i j k n = ok-* _ (ok₄ i j k n)

      ok-Σ₂ : ∀ (G : Matrix p) i j → Ok (λ r → sum₂ p (λ k n → term G i j k n r))
      ok-Σ₂ G i j = ok-sum₂ (term G i j) (ok-term G i j)

      ok-Σ₄ : ∀ (G : Matrix p) → Ok (λ r → Σ₄ (λ i j k n → (G i j * G k n) * ((ξ r i * ξ r j) * (ξ r k * ξ r n))))
      ok-Σ₄ G = ok-sum₂ (λ i j r → sum₂ p (λ k n → term G i j k n r)) (ok-Σ₂ G)

    ok-square : ∀ (G : Matrix p) → Ok (λ r → quad G r * quad G r)
    ok-square G = ok-cong (λ r → sym (square G r)) (ok-Σ₄ G)

    S₁ : Matrix p → A
    S₁ G = Σ₄ (λ i j k n → (G i j * G k n) * (C i k * C j n))

    private
      S₂ : Matrix p → A
      S₂ G = Σ₄ (λ i j k n → (G i j * G k n) * (C i n * C j k))

      S₂≈S₁ : ∀ (G : Matrix p) → Symmetric p G → S₂ G ≈ S₁ G
      S₂≈S₁ G Gs = sum₂-cong p (λ i j → trans
        (total-swap p p (λ k n → (G i j * G k n) * (C i n * C j k)))
        (sum₂-cong p (λ k n → *-cong (*-cong refl (Gs n k)) refl)))

    trace-sum : ∀ (G : Matrix p) → Symmetric p G → trace p (_⊗_ p (_⊗_ p G C) (_⊗_ p G C)) ≈ S₁ G
    trace-sum G Gs = trans
      (sum₂-cong p (λ i j → total-*-total p p (λ k → G i k * C k j) (λ n → G j n * C n i)))
      (trans (total-cong p (λ i → total-swap p p (λ j k → total p (λ n → (G i k * C k j) * (G j n * C n i)))))
        (trans (Σ₄-cong (λ i j k n → move (G i j) (C j k) (G k n) (C-sym n i))) (S₂≈S₁ G Gs)))
      where
      move : ∀ g c h {c₁ c₂} → c₁ ≈ c₂ → ((g * c) * (h * c₁)) ≈ ((g * h) * (c₂ * c))
      move g c h {c₁} {c₂} e = trans (*-cong refl (*-cong refl e))
        (solve 4 (λ g c h d → (g :* c) :* (h :* d) := (g :* h) :* (d :* c)) refl g c h c₂)

    mean-square : ∀ (G : Matrix p) → Symmetric p G → mean (λ r → quad G r * quad G r) ≈
      ((sq (trace p (_⊗_ p G C)) + (S₁ G + S₁ G)) + fourth-sum G)
    mean-square G Gs = trans (mean-cong (ok-square G) (square G))
      (trans (trans (mean-sum₂ (λ i j r → sum₂ p (λ k n → term G i j k n r)) (ok-Σ₂ G))
          (sum₂-cong p (λ i j → trans (mean-sum₂ (term G i j) (ok-term G i j))
            (sum₂-cong p (λ k n → trans (mean-scaled _ (ok₄ i j k n) (fourth i j k n))
              (spread (G i j * G k n) _ _ _ _))))))
      (trans (Σ₄-+ _ _) (+-cong (trans (Σ₄-+ _ _) (+-cong normal (trans (Σ₄-+ _ _)
        (+-cong refl (S₂≈S₁ G Gs))))) kurt)))
      where
      spread : ∀ g x y z k → (g * ((x + (y + z)) + k)) ≈ (((g * x) + ((g * y) + (g * z))) + (g * k))
      spread = solve 5 (λ g x y z k → g :* ((x :+ (y :+ z)) :+ k) :=
        ((g :* x) :+ ((g :* y) :+ (g :* z))) :+ (g :* k)) refl
      τ : A
      τ = sum₂ p (λ i j → G i j * C i j)
      τ≈ : τ ≈ trace p (_⊗_ p G C)
      τ≈ = sum₂-cong p (λ i j → *-cong refl (C-sym i j))
      four : ∀ a b c d → ((a * b) * (c * d)) ≈ ((a * c) * (b * d))
      four = solve 4 (λ a b c d → (a :* b) :* (c :* d) := (a :* c) :* (b :* d)) refl
      normal : Σ₄ (λ i j k n → (G i j * G k n) * (C i j * C k n)) ≈ sq (trace p (_⊗_ p G C))
      normal = trans (sum₂-cong p (λ i j → trans (sum₂-cong p (λ k n → four (G i j) (G k n) (C i j) (C k n)))
          (sum₂-*ˡ p (G i j * C i j) _)))
        (trans (trans (total-cong p (λ i → total-*ʳ p τ _)) (total-*ʳ p τ _)) (*-cong τ≈ τ≈))
      kurt : Σ₄ (λ i j k n → (G i j * G k n) * K₄ i j k n) ≈ fourth-sum G
      kurt = sum₂-cong p (λ i j → trans (sum₂-cong p (λ k n → *-assoc (G i j) (G k n) (K₄ i j k n)))
        (sum₂-*ˡ p (G i j) _))

------------------------------------------------------------------------
-- Q in terms of ξ

    module _ (H : Matrix (suc p)) (Hs : Symmetric (suc p) H) where

      private
        b : Vector p
        b = mixed E p ξ H
        G : Matrix p
        G = inner E p ξ H
        h₀ : A
        h₀ = H zero zero
        x : Ω → Vector (suc p)
        x = run E p ξ

      Gs : Symmetric p G
      Gs i j = Hs (suc i) (suc j)

      τ : A
      τ = trace p (_⊗_ p G C)

      form-run : ∀ r → form (suc p) H (x r) (x r) ≈ ((h₀ + (dot b r + dot b r)) + quad G r)
      form-run r = trans (+-cong
          (+-cong (trans (*-cong (*-identityˡ h₀) refl) (*-identityʳ h₀)) row)
          (trans (total-+ p _ _) (+-cong column (sum₂-cong p (λ i j → move (ξ r i) (G i j) (ξ r j))))))
        (join h₀ (dot b r) (quad G r))
        where
        row : total p (λ j → (1# * b j) * ξ r j) ≈ dot b r
        row = total-cong p (λ j → *-cong (*-identityˡ _) refl)
        column : total p (λ i → (ξ r i * H (suc i) zero) * 1#) ≈ dot b r
        column = total-cong p (λ i → trans (*-identityʳ _) (trans (*-comm _ _) (*-cong (Hs (suc i) zero) refl)))
        move : ∀ x g y → ((x * g) * y) ≈ (g * (x * y))
        move = solve 3 (λ x g y → (x :* g) :* y := g :* (x :* y)) refl
        join : ∀ h d q → ((h + d) + (d + q)) ≈ ((h + (d + d)) + q)
        join = solve 3 (λ h d q → (h :+ d) :+ (d :+ q) := (h :+ (d :+ d)) :+ q) refl

      Q-split : ∀ r → Q E p ξ H r ≈ (((½ * h₀) + dot b r) + (½ * quad G r))
      Q-split r = trans (*-cong refl (form-run r)) (trans (spread ½ h₀ (dot b r) (quad G r))
        (+-cong (+-cong refl (twice-half (dot b r))) refl))
        where
        spread : ∀ c h d q → (c * ((h + (d + d)) + q)) ≈ (((c * h) + ((c * d) + (c * d))) + (c * q))
        spread = solve 4 (λ c h d q → c :* ((h :+ (d :+ d)) :+ q) :=
          ((c :* h) :+ ((c :* d) :+ (c :* d))) :+ (c :* q)) refl

      private
        ok-a : Ok (λ r → (½ * h₀) + dot b r)
        ok-a = ok-+ (ok-const _) (ok-dot b)
        ok-q : Ok (λ r → ½ * quad G r)
        ok-q = ok-* ½ (ok-quad G)

      ok-Q : Ok (Q E p ξ H)
      ok-Q = ok-cong (λ r → sym (Q-split r)) (ok-+ ok-a ok-q)

      mean-Q : mean (Q E p ξ H) ≈ (½ * (h₀ + τ))
      mean-Q = trans (mean-cong ok-Q Q-split) (trans (mean-sum ok-a ok-q
          (mean-sum (ok-const _) (ok-dot b) (mean-const _) (mean-dot b))
          (mean-scaled ½ (ok-quad G) (mean-quad G)))
        (trans (+-cong (+-identityʳ _) refl) (sym (distribˡ ½ h₀ τ))))

      private
        -- Q − E Q
        d₀ : Ω → A
        d₀ r = quad G r - τ
        D : Ω → A
        D r = dot b r + (½ * d₀ r)

        centred : ∀ r → (Q E p ξ H r - mean (Q E p ξ H)) ≈ D r
        centred r = trans (+-cong (Q-split r) (-‿cong (trans mean-Q (distribˡ ½ h₀ τ))))
          (cancel ½ h₀ (dot b r) (quad G r) τ)
          where
          cancel : ∀ c h d q t → ((((c * h) + d) + (c * q)) - ((c * h) + (c * t))) ≈ (d + (c * (q - t)))
          cancel = solve 5 (λ c h d q t → (((c :* h) :+ d) :+ (c :* q)) :+ (:- ((c :* h) :+ (c :* t))) :=
            d :+ (c :* (q :+ (:- t)))) refl

        ok-lin² : Ok (λ r → dot b r * dot b r)
        ok-lin² = ok-bilin b b
        ok-cross : Ok (λ r → (dot b r * quad G r) + ((- τ) * dot b r))
        ok-cross = ok-+ (ok-cube b G) (ok-* (- τ) (ok-dot b))
        ok-d² : Ok (λ r → (quad G r * quad G r) + (((- (τ + τ)) * quad G r) + (τ * τ)))
        ok-d² = ok-+ (ok-square G) (ok-+ (ok-* _ (ok-quad G)) (ok-const _))

        expanded : Ω → A
        expanded r = (dot b r * dot b r) + (((dot b r * quad G r) + ((- τ) * dot b r)) +
          ((½ * ½) * ((quad G r * quad G r) + (((- (τ + τ)) * quad G r) + (τ * τ)))))

        open-D : ∀ r → sq (D r) ≈ expanded r
        open-D r = trans (raw ½ (dot b r) (quad G r) τ) (+-cong refl (+-cong
          (trans (sym (distribʳ _ ½ ½)) (trans (*-cong half+half refl) (*-identityˡ _))) refl))
          where
          raw : ∀ c d q t → ((d + (c * (q - t))) * (d + (c * (q - t)))) ≈
            ((d * d) + (((c * ((d * q) + ((- t) * d))) + (c * ((d * q) + ((- t) * d)))) +
              ((c * c) * ((q * q) + (((- (t + t)) * q) + (t * t))))))
          raw = solve 4 (λ c d q t → (d :+ (c :* (q :+ (:- t)))) :* (d :+ (c :* (q :+ (:- t)))) :=
            (d :* d) :+ (((c :* ((d :* q) :+ ((:- t) :* d))) :+ (c :* ((d :* q) :+ ((:- t) :* d)))) :+
              ((c :* c) :* ((q :* q) :+ (((:- (t :+ t)) :* q) :+ (t :* t)))))) refl

        ok-expanded : Ok expanded
        ok-expanded = ok-+ ok-lin² (ok-+ ok-cross (ok-* _ ok-d²))

        ok-D² : Ok (λ r → sq (D r))
        ok-D² = ok-cong (λ r → sym (open-D r)) ok-expanded

        ok-Q² : Ok (λ r → sq (Q E p ξ H r))
        ok-Q² = ok-cong (λ r → sym (trans (*-cong (back r) (back r)) (square-shift (D r) m)))
          (ok-+ ok-D² (ok-+ (ok-* (m + m) (ok-+ (ok-dot b) (ok-* ½ (ok-+ (ok-quad G) (ok-const (- τ))))))
            (ok-const (m * m))))
          where
          m : A
          m = mean (Q E p ξ H)
          back : ∀ r → Q E p ξ H r ≈ (D r + m)
          back r = trans (sym (restore _ m)) (+-cong (centred r) refl)
            where
            restore : ∀ x y → ((x - y) + y) ≈ x
            restore = solve 2 (λ x y → (x :+ (:- y)) :+ y := x) refl
          square-shift : ∀ x y → ((x + y) * (x + y)) ≈ ((x * x) + (((y + y) * x) + (y * y)))
          square-shift = solve 2 (λ x y → (x :+ y) :* (x :+ y) := (x :* x) :+ (((y :+ y) :* x) :+ (y :* y))) refl

      var-Q : var (Q E p ξ H) ≈ ((normalPart E p ξ H C + third-sum b G) + (sq ½ * fourth-sum G))
      var-Q = trans (var-centred ok-Q ok-Q²)
        (trans (mean-cong (ok-centred ok-Q ok-Q²) (λ r → *-cong (centred r) (centred r)))
        (trans (mean-cong ok-D² open-D)
        (trans (mean-sum ok-lin² (ok-+ ok-cross (ok-* _ ok-d²)) (mean-bilin b b)
          (mean-sum ok-cross (ok-* _ ok-d²) cross (mean-scaled (½ * ½) ok-d² d²)))
          final)))
        where
        T : A
        T = trace p (_⊗_ p (_⊗_ p G C) (_⊗_ p G C))
        cross : mean (λ r → (dot b r * quad G r) + ((- τ) * dot b r)) ≈ third-sum b G
        cross = trans (mean-sum (ok-cube b G) (ok-* _ (ok-dot b)) (mean-cube b G)
          (trans (mean-scaled (- τ) (ok-dot b) (mean-dot b)) (zeroʳ _))) (+-identityʳ _)
        d² : mean (λ r → (quad G r * quad G r) + (((- (τ + τ)) * quad G r) + (τ * τ))) ≈
          ((T + T) + fourth-sum G)
        d² = trans (mean-sum (ok-square G) (ok-+ (ok-* _ (ok-quad G)) (ok-const _)) (mean-square G Gs)
            (mean-sum (ok-* _ (ok-quad G)) (ok-const _) (mean-scaled _ (ok-quad G) (mean-quad G))
              (mean-const _)))
          (trans (cancel τ (S₁ G) (fourth-sum G)) (+-cong (+-cong (sym (trace-sum G Gs)) (sym (trace-sum G Gs))) refl))
          where
          cancel : ∀ t s k → ((((t * t) + (s + s)) + k) + (((- (t + t)) * t) + (t * t))) ≈ ((s + s) + k)
          cancel = solve 3 (λ t s k → (((t :* t) :+ (s :+ s)) :+ k) :+ (((:- (t :+ t)) :* t) :+ (t :* t)) :=
            (s :+ s) :+ k) refl
        final : (form p C b b + (third-sum b G + ((½ * ½) * ((T + T) + fourth-sum G)))) ≈
          ((((½ * T) + form p C b b) + third-sum b G) + ((½ * ½) * fourth-sum G))
        final = trans (+-cong refl (+-cong refl (trans (spread ½ T (fourth-sum G)) (+-cong
            (trans (*-cong half+half refl) (*-identityˡ _)) refl))))
          (reorder (form p C b b) (third-sum b G) (½ * T) ((½ * ½) * fourth-sum G))
          where
          spread : ∀ c t k → ((c * c) * ((t + t) + k)) ≈ (((c + c) * (c * t)) + ((c * c) * k))
          spread = solve 3 (λ c t k → (c :* c) :* ((t :+ t) :+ k) := ((c :+ c) :* (c :* t)) :+ ((c :* c) :* k)) refl
          reorder : ∀ f s t k → (f + (s + (t + k))) ≈ (((t + f) + s) + k)
          reorder = solve 4 (λ f s t k → f :+ (s :+ (t :+ k)) := ((t :+ f) :+ s) :+ k) refl

------------------------------------------------------------------------
-- The statements

module _ {Ω : Set w} (E : Expectation Ω) (p : ℕ) (ξ : Ω → Fin p → A) where

  mean-law : MeanLaw E p ξ
  mean-law C K₃ K₄ m H Hs = Form.Laws.mean-Q E p ξ C K₃ K₄ m H Hs

  variance-law : VarianceLaw E p ξ
  variance-law C K₃ K₄ m H Hs = Form.Laws.var-Q E p ξ C K₃ K₄ m H Hs
