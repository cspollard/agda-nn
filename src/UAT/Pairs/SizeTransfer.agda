{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- An embedder trained at size m and used at size N: the proofs of
-- RiskLeast, SizeTransfer, Shrink, SameSize, NoPrior, MismatchPrior and
-- NoMismatch of UAT.Pairs.SizeTransferStatements.
--
-- Everything is stationarity of the maximisers (SizeTransferForms): if
-- z_m is where the variance vm is attained, then c·z = B_m z_m z for
-- every z.  So the estimate λ S z_m (λ N = m) has the risk
-- N λ² ‖S z_m‖² + P z_m z_m at N, attained at z_m (`reused`), and
--
--   uN ≤ t,   the risk of λ Ŝ p, for p the maximiser of the pool at m
--   t − vN = ‖λ Ŝ p − S z_N, p − z_N‖²
--   w − vN = ‖λ S z_m − S z_N, z_m − z_N‖²
--   um − vm = ‖Ŝ p − S z_m, p − z_m‖²  (norm at m)
--
-- with ‖f, h‖² = N ‖f‖² + P h h.  The first difference is the sum of the
-- second and of (λ Ŝ p − λ S z_m, p − z_m), whose norm at N is at most
-- um − vm as λ ≤ 1, so Young's inequality gives SizeTransfer.  The
-- residual S − Ŝ is orthogonal to what is linear in φ, which is why Ŝ
-- may be read as S in the cross terms.
------------------------------------------------------------------------

open import Algebra.Core using (Op₁; Op₂)
open import Relation.Binary.Core using (Rel)
open import Data.Real.Abstract.Field.Structures using (IsOrderedHeytingField)
open import Data.Real.Abstract.Lattice.Structures using (IsPseudoOrderedLattice)

module UAT.Pairs.SizeTransfer
  {a ℓ ℓ₂ ℓ₃} {A : Set a} {_≈_ : Rel A ℓ} {_#_ : Rel A ℓ₂} {_<_ : Rel A ℓ₃}
  {_+_ _*_ : Op₂ A} { -_ : Op₁ A} {0# 1# : A} {_⊔_ _⊓_ : Op₂ A}
  (F : IsOrderedHeytingField _≈_ _#_ _+_ _*_ -_ 0# 1# _<_)
  (L : IsPseudoOrderedLattice _≈_ _<_ _⊔_ _⊓_) where

open import Algebra.Bundles using (CommutativeRing)
open import Data.Fin.Base using (Fin)
open import Data.Nat.Base using (ℕ)
open import Data.Product.Base using (Σ-syntax; _×_; _,_; proj₁; proj₂)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)

open IsOrderedHeytingField F hiding (zero)
open import Data.Real.Abstract.Archimedean F using (fromℕ; 0≤fromℕ)
open import Data.Real.Abstract.Field.Properties F using (+-mono-≤ˡ; +-mono-≤-≤; *-mono-≤-nonneg)
import Data.Real.Abstract.Solver.Ring

open import UAT.Pairs.MetricStatements F L using (total)
open import UAT.Pairs.SpreadStatements F L using (Law; form)
open import UAT.Pairs.FloorStatements F L
open import UAT.Pairs.Floor F L
open import UAT.Pairs.FloorVariance F L using (sharper; after-scale; cross-ab)
open import UAT.Pairs.SizeTransferStatements F L
open import UAT.Pairs.SizeTransferForms F L

private
  CR : CommutativeRing a ℓ
  CR = record { isCommutativeRing = isCommutativeRing }

open Data.Real.Abstract.Solver.Ring CR using (solve; con; _:+_; _:*_; :-_; _:=_)

*-monoˡ : ∀ {x y c} → 0# ≤ c → x ≤ y → (c * x) ≤ (c * y)
*-monoˡ {x} {y} {c} 0≤c h = ≤-respˡ-≈ (*-comm x c) (≤-respʳ-≈ (*-comm y c) (*-mono-≤-nonneg 0≤c h))

module Setting {R : ℕ} (law : Law R) (k n : ℕ) {l : ℕ} (φ : Fin l → Fin R → A) (M : Model law k n φ) where

  open Law law using (mean)
  open Model M
  module Full = Forms law k n Pθ Pψ symθ symψ posθ posψ T U
  module Pool = Forms law k n Pθ Pψ symθ symψ posθ posψ T̂ Û
  open Full using (D; comb; combᶠ; dot; P; E; S; B; sub; _⊖_) public

  Ŝ : D → Fin R → A
  Ŝ = Pool.S

  -- a function linear in φ does not see the residual
  linear-score : ∀ g → Linear law φ g → ∀ z → inner law g (S z) ≈ inner law g (Ŝ z)
  linear-score g lin z = trans (mean-cong law (λ r →
      solve 3 (λ g s h → g :* s := g :* h :+ g :* (s :+ (:- h))) refl (g r) (S z r) (Ŝ z r)))
    (trans (mean-+ law _ _) (trans (+-cong refl (linear⊥orth law φ {f = g} {e = λ r → S z r - Ŝ z r} lin orth))
      (+-identityʳ _)))
    where
    x = proj₁ z
    y = proj₂ z
    orth : Orth law φ (λ r → S z r - Ŝ z r)
    orth = orth-resp law φ {e = λ r → (along law x T r - along law x T̂ r) + (along law y U r - along law y Û r)}
      (λ r → solve 4 (λ a b c d → (a :+ b) :+ (:- (c :+ d)) := (a :+ (:- c)) :+ (b :+ (:- d))) refl
        (along law x T r) (along law y U r) (along law x T̂ r) (along law y Û r))
      (orth-+ law φ {e = λ r → along law x T r - along law x T̂ r} {e′ = λ r → along law y U r - along law y Û r}
        (residual-orth law φ fitT x) (residual-orth law φ fitU y))

  linear-Ŝ : ∀ z → Linear law φ (Ŝ z)
  linear-Ŝ z = linear-+ law φ {f = along law (proj₁ z) T̂} {g = along law (proj₂ z) Û}
    (fit-linear law φ fitT (proj₁ z)) (fit-linear law φ fitU (proj₂ z))

  ----------------------------------------------------------------------
  -- Risks

  energy-scaled : ∀ c f → energy law (λ r → c * f r) ≈ ((c * c) * energy law f)
  energy-scaled c f = trans (mean-cong law (λ r → solve 2 (λ c y → (c :* y) :* (c :* y) := (c :* c) :* (y :* y))
    refl c (f r))) (mean-*ˡ law (c * c) (λ r → f r * f r))

  -- N ‖λ f‖² = λ (m ‖f‖²)
  scaled-size : ∀ m N λ′ → Share m N λ′ → ∀ f →
    (fromℕ N * energy law (λ r → λ′ * f r)) ≈ (λ′ * (fromℕ m * energy law f))
  scaled-size m N λ′ sh f = trans (*-cong refl (energy-scaled λ′ f))
    (trans (solve 3 (λ N s e → N :* ((s :* s) :* e) := s :* ((s :* N) :* e)) refl (fromℕ N) λ′ (energy law f))
      (*-cong refl (*-cong (Share.λN sh) refl)))

  P-peak : ∀ z₀ z → ((P z₀ z + P z₀ z) - P z z) ≤ P z₀ z₀
  P-peak z₀ z = ≤-respʳ-≈ (drop z₀ z₀) (≤-respˡ-≈ (+-cong (+-cong (drop z₀ z) (drop z₀ z)) (-‿cong (drop z z)))
    (Full.peak 0 (λ _ → 0#) z₀ (λ _ → 0#) z))
    where
    drop : ∀ z w → E 0 (λ _ → 0#) z (λ _ → 0#) w ≈ P z w
    drop z w = trans (+-cong (zeroˡ _) refl) (+-identityˡ _)

  riskValue : ℕ → (Fin k → A) → (Fin R → A) → D → A
  riskValue N c g z = (fromℕ N * energy law g) +
    (((dot c z - (fromℕ N * inner law g (S z))) + (dot c z - (fromℕ N * inner law g (S z)))) - P z z)

  -- the risk exists whenever N ⟨g , S z⟩ is c·z up to a prior term
  risk-exists : ∀ N c g z₀ → (∀ z → (fromℕ N * inner law g (S z)) ≈ (dot c z - P z₀ z)) →
    Risk law k n φ M N c g ((fromℕ N * energy law g) + P z₀ z₀)
  risk-exists N c g z₀ h =
    (λ x y → ≤-respˡ-≈ (sym (eq (x , y))) (+-mono-≤ˡ _ (P-peak z₀ (x , y)))) ,
    proj₁ z₀ , proj₂ z₀ , trans (eq z₀) (+-cong refl (solve 1 (λ p → (p :+ p) :+ (:- p) := p) refl (P z₀ z₀)))
    where
    left : ∀ z → (dot c z - (fromℕ N * inner law g (S z))) ≈ P z₀ z
    left z = trans (+-cong refl (-‿cong (h z)))
      (solve 2 (λ d p → d :+ (:- (d :+ (:- p))) := p) refl (dot c z) (P z₀ z))
    eq : ∀ z → riskValue N c g z ≈ ((fromℕ N * energy law g) + ((P z₀ z + P z₀ z) - P z z))
    eq z = +-cong refl (+-cong (+-cong (left z) (left z)) refl)

  risk-unique : ∀ N c g ρ ρ′ → Risk law k n φ M N c g ρ → Risk law k n φ M N c g ρ′ → ρ ≈ ρ′
  risk-unique N c g ρ ρ′ (b , x , y , at) (b′ , x′ , y′ , at′) =
    ≤-antisym′ (≤-respˡ-≈ at (b′ x y)) (≤-respˡ-≈ at′ (b x′ y′))

  risk-resp : ∀ N c g {ρ ρ′} → ρ ≈ ρ′ → Risk law k n φ M N c g ρ → Risk law k n φ M N c g ρ′
  risk-resp N c g e (bound , x , y , at) = (λ x′ y′ → ≤-respʳ-≈ e (bound x′ y′)) , x , y , trans at e

  -- the value of a variance with any score Sˣ that g cannot tell from S is below the risk of g
  risk-bound : ∀ N c g ρ → Risk law k n φ M N c g ρ → (Sˣ : D → Fin R → A) →
    (∀ z → inner law g (S z) ≈ inner law g (Sˣ z)) → ∀ z →
    ((dot c z + dot c z) - (P z z + (fromℕ N * energy law (Sˣ z)))) ≤ ρ
  risk-bound N c g ρ (bound , _) Sˣ h z = ≤-trans le (bound (proj₁ z) (proj₂ z))
    where
    f G H J d p X : A
    f = fromℕ N
    G = energy law g
    H = energy law (Sˣ z)
    J = inner law g (Sˣ z)
    d = dot c z
    p = P z z
    X = energy law (λ r → g r - Sˣ z r)
    square : (X + (J + J)) ≈ (G + H)
    square = sym (trans (sym (mean-+ law _ _)) (trans (mean-cong law (λ r →
        solve 2 (λ g s → g :* g :+ s :* s := (g :+ (:- s)) :* (g :+ (:- s)) :+ (g :* s :+ g :* s)) refl
          (g r) (Sˣ z r)))
      (trans (mean-+ law _ _) (+-cong refl (mean-+ law _ _)))))
    value≈ : ((f * G) + (((d - (f * J)) + (d - (f * J))) - p)) ≈ riskValue N c g z
    value≈ = +-cong refl (+-cong (+-cong (+-cong refl (-‿cong (*-cong refl (sym (h z)))))
      (+-cong refl (-‿cong (*-cong refl (sym (h z)))))) refl)
    le : ((d + d) - (p + (f * H))) ≤ riskValue N c g z
    le = ≤-respʳ-≈ value≈ (≤-by (0≤* (0≤fromℕ N) (energy-nonneg law (λ r → g r - Sˣ z r)))
      (trans (solve 6 (λ d p f H J X → ((d :+ d) :+ (:- (p :+ f :* H))) :+ f :* X
              := ((d :+ d) :+ (:- p)) :+ ((f :* (X :+ (J :+ J)) :+ (:- (f :* H))) :+ (:- (f :* (J :+ J)))))
            refl d p f H J X)
        (trans (+-cong refl (+-cong (+-cong (*-cong refl square) refl) refl))
          (solve 6 (λ d p f G H J → ((d :+ d) :+ (:- p)) :+ ((f :* (G :+ H) :+ (:- (f :* H))) :+ (:- (f :* (J :+ J))))
              := f :* G :+ (((d :+ (:- (f :* J))) :+ (d :+ (:- (f :* J)))) :+ (:- p)))
            refl d p f G H J))))

  least-full : ∀ N c g ρ → Risk law k n φ M N c g ρ → ∀ v → Variance law k n (full N) c v → v ≤ ρ
  least-full N c g ρ risk v (_ , x , y , at) =
    ≤-respˡ-≈ at (risk-bound N c g ρ risk S (λ _ → refl) (x , y))

  least-pooled : ∀ N c g ρ → Risk law k n φ M N c g ρ → ∀ w → (∀ r → g r ≈ along law w φ r) →
    ∀ u → Variance law k n (pooled N) c u → u ≤ ρ
  least-pooled N c g ρ risk w lin u (_ , x , y , at) =
    ≤-respˡ-≈ at (risk-bound N c g ρ risk Ŝ (linear-score g (w , lin)) (x , y))

  module Sizes (m N : ℕ) (λ′ : A) (sh : Share m N λ′) (c : Fin k → A) where

    -- N ⟨λ f , S z⟩ = m ⟨f , S z⟩
    size-cross : ∀ f z → (fromℕ N * inner law (λ r → λ′ * f r) (S z)) ≈ (fromℕ m * inner law f (S z))
    size-cross f z = trans (*-cong refl (trans (mean-cong law (λ r → *-assoc λ′ (f r) (S z r))) (mean-*ˡ law λ′ _)))
      (trans (sym (*-assoc _ _ _)) (*-cong (trans (*-comm _ _) (Share.λN sh)) refl))

    reused : ∀ f z₀ → (∀ z → dot c z ≈ ((fromℕ m * inner law f (S z)) + P z₀ z)) →
      Risk law k n φ M N c (λ r → λ′ * f r) ((λ′ * (fromℕ m * energy law f)) + P z₀ z₀)
    reused f z₀ h = risk-resp N c (λ r → λ′ * f r) (+-cong (scaled-size m N λ′ sh f) refl)
      (risk-exists N c (λ r → λ′ * f r) z₀ (λ z → trans (size-cross f z)
        (trans (solve 2 (λ a p → a := (a :+ p) :+ (:- p)) refl _ (P z₀ z)) (+-cong (sym (h z)) refl))))

  ----------------------------------------------------------------------
  -- the maximiser of a variance of the data, and the risk of its estimate

  module At (m : ℕ) (c : Fin k → A) (vm : A) (var : Variance law k n (full m) c vm) where

    open Full.Stationary m c vm var public

  reused-value : ∀ m N λ′ → Share m N λ′ → ∀ c vm (var : Variance law k n (full m) c vm) →
    let z = At.point m c vm var in
    Risk law k n φ M N c (λ r → λ′ * S z r) ((λ′ * (fromℕ m * energy law (S z))) + P z z)
  reused-value m N λ′ sh c vm var = Sizes.reused m N λ′ sh c (S (At.point m c vm var)) (At.point m c vm var)
    (At.lin m c vm var)

  reused-is : ∀ m N λ′ → Share m N λ′ → ∀ c vm (var : Variance law k n (full m) c vm) w →
    Reused law k n φ M λ′ m c vm var N w → let z = At.point m c vm var in
    w ≈ ((λ′ * (fromℕ m * energy law (S z))) + P z z)
  reused-is m N λ′ sh c vm var w risk = risk-unique N c _ _ _ risk (reused-value m N λ′ sh c vm var)

  reused-exists : ∀ m N λ′ → Share m N λ′ → ∀ c vm (var : Variance law k n (full m) c vm) →
    Σ[ w ∈ A ] Reused law k n φ M λ′ m c vm var N w
  reused-exists m N λ′ sh c vm var = _ , reused-value m N λ′ sh c vm var

------------------------------------------------------------------------
-- The statements

module _ {R : ℕ} (law : Law R) (k n : ℕ) {l : ℕ} (φ : Fin l → Fin R → A) (M : Model law k n φ) where

  open Law law using (mean)
  open Model M
  open Setting law k n φ M

  risk-least : RiskLeast law k n φ M
  risk-least N c g ρ risk = least-full N c g ρ risk , least-pooled N c g ρ risk

  size-transfer : SizeTransfer law k n φ M
  size-transfer m N λ′ sh c vm um vN uN w var varp varN varpN re s s′ 0≤s 0≤s′ ss′ =
    ≤-trans uN≤t (≤-respˡ-≈ (solve 2 (λ v t → v :+ (t :+ (:- v)) := t) refl vN t) (+-mono-≤ˡ vN bound))
    where
    module Z = At m c vm var
    module W = At N c vN varN
    module Q = Pool.Stationary m c um varp
    module Sz = Sizes m N λ′ sh c
    zm zN p : D
    zm = Z.point
    zN = W.point
    p = Q.point
    f₁ f₂ f₃ : Fin R → A
    f₁ r = λ′ * Ŝ p r
    f₂ r = λ′ * S zm r
    f₃ = S zN
    t : A
    t = (λ′ * (fromℕ m * energy law (Ŝ p))) + P p p

    -- the pool's maximiser also gives c·z with the score of the data
    pool-lin : ∀ z → dot c z ≈ ((fromℕ m * inner law (Ŝ p) (S z)) + P p z)
    pool-lin z = trans (Q.lin z) (+-cong (*-cong refl (sym (linear-score (Ŝ p) (linear-Ŝ p) z))) refl)

    uN≤t : uN ≤ t
    uN≤t = let w′ , h = linear-* law φ λ′ {f = Ŝ p} (linear-Ŝ p) in
      least-pooled N c f₁ t (Sz.reused (Ŝ p) p pool-lin) w′ h uN varpN

    n₁ : E N f₁ p f₁ p ≈ t
    n₁ = +-cong (scaled-size m N λ′ sh (Ŝ p)) refl
    n₂ : E N f₂ zm f₂ zm ≈ w
    n₂ = trans (+-cong (scaled-size m N λ′ sh (S zm)) refl) (sym (reused-is m N λ′ sh c vm var w re))
    n₃ : E N f₃ zN f₃ zN ≈ vN
    n₃ = sym W.val
    c₃ : dot c zN ≈ vN
    c₃ = trans (W.lin zN) (sym W.val)
    c₁₃ : E N f₁ p f₃ zN ≈ vN
    c₁₃ = trans (+-cong (Sz.size-cross (Ŝ p) zN) refl) (trans (sym (pool-lin zN)) c₃)
    c₂₃ : E N f₂ zm f₃ zN ≈ vN
    c₂₃ = trans (+-cong (Sz.size-cross (S zm) zN) refl) (trans (sym (Z.lin zN)) c₃)

    whole : E N (sub f₁ f₃) (p ⊖ zN) (sub f₁ f₃) (p ⊖ zN) ≈ (t - vN)
    whole = Full.sub-norm N f₁ p f₃ zN n₁ n₃ c₁₃
    second : E N (sub f₂ f₃) (zm ⊖ zN) (sub f₂ f₃) (zm ⊖ zN) ≈ (w - vN)
    second = Full.sub-norm N f₂ zm f₃ zN n₂ n₃ c₂₃

    d : Fin R → A
    d = sub (Ŝ p) (S zm)
    loss : E m d (p ⊖ zm) d (p ⊖ zm) ≈ (um - vm)
    loss = Full.sub-norm m (Ŝ p) p (S zm) zm (sym Q.val) (sym Z.val)
      (trans (sym (pool-lin zm)) (trans (Z.lin zm) (sym Z.val)))

    first : E N (sub f₁ f₂) (p ⊖ zm) (sub f₁ f₂) (p ⊖ zm) ≤ (um - vm)
    first = ≤-respʳ-≈ loss (≤-respˡ-≈ (sym (+-cong size refl)) (+-mono-≤-≤ le ≤-refl))
      where
      e : A
      e = fromℕ m * energy law d
      size : (fromℕ N * energy law (sub f₁ f₂)) ≈ (λ′ * e)
      size = trans (*-cong refl (energy-cong law (λ r →
          solve 5 (λ o o′ l a b → o :* (l :* a) :+ o′ :* (l :* b) := l :* (o :* a :+ o′ :* b)) refl
            1# (- 1#) λ′ (Ŝ p r) (S zm r))))
        (scaled-size m N λ′ sh d)
      le : (λ′ * e) ≤ e
      le = ≤-respʳ-≈ (*-identityˡ e) (≤-respˡ-≈ (*-comm e λ′) (≤-respʳ-≈ (*-comm e 1#)
        (*-monoˡ (0≤* (0≤fromℕ m) (energy-nonneg law d)) (Share.λ≤1 sh))))

    0≤1+ : ∀ {x} → 0# ≤ x → 0# ≤ (1# + x)
    0≤1+ h = 0≤+ (<⇒≤ 0<1) h

    bound : (t - vN) ≤ (((1# + s) * (w - vN)) + ((1# + s′) * (um - vm)))
    bound = ≤-respˡ-≈ whole (≤-trans (Full.triangle N f₁ p f₂ zm f₃ zN s s′ 0≤s′ ss′)
      (+-mono-≤-≤ (≤-reflexive (*-cong refl second)) (*-monoˡ (0≤1+ 0≤s′) first)))

  shrink : Shrink law k n φ M
  shrink m N λ′ sh c vm vN var@(_ , x , y , at) varN =
    ≤-respˡ-≈ (*-cong refl at) (sharper law k n (full N) c vN λ′ (full m x y) x y (Share.0≤λ sh) le
      (after-scale law k n Pθ Pψ T U N λ′ x y) varN)
    where
    p e : A
    p = P (x , y) (x , y)
    e = energy law (S (x , y))
    le : (λ′ * full N x y) ≤ full m x y
    le = ≤-respˡ-≈ (sym (trans (distribˡ λ′ p (fromℕ N * e))
        (+-cong refl (trans (sym (*-assoc _ _ _)) (*-cong (Share.λN sh) refl)))))
      (+-mono-≤-≤ (≤-respʳ-≈ (*-identityˡ p) (≤-respˡ-≈ (*-comm p λ′) (≤-respʳ-≈ (*-comm p 1#)
        (*-monoˡ (Full.0≤P (x , y)) (Share.λ≤1 sh))))) ≤-refl)

  mismatch-prior : MismatchPrior law k n φ M
  mismatch-prior m N λ′ sh c vm vN w var varN re = ≤-by (0≤- (shrink m N λ′ sh c vm vN var varN)) eq
    where
    zm : D
    zm = At.point m c vm var
    p e : A
    p = P zm zm
    e = fromℕ m * energy law (S zm)
    eq : ((w - vN) + (vN - (λ′ * vm))) ≈ ((1# - λ′) * p)
    eq = trans (+-cong (+-cong (reused-is m N λ′ sh c vm var w re) refl)
                       (+-cong refl (-‿cong (*-cong refl (At.val m c vm var)))))
      (trans (solve 4 (λ l e p v → ((l :* e :+ p) :+ (:- v)) :+ (v :+ (:- (l :* (e :+ p))))
              := p :+ (:- (l :* p))) refl λ′ e p vN)
        (sym (trans (distribʳ p 1# (- λ′)) (+-cong (*-identityˡ p) (sym (-‿distribˡ-* λ′ p))))))
      where
      open import Algebra.Properties.Ring (CommutativeRing.ring CR) using (-‿distribˡ-*)

  same-size : SameSize law k n φ M
  same-size N c v w var re = trans (reused-is N N 1# sh c v var w re)
    (trans (+-cong (*-identityˡ _) refl) (sym (At.val N c v var)))
    where
    sh : Share N N 1#
    sh = record { 0≤λ = <⇒≤ 0<1 ; λ≤1 = ≤-refl ; λN = *-identityˡ _ }

  no-prior : NoPrior law k n φ M
  no-prior m N λ′ sh c vm vN w var varN re spent≈0 = ≤-antisym′ w≤v v≤w
    where
    v≤w : vN ≤ w
    v≤w = proj₁ (risk-least N c _ w re) vN varN
    w-v≤0 : (w - vN) ≤ 0#
    w-v≤0 = ≤-respʳ-≈ (trans (*-cong refl spent≈0) (zeroʳ _)) (mismatch-prior m N λ′ sh c vm vN w var varN re)
    w≤v : w ≤ vN
    w≤v = ≤-respˡ-≈ (trans (+-assoc _ _ _) (trans (+-cong refl (-‿inverseˡ vN)) (+-identityʳ w)))
      (≤-respʳ-≈ (+-identityˡ vN) (+-mono-≤ vN w-v≤0))
      where
      open import Data.Real.Abstract.Field.Properties F using (+-mono-≤)

  form-flat : ∀ p (H : Fin p → Fin p → A) → (∀ i j → H i j ≈ 0#) → ∀ x y → form p H x y ≈ 0#
  form-flat p H h x y = total-zero p (λ i → total-zero p (λ j →
    trans (*-cong (trans (*-cong refl (h i j)) (zeroʳ _)) refl) (zeroˡ _)))

  -- with no mismatch the best estimate at m makes no use of the prior
  no-spent : Flatθ law k n φ M → Flatψ law k n φ M ⊎ Uncorrelated → ∀ m c vm
    (var : Variance law k n (full m) c vm) → spent law k n φ M m c vm var ≈ 0#
  no-spent flatθ (inj₁ flatψ) m c vm var =
    trans (+-cong (form-flat k Pθ flatθ _ _) (form-flat n Pψ flatψ _ _)) (+-identityˡ 0#)
  no-spent flatθ (inj₂ unc) m c vm var = ≤-antisym′
    (≤-respʳ-≈ sum≈0 (≤-by (0≤* (0≤fromℕ m) (energy-nonneg law Sy)) refl))
    (Full.0≤P zm)
    where
    zm h : D
    zm = At.point m c vm var
    h = (λ _ → 0#) , proj₂ zm
    Sx Sy : Fin R → A
    Sx = along law (proj₁ zm) T
    Sy = along law (proj₂ zm) U
    S-h : ∀ r → S h r ≈ Sy r
    S-h r = trans (+-cong (total-zero k (λ i → zeroˡ _)) refl) (+-identityˡ _)
    cross : inner law (S zm) (S h) ≈ energy law Sy
    cross = trans (mean-cong law (λ r → trans (*-cong refl (S-h r)) (distribʳ (Sy r) (Sx r) (Sy r))))
      (trans (mean-+ law _ _) (trans (+-cong (cross-ab law k n φ M unc (proj₁ zm) (proj₂ zm)) refl) (+-identityˡ _)))
    P-h : P zm h ≈ P zm zm
    P-h = +-cong (trans (form-flat k Pθ flatθ (proj₁ zm) (λ _ → 0#)) (sym (form-flat k Pθ flatθ _ _))) refl
    zero-c : dot c h ≈ 0#
    zero-c = total-zero k (λ i → zeroʳ _)
    sum≈0 : (P zm zm + (fromℕ m * energy law Sy)) ≈ 0#
    sum≈0 = trans (+-comm _ _) (trans (sym (+-cong (*-cong refl cross) P-h))
      (trans (sym (At.lin m c vm var h)) zero-c))

  no-mismatch : NoMismatch law k n φ M
  no-mismatch flatθ other m N λ′ sh c vm vN w var varN re =
    no-prior m N λ′ sh c vm vN w var varN re (no-spent flatθ other m c vm var)
