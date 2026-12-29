{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- The misfit in the bounds over runs: the proofs of Young, MisfitLimit
-- and FourErrors of UAT.Pairs.MisfitStatements.
--
--   young         S ≥ 0, so form S (t a − b) (t a − b) ≥ 0; applied to the
--                 bias and to the centred error at each truth
--   misfit-limit  J ≥ 0, so the spread is at most the mean square
--   four-errors   Best, Young, ReuseFair and Growth for each run, then
--                 the mean over runs
------------------------------------------------------------------------

open import Algebra.Core using (Op₁; Op₂)
open import Relation.Binary.Core using (Rel)
open import Data.Real.Abstract.Field.Structures using (IsOrderedHeytingField)
open import Data.Real.Abstract.Lattice.Structures using (IsPseudoOrderedLattice)

module UAT.Pairs.MisfitRuns
  {a ℓ ℓ₂ ℓ₃} {A : Set a} {_≈_ : Rel A ℓ} {_#_ : Rel A ℓ₂} {_<_ : Rel A ℓ₃}
  {_+_ _*_ : Op₂ A} { -_ : Op₁ A} {0# 1# : A} {_⊔_ _⊓_ : Op₂ A}
  (F : IsOrderedHeytingField _≈_ _#_ _+_ _*_ -_ 0# 1# _<_)
  (L : IsPseudoOrderedLattice _≈_ _<_ _⊔_ _⊓_) where

open import Algebra.Bundles using (CommutativeRing)
open import Data.Nat.Base using (ℕ; suc) renaming (_+_ to _+ℕ_)
open import Data.Product.Base using (_,_; proj₁; proj₂)
open import Level using (Level)

open IsOrderedHeytingField F hiding (zero)
open import Data.Real.Abstract.Archimedean F using (fromℕ; 0≤fromℕ; 0<fromℕ-suc)
open import Data.Real.Abstract.Complete F using (1/[1+_])
open import Data.Real.Abstract.Field.Properties F using (+-mono-≤-≤; 0≤+0<; 0<*0<)
import Data.Real.Abstract.Solver.Ring

open import UAT.Pairs.MetricStatements F L using (total)
open import UAT.Pairs.SpreadStatements F L
  using (Vector; Matrix; Inverse; form)
open import UAT.Pairs.ScalingStatements F L using (Expectation)
open import UAT.Pairs.ScalingMeans F L using (module Means)
open import UAT.Pairs.Floor F L using (0≤*; -1*; total-cong)
open import UAT.Pairs.ScalingSizes F L using (*-monoˡ)
open import UAT.Pairs.ScalingCauchy F L using (0≤½)
open import UAT.Pairs.GaussianForms F L
  using (cancel-≤; form-cong; form-+ˡ; form-+ʳ; form-*ˡ; form-*ʳ; inverse-≥0)
open import UAT.Pairs.GaussianStatements F L
  using (Usable; loss; Error; bias; Informed; dot)
open import UAT.Pairs.GaussianSizes F L using (module At; module Over; growth; reuse-fair; module Sized)
open import UAT.Pairs.MisfitStatements F L using (Young; MisfitLimit; FourErrors; _⊞_; Misfit)

private
  CR : CommutativeRing a ℓ
  CR = record { isCommutativeRing = isCommutativeRing }

  ½ : A
  ½ = 1/[1+ 1 ]

  variable
    w w₂ w₃ w₄ : Level

open Data.Real.Abstract.Solver.Ring CR using (solve; _:+_; _:*_; :-_; _:=_)

------------------------------------------------------------------------
-- Ring and order steps

private
  split-off : ∀ x y → x ≈ (y + (x - y))
  split-off = solve 2 (λ x y → x := y :+ (x :+ (:- y))) refl

  -- k y ≤ k′ z and k c ≈ k′, with k > 0
  price : ∀ {k k′ c y z} → 0# < k → (k * c) ≈ k′ → (k * y) ≤ (k′ * z) → y ≤ (c * z)
  price 0<k kc h = cancel-≤ 0<k (≤-respʳ-≈ (trans (*-cong (sym kc) refl) (*-assoc _ _ _)) h)

  young-id : ∀ p q r u s t →
    (((p + q) + (r + u)) + (s * (((t * (t * p)) + (- (t * q))) + ((- (t * r)) + u)))) ≈
    (((p + (((s * t) * t) * p)) + (u + (s * u))) + ((q + r) + (- ((s * t) * (q + r)))))
  young-id = solve 6 (λ p q r u s t →
    ((p :+ q) :+ (r :+ u)) :+ (s :* (((t :* (t :* p)) :+ (:- (t :* q))) :+ ((:- (t :* r)) :+ u))) :=
    ((p :+ (((s :* t) :* t) :* p)) :+ (u :+ (s :* u))) :+ ((q :+ r) :+ (:- ((s :* t) :* (q :+ r))))) refl

  negneg : ∀ u → (- (- u)) ≈ u
  negneg = solve 1 (λ u → :- (:- u) := u) refl

  front : ∀ t m q → (t * (m * q)) ≈ (m * (t * q))
  front = solve 3 (λ t m q → t :* (m :* q) := m :* (t :* q)) refl

  lin : ∀ N M α β p p′ q q′ → ((N * ((α * p) + (β * q))) + (M * ((α * p′) + (β * q′)))) ≈
    ((α * ((N * p) + (M * p′))) + (β * ((N * q) + (M * q′))))
  lin = solve 8 (λ N M α β p p′ q q′ →
    (N :* ((α :* p) :+ (β :* q))) :+ (M :* ((α :* p′) :+ (β :* q′))) :=
    (α :* ((N :* p) :+ (M :* p′))) :+ (β :* ((N :* q) :+ (M :* q′)))) refl

  halve : ∀ h α β x y → (h * ((α * x) + (β * y))) ≈ ((α * (h * x)) + (β * (h * y)))
  halve = solve 5 (λ h α β x y → h :* ((α :* x) :+ (β :* y)) := (α :* (h :* x)) :+ (β :* (h :* y))) refl

  gather : ∀ n κ b e → ((n * (κ * b)) + (κ * e)) ≈ (κ * ((n * b) + e))
  gather = solve 4 (λ n κ b e → (n :* (κ :* b)) :+ (κ :* e) := κ :* ((n :* b) :+ e)) refl

  centre-sum : ∀ x y p q → ((x + y) + (- (p + q))) ≈ ((x + (- p)) + (y + (- q)))
  centre-sum = solve 4 (λ x y p q → (x :+ y) :+ (:- (p :+ q)) := (x :+ (:- p)) :+ (y :+ (:- q))) refl

  -- Young for a form that is nonnegative
  form-young : ∀ k (S : Matrix k) → (∀ d → 0# ≤ form k S d d) → ∀ a b s t → 0# ≤ s → (s * t) ≈ 1# →
    form k S (λ i → a i + b i) (λ i → a i + b i) ≤
      (((1# + t) * form k S a a) + ((1# + s) * form k S b b))
  form-young k S pos a b s t 0≤s st =
    ≤-respˡ-≈ (+-identityʳ _) (≤-respʳ-≈ eq (+-mono-≤-≤ ≤-refl (0≤* 0≤s (pos d))))
    where
    m p q r u : A
    m = - 1#
    p = form k S a a
    q = form k S a b
    r = form k S b a
    u = form k S b b
    ta mb d : Vector k
    ta i = t * a i
    mb i = m * b i
    d i = ta i + mb i
    dd : form k S d d ≈ (((t * (t * p)) + (- (t * q))) + ((- (t * r)) + u))
    dd = trans (form-+ˡ k S ta mb d) (+-cong
      (trans (form-+ʳ k S ta ta mb) (+-cong
        (trans (form-*ˡ k S t a ta) (*-cong refl (form-*ʳ k S t a a)))
        (trans (form-*ˡ k S t a mb) (trans (*-cong refl (form-*ʳ k S m a b))
          (trans (front t m q) (-1* _))))))
      (trans (form-+ʳ k S mb ta mb) (+-cong
        (trans (form-*ˡ k S m b ta) (trans (*-cong refl (form-*ʳ k S t b a)) (-1* _)))
        (trans (form-*ˡ k S m b mb) (trans (*-cong refl (form-*ʳ k S m b b))
          (trans (-1* _) (trans (-‿cong (-1* u)) (negneg u))))))))
    sum : form k S (λ i → a i + b i) (λ i → a i + b i) ≈ ((p + q) + (r + u))
    sum = trans (form-+ˡ k S a b (λ i → a i + b i)) (+-cong (form-+ʳ k S a a b) (form-+ʳ k S b a b))
    one : ∀ x → ((s * t) * x) ≈ x
    one x = trans (*-cong st refl) (*-identityˡ x)
    open-1 : ∀ c x → ((1# + c) * x) ≈ (x + (c * x))
    open-1 c x = trans (distribʳ x 1# c) (+-cong (*-identityˡ x) refl)
    eq : (form k S (λ i → a i + b i) (λ i → a i + b i) + (s * form k S d d)) ≈
      (((1# + t) * p) + ((1# + s) * u))
    eq = trans (+-cong sum (*-cong refl dd)) (trans (young-id p q r u s t) (trans
      (+-cong (+-cong (+-cong refl (*-cong (one t) refl)) refl)
        (trans (+-cong refl (-‿cong (one _))) (-‿inverseʳ _)))
      (trans (+-identityʳ _) (sym (+-cong (open-1 t p) (open-1 s u))))))

------------------------------------------------------------------------
-- The loss

module _ {X : Set w} {𝒯 : Set w₂} (truth : Expectation 𝒯) (datum : 𝒯 → Expectation X) (k : ℕ) where

  private
    module 𝐓 = Expectation truth
    module 𝐌 = Means truth

  -- errors that agree at every datum
  module Equal (e f : X → Vector k) (U : Usable truth datum k e) (eq : ∀ x i → f x i ≈ e x i) where

    open Usable U

    private
      bias≈ : ∀ τ i → bias truth datum k f τ i ≈ bias truth datum k e τ i
      bias≈ τ i = Means.mean-cong (datum τ)
        (Expectation.ok-cong (datum τ) (λ x → sym (eq x i)) (ok₁ τ i)) (λ x → eq x i)

      second≈ : ∀ τ i j → Expectation.mean (datum τ) (λ x → f x i * f x j) ≈
        Expectation.mean (datum τ) (λ x → e x i * e x j)
      second≈ τ i j = Means.mean-cong (datum τ)
        (Expectation.ok-cong (datum τ) (λ x → sym (*-cong (eq x i) (eq x j))) (ok₂ τ i j))
        (λ x → *-cong (eq x i) (eq x j))

    usable : Usable truth datum k f
    usable = record
      { ok₁ = λ τ i → Expectation.ok-cong (datum τ) (λ x → sym (eq x i)) (ok₁ τ i)
      ; ok₂ = λ τ i j → Expectation.ok-cong (datum τ) (λ x → sym (*-cong (eq x i) (eq x j))) (ok₂ τ i j)
      ; okb = λ i j → 𝐓.ok-cong (λ τ → sym (*-cong (bias≈ τ i) (bias≈ τ j))) (okb i j)
      ; okv = λ i j → 𝐓.ok-cong (λ τ → sym (second≈ τ i j)) (okv i j)
      }

    loss≈ : ∀ n S → loss truth datum k n S f ≈ loss truth datum k n S e
    loss≈ n S = trans (V′.value n) (trans (*-cong refl (𝐌.mean-cong (V′.okT n) each)) (sym (V.value n)))
      where
      module V = Over truth datum k e U S
      module V′ = Over truth datum k f usable S
      each : ∀ τ → V′.T n τ ≈ V.T n τ
      each τ = +-cong (*-cong refl (form-cong k S (bias≈ τ) (bias≈ τ)))
        (*-cong refl (Means.mean-cong (datum τ) (At.okc truth datum k f usable τ S)
          (λ x → form-cong k S (λ i → +-cong (eq x i) (-‿cong (bias≈ τ i)))
                               (λ i → +-cong (eq x i) (-‿cong (bias≈ τ i))))))

  module _ (P I : Matrix k) (π : A) where

    young : Young truth datum k P I π
    young inf n S inv e m Ue Um Uem s t 0≤s 0≤t st =
      ≤-respˡ-≈ (sym (Vem.value n)) (≤-respʳ-≈ (sym (trans (+-cong (*-cong refl (Ve.value n))
          (*-cong refl (Vm.value n))) (sym (halve ½ α β _ _))))
        (*-monoˡ 0≤½ (≤-respʳ-≈ (𝐌.mean-sum okα okβ (𝐓.mean-* α (Ve.okT n)) (𝐓.mean-* β (Vm.okT n)))
          (𝐓.mean-mono (Vem.okT n) (𝐓.ok-+ okα okβ) pointwise))))
      where
      module Ve = Over truth datum k e Ue S
      module Vm = Over truth datum k m Um S
      module Vem = Over truth datum k (_⊞_ truth datum k e m) Uem S
      α β : A
      α = 1# + t
      β = 1# + s
      okα : 𝐓.Ok (λ τ → α * Ve.T n τ)
      okα = 𝐓.ok-* α (Ve.okT n)
      okβ : 𝐓.Ok (λ τ → β * Vm.T n τ)
      okβ = 𝐓.ok-* β (Vm.okT n)

      pos : ∀ d → 0# ≤ form k S d d
      pos = inverse-≥0 k _ S (Sized.posΛ truth datum k P I π inf n) inv

      apart : ∀ a b → form k S (λ i → a i + b i) (λ i → a i + b i) ≤
        ((α * form k S a a) + (β * form k S b b))
      apart a b = form-young k S pos a b s t 0≤s st

      pointwise : ∀ τ → Vem.T n τ ≤ ((α * Ve.T n τ) + (β * Vm.T n τ))
      pointwise τ = ≤-respʳ-≈ (lin _ _ α β _ _ _ _) (+-mono-≤-≤
        (*-monoˡ (0≤* (0≤fromℕ n) (0≤fromℕ n)) biases) (*-monoˡ (0≤fromℕ n) spreads))
        where
        module D = Expectation (datum τ)
        βe βm : Vector k
        βe = bias truth datum k e τ
        βm = bias truth datum k m τ
        sumβ : ∀ i → bias truth datum k (_⊞_ truth datum k e m) τ i ≈ (βe i + βm i)
        sumβ i = D.mean-+ (Usable.ok₁ Ue τ i) (Usable.ok₁ Um τ i)

        biases : Vem.b τ ≤ ((α * Ve.b τ) + (β * Vm.b τ))
        biases = ≤-respˡ-≈ (sym (form-cong k S sumβ sumβ)) (apart βe βm)

        oke = At.okc truth datum k e Ue τ S
        okm = At.okc truth datum k m Um τ S
        okem = At.okc truth datum k (_⊞_ truth datum k e m) Uem τ S

        spreads : Vem.v τ ≤ ((α * Ve.v τ) + (β * Vm.v τ))
        spreads = ≤-respʳ-≈ (Means.mean-sum (datum τ) (D.ok-* α oke) (D.ok-* β okm)
            (D.mean-* α oke) (D.mean-* β okm))
          (D.mean-mono okem (D.ok-+ (D.ok-* α oke) (D.ok-* β okm)) (λ x →
            let split = λ i → trans (+-cong refl (-‿cong (sumβ i))) (centre-sum (e x i) (m x i) (βe i) (βm i))
            in ≤-respˡ-≈ (sym (form-cong k S split split)) (apart _ _)))

    misfit-limit : MisfitLimit truth datum k P I π
    misfit-limit inf J κ inv 0≤κ bound m ββ εε Um mis n =
      *-monoˡ-½ (≤-respʳ-≈ (trans (𝐓.mean-const _) (gather _ κ ββ εε))
        (𝐓.mean-mono okl (𝐓.ok-const _) pointwise))
      where
      open Informed inf
      module V = Over truth datum k m Um J
      *-monoˡ-½ : ∀ {x y} → x ≤ y → (½ * x) ≤ (½ * y)
      *-monoˡ-½ = *-monoˡ 0≤½
      okl : 𝐓.Ok (λ τ → (fromℕ n * V.b τ) + V.v τ)
      okl = 𝐓.ok-+ (𝐓.ok-* _ V.okβ) V.okV
      pos : ∀ d → 0# ≤ form k J d d
      pos = inverse-≥0 k I J posI inv

      pointwise : ∀ τ → ((fromℕ n * V.b τ) + V.v τ) ≤ ((fromℕ n * (κ * ββ)) + (κ * εε))
      pointwise τ = +-mono-≤-≤
        (*-monoˡ (0≤fromℕ n) (≤-trans (bound _) (*-monoˡ 0≤κ (proj₁ (mis τ)))))
        (≤-trans below (≤-trans square (*-monoˡ 0≤κ (proj₂ (mis τ)))))
        where
        module D = Expectation (datum τ)
        module T = At truth datum k m Um τ J
        below : V.v τ ≤ T.mee
        below = ≤-respˡ-≈ (+-identityʳ _) (≤-respʳ-≈ T.second (+-mono-≤-≤ ≤-refl (pos _)))
        okd : D.Ok (λ x → dot k (m x) (m x))
        okd = Means.ok-total (datum τ) k (λ i → Usable.ok₂ Um τ i i)
        square : T.mee ≤ (κ * D.mean (λ x → dot k (m x) (m x)))
        square = ≤-respʳ-≈ (D.mean-* κ okd) (D.mean-mono T.okee (D.ok-* κ okd) (λ x → bound (m x)))

    four-errors : ∀ {Ω : Set w₃} (E : Expectation Ω) {ℋ : Set w₄} (err : Ω → ℋ → Error truth datum k) →
      FourErrors truth datum k P I π E err
    four-errors E err inf U M′ more S S′ J κ invM invN invJ 0≤κ bound c price-c best headN floorN bestN
                trained m ββ εε agree Ut fair Um mis s t 0≤s 0≤t st okEmb okL okd =
      ≤-respʳ-≈ mean≈ (E.mean-mono okL okR pointwise)
      where
      module E = Expectation E
      module EM = Means E
      open Informed inf
      M N : ℕ
      M = suc M′
      N = M +ℕ more
      α β C : A
      α = 1# + t
      β = 1# + s
      C = ½ * (κ * ((fromℕ N * ββ) + εε))
      emb d : _ → A
      emb r = loss truth datum k M S (trained r)
      d r = loss truth datum k N S′ (err r (headN r)) - floorN r
      0≤α : 0# ≤ α
      0≤α = ≤-respˡ-≈ (+-identityʳ _) (+-mono-≤-≤ (<⇒≤ 0<1) 0≤t)
      0≤β : 0# ≤ β
      0≤β = ≤-respˡ-≈ (+-identityʳ _) (+-mono-≤-≤ (<⇒≤ 0<1) 0≤s)
      0<K : 0# < (fromℕ M * (π + fromℕ N))
      0<K = 0<*0< (0<fromℕ-suc M′) (0≤+0< 0≤π (0<fromℕ-suc (M′ +ℕ more)))

      okc : E.Ok (λ r → α * (c * emb r))
      okc = E.ok-* α (E.ok-* c okEmb)
      okmid : E.Ok (λ r → (α * (c * emb r)) + (β * C))
      okmid = E.ok-+ okc (E.ok-const _)
      okR : E.Ok (λ r → ((α * (c * emb r)) + (β * C)) + d r)
      okR = E.ok-+ okmid okd

      mean≈ : E.mean (λ r → ((α * (c * emb r)) + (β * C)) + d r) ≈
        (((α * (c * E.mean emb)) + (β * C)) + E.mean d)
      mean≈ = EM.mean-sum okmid okd (EM.mean-sum okc (E.ok-const _)
        (EM.mean-scaled α (E.ok-* c okEmb) (E.mean-* c okEmb)) (E.mean-const _)) refl

      pointwise : ∀ r → loss truth datum k N S′ (err r (headN r)) ≤
        (((α * (c * emb r)) + (β * C)) + d r)
      pointwise r = ≤-respˡ-≈ (sym (split-off _ (floorN r))) (+-mono-≤-≤ floor≤ ≤-refl)
        where
        module Q = Equal (err r (best r)) (_⊞_ truth datum k (trained r) m) (U r (best r))
                         (λ x i → sym (agree r x i))
        embedded : loss truth datum k N S′ (trained r) ≤ (c * emb r)
        embedded = price 0<K price-c (reuse-fair truth datum k P I π inf M more S S′ invM invN
          (trained r) (Ut r) (fair r))
        missed : loss truth datum k N S′ m ≤ C
        missed = ≤-trans (proj₁ (growth truth datum k P I π inf N S′ J invN invJ m Um))
          (misfit-limit inf J κ invJ 0≤κ bound m ββ εε Um mis N)
        floor≤ : floorN r ≤ ((α * (c * emb r)) + (β * C))
        floor≤ = ≤-trans (≤-respʳ-≈ (sym (Q.loss≈ N S′)) (proj₁ (bestN r) (best r)))
          (≤-trans (young inf N S′ invN (trained r) m (Ut r) Um Q.usable s t 0≤s 0≤t st)
            (+-mono-≤-≤ (*-monoˡ 0≤α embedded) (*-monoˡ 0≤β missed)))
