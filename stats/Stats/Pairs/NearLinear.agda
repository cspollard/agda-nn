{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- The loss of any embedder for a real likelihood
-- (Stats.Pairs.NearLinearStatements).
--
--   embedder-loss  EmbedderLoss: the mean KL is at most N E e²
--   uniform-loss   UniformLoss: at most N ε² if s is Separated by φ
--
-- Route.  The surrogate is that of NearLinearDensity; its log is linear
-- in φ.  StepThree of AverageStatements gives E KL ≤ N E r, and
-- NearLinearMean E r ≤ E e².  For the second, e is taken to be
-- log e^{s − a − b − ⟨w , φ⟩}: its parts are bounded, so e² is integrable.
------------------------------------------------------------------------

open import QBS.Classical using (LEM₁; lemOf)

module Stats.Pairs.NearLinear (lem₁ : LEM₁) where

open import Data.Fin.Base using (Fin; zero; suc)
open import Data.Nat.Base using (ℕ; zero; suc)
open import Data.Product.Base using (Σ-syntax; _×_; _,_; proj₁; proj₂)
open import Function.Bundles using (_⟨$⟩_)
open import Level using () renaming (suc to lsuc; zero to 0ℓ)
open import Algebra.Bundles using (CommutativeRing)

open import QBS.Core
open import QBS.Limits using (_×Q_; fstQ; sndQ)
open import QBS.Analysis.ExpFamAlg using (module ExpFamAlg)
open import QBS.Analysis.Lebesgue using (module Lebesgue)
open import QBS.Analysis.Omega using (module OmegaSemiring)
open import QBS.Analysis.Signed using (SubSemiring)
open import QBS.Analysis.SgLinAlg using (module SgLinAlg)
open import QBS.Analysis.SignedOmega using (module Bounded)
open import QBS.Continuous.Entropy using (module Entropy)
open import QBS.Continuous.ExpWeight using (module ExpWeight)
open import QBS.Continuous.Sample using (S)
open import QBS.Continuous.SFinite using (module SFinite)
open import QBS.Continuous.SFiniteStrong using (module SFiniteStrong)
open import QBS.Continuous.SgMoments using (module SgMoments)
open import QBS.Continuous.SignedExpect using (module SignedExpect)
open import QBS.Continuous.SignedOrderTotal using (module SignedOrderTotal)
open import QBS.Continuous.SignedTest using (module SignedTest)
open import QBS.Continuous.Weights using (module Weights)
open import QBS.Inference.EmbeddingSizeStatements using (module EmbeddingSizeStatements)
open import QBS.Reals.SignedInstance using (module SignedInstance)

open Lebesgue (lemOf lem₁) using (A)
open OmegaSemiring A using (_≈_; _*_; 0#; 1#) renaming (refl to ≈-refl; sym to ≈-sym; trans to ≈-trans; *-cong to ⊗-cong′)
open Bounded A using (Sg; _≃_; _+S_; _*S_; -S_; 0S; 1S; finite; mk≃; signedRing)
open SubSemiring finite using (Is-0)
open SgLinAlg signedRing using (Vec) renaming (_·_ to _∙_)
open ExpFamAlg signedRing using (scaleA)
open Weights (lemOf lem₁) using (WQ; constW)
open SFinite (lemOf lem₁) using (XW; ∫ᴹ; module C)
open SFiniteStrong (lemOf lem₁) using (fixH)
open SignedTest lem₁ using (SgT; FinT; FinTs; _+T_; -T_; _*T_; _∘T_; constT; FinT-+T; FinT-negT; FinT-∘T; FinT-constT)
open ExpWeight lem₁ using (expW; expWT; atSg; expW-+; expW-cong)
open SgMoments lem₁ using (sumT)
open Entropy lem₁ using (densPre; logT)
open SignedExpect lem₁ using (Int; Ex)
open SignedOrderTotal lem₁ using (_≤S_; ≤S-refl; ≤S-stable; ≤S⇒≯S; ≤S-trans; ≃⇒≤S; ≤S-resp; +S-mono-≤)
open EmbeddingSizeStatements lem₁ using (Separated)
open SignedInstance lem₁ using () renaming (isOrderedHeytingField to F)
open QBS using () renaming (∣_∣ to Pt)
open Hom using (map)

open import Data.Real.Abstract.Field.Structures using (module IsOrderedHeytingField)
open IsOrderedHeytingField F using (refl; sym; trans; +-cong; -‿cong; *-cong; isCommutativeRing)
open import Data.Real.Abstract.Field.Properties F using (*-mono-≤-nonneg)

open import Stats.Pairs.AverageStatements lem₁
  using (J1; Normalised; LowerBounded; StepThree; meanKL; lawp; klT)
open import Stats.Pairs.AverageKL lem₁ using (step-three)
open import Stats.Pairs.NearLinearStatements lem₁
open import Stats.Pairs.NearLinearDensity lem₁
open import Stats.Pairs.NearLinearMean lem₁

private
  CR : CommutativeRing (lsuc 0ℓ) (lsuc 0ℓ)
  CR = record { isCommutativeRing = isCommutativeRing }

open import Data.Real.Abstract.Solver.Ring CR
open import Data.Integer.Base using (+_)

private
  -- KL(marginals) ≥ 0
  drop : ∀ a b c → 0S ≤S b → (a +S b) ≃ c → a ≤S c
  drop a b c b≥0 eq = ≤S-resp {a +S 0S} {a} {a +S b} {c} (solve 1 (λ x → x :+ con (+ 0) := x) refl a) eq
    (+S-mono-≤ {a} {a} {0S} {b} (≤S-refl {a}) b≥0)

  scale-mono : ∀ N x y → x ≤S y → scaleA N x ≤S scaleA N y
  scale-mono zero    x y le = ≤S-refl {0S}
  scale-mono (suc N) x y le = +S-mono-≤ {x} {y} {scaleA N x} {scaleA N y} le (scale-mono N x y le)

  linear-alg : ∀ sv a b d e l → sv ≃ (((a +S b) +S d) +S e) →
    (sv +S (-S (e +S l))) ≃ (((a +S (-S l)) +S b) +S d)
  linear-alg sv a b d e l eq = trans (+-cong eq refl)
    (solve 5 (λ a b d e l → (((a :+ b) :+ d) :+ e) :+ (:- (e :+ l)) := ((a :+ (:- l)) :+ b) :+ d) refl a b d e l)

  square-le : ∀ t ε → t ≤S ε → 0S ≤S (t +S ε) → (t *S t) ≤S (ε *S ε)
  square-le t ε hi lo = move (0S *S (t +S ε)) ((ε +S (-S t)) *S (t +S ε)) (t *S t) (ε *S ε)
    (solve 2 (λ t u → u :* u :+ (:- (t :* t)) := (u :+ (:- t)) :* (t :+ u) :+ (:- (con (+ 0) :* (t :+ u)))) refl t ε)
    (≤S-stable (*-mono-≤-nonneg (≤S⇒≯S lo) (≤S⇒≯S gap)))
    where
    gap : 0S ≤S (ε +S (-S t))
    gap = move t ε 0S (ε +S (-S t)) (solve 2 (λ t u → (u :+ (:- t)) :+ (:- con (+ 0)) := u :+ (:- t)) refl t ε) hi

  -- the value and finiteness of a sum of products
  dot : ∀ {Y : QBS S} k → (Fin k → SgT Y) → (Fin k → SgT Y) → SgT Y
  dot k f g = sumT k (λ j → f j *T g j)

  dot-fin : ∀ {Y : QBS S} k (f g : Fin k → SgT Y) → FinTs f → FinTs g → FinT (dot k f g)
  dot-fin zero    f g ff fg = FinT-constT 0S
  dot-fin {Y} (suc k) f g ff fg = FinT-+T {Y} {f zero *T g zero} {dot k (λ j → f (suc j)) (λ j → g (suc j))}
    (FinT-*T (f zero) (g zero) (ff zero) (fg zero))
    (dot-fin k (λ j → f (suc j)) (λ j → g (suc j)) (λ j → ff (suc j)) (λ j → fg (suc j)))

  dot-val : ∀ {Y : QBS S} k (f g : Fin k → SgT Y) (ff : FinTs f) (fg : FinTs g) (h : FinT (dot k f g)) y →
    atSg (dot k f g) h y ≃ ((λ j → atSg (f j) (ff j) y) ∙ (λ j → atSg (g j) (fg j) y))
  dot-val zero    f g ff fg h y = mk≃ 0# Is-0 ≈-refl
  dot-val {Y} (suc k) f g ff fg h y =
    trans (atSg-+T (f zero *T g zero) (dot k f′ g′) head tail h y)
      (+-cong (atSg-*T (f zero) (g zero) (ff zero) (fg zero) head y)
              (dot-val k f′ g′ (λ j → ff (suc j)) (λ j → fg (suc j)) tail y))
    where
    f′ g′ : Fin k → SgT Y
    f′ j = f (suc j)
    g′ j = g (suc j)
    head : FinT (f zero *T g zero)
    head = FinT-*T (f zero) (g zero) (ff zero) (fg zero)
    tail : FinT (dot k f′ g′)
    tail = dot-fin k f′ g′ (λ j → ff (suc j)) (λ j → fg (suc j))

module _ {Θ D : QBS S} (π : C.Pre (XW Θ)) (ν : C.Pre (XW D))
         (s : SgT (_×Q_ S Θ D)) (fin : FinT s) {k : ℕ} (φ : Fin k → SgT D) (fφ : FinTs φ) where

  private
    X : QBS S
    X = _×Q_ S Θ D

    ps : Hom S X WQ
    ps = expWT s

  embedder-loss : EmbedderLoss {Θ} {D} π ν s fin φ fφ
  embedder-loss (πm , pm) w a b fw fa fb e fe split ε small bnds i = rr , frr , pooled , loss
    where
    rr : SgT X
    rr = r ν s pm e fe ε small bnds

    frr : FinT rr
    frr = fr ν s pm e fe ε small bnds

    lθ : Pt Θ → Sg
    lθ = l ν s pm e fe ε small bnds

    norm : Normalised {Θ} {D} π ν ps rr frr
    norm = record { π-mass = πm ; p-mass = pm ; q-mass = q-mass ν s pm e fe ε small bnds }

    low : LowerBounded {Θ} {D} π ν ps rr frr
    low = r-lo ν s pm e fe ε small bnds

    linear : ∀ θ x → (map ps ⟨$⟩ (θ , x)) * (map (expWT (-T rr)) ⟨$⟩ (θ , x)) ≈
      expW (((atSg a fa θ +S (-S (lθ θ))) +S atSg b fb x) +S (values {Θ} w fw θ ∙ values {D} φ fφ x))
    linear θ x = ≈-trans (≈-sym (expW-+ (atSg s fin (θ , x)) (-S (atSg rr frr (θ , x)))))
      (expW-cong {atSg s fin (θ , x) +S (-S (atSg rr frr (θ , x)))}
                 {((atSg a fa θ +S (-S (lθ θ))) +S atSg b fb x) +S (values {Θ} w fw θ ∙ values {D} φ fφ x)}
        (trans (+-cong {atSg s fin (θ , x)} refl (-‿cong (rv ν s pm e fe ε small bnds (θ , x))))
          (linear-alg (atSg s fin (θ , x)) (atSg a fa θ) (atSg b fb x)
             (values {Θ} w fw θ ∙ values {D} φ fφ x) (atSg e fe (θ , x)) (lθ θ) (split θ x))))

    pooled : PooledModel {Θ} {D} π ν s fin φ fφ rr frr
    pooled = record
      { normalised = norm
      ; offset     = λ θ → atSg a fa θ +S (-S (lθ θ))
      ; base       = atSg b fb
      ; weight     = values {Θ} w fw
      ; linear     = linear
      }

    Ee² : Sg
    Ee² = Ex {X} (J1 {Θ} {D} π ν ps s fin) (e *T e) i

    loss : ∀ N → Σ[ t ∈ StepThree {Θ} {D} π ν ps rr frr N ] (meanKL {Θ} {D} π ν ps rr frr N t ≤S scaleA N Ee²)
    loss N = t , bound t
      where
      r² : Int {X} (J1 {Θ} {D} π ν ps rr frr) (rr *T rr)
      r² = r²-int π ν s πm pm e fe ε small bnds

      t : StepThree {Θ} {D} π ν ps rr frr N
      t = step-three π ν ps rr frr norm low r² N

      bound : (t : StepThree {Θ} {D} π ν ps rr frr N) → meanKL {Θ} {D} π ν ps rr frr N t ≤S scaleA N Ee²
      bound (mean-int , marg-int , r-int′ , _ , (_ , _ , nonneg) , chain , _) =
        ≤S-trans {Ex (lawp π ν ps rr frr N) (klT π ν ps rr frr N) mean-int} {scaleA N Er} {scaleA N Ee²}
          (drop _ _ (scaleA N Er) nonneg chain) (scale-mono N Er Ee² Er≤)
        where
        Er : Sg
        Er = Ex {X} (J1 {Θ} {D} π ν ps rr frr) rr r-int′

        Er≤ : Er ≤S Ee²
        Er≤ = ≤S-trans {Er} {Ex {X} (J1 {Θ} {D} π ν ps rr frr) rr (r-int π ν s πm pm e fe ε small bnds)} {Ee²}
          (≃⇒≤S (SignedExpect.Ex-irr lem₁ {X} (J1 {Θ} {D} π ν ps rr frr) rr r-int′ (r-int π ν s πm pm e fe ε small bnds)))
          (r≤e² π ν s πm pm e fe ε small bnds i)

  uniform-loss : UniformLoss {Θ} {D} π ν s fin φ fφ
  uniform-loss (πm , pm) w a b fw fa fb ε small sep =
    weaken (embedder-loss (πm , pm) w a b fw fa fb eb feb split ε small eb-bnds sq)
    where
    wT φT : Fin k → SgT X
    wT j = w j ∘T fstQ S
    φT j = φ j ∘T sndQ S

    fwT : FinTs wT
    fwT j = FinT-∘T {X} {Θ} {w j} (fstQ S) (fw j)

    fφT : FinTs φT
    fφT j = FinT-∘T {X} {D} {φ j} (sndQ S) (fφ j)

    aT bT dT abT tT raw : SgT X
    aT = a ∘T fstQ S
    bT = b ∘T sndQ S
    dT = dot k wT φT
    abT = aT +T bT
    tT = abT +T dT
    raw = s +T (-T tT)

    faT : FinT aT
    faT = FinT-∘T {X} {Θ} {a} (fstQ S) fa

    fbT : FinT bT
    fbT = FinT-∘T {X} {D} {b} (sndQ S) fb

    fdT : FinT dT
    fdT = dot-fin k wT φT fwT fφT

    fabT : FinT abT
    fabT = FinT-+T {X} {aT} {bT} faT fbT

    ftT : FinT tT
    ftT = FinT-+T {X} {abT} {dT} fabT fdT

    fraw : FinT raw
    fraw = FinT-+T {X} {s} { -T tT} fin (FinT-negT {X} {tT} ftT)

    tv : Pt Θ → Pt D → Sg
    tv θ x = (atSg a fa θ +S atSg b fb x) +S (values {Θ} w fw θ ∙ values {D} φ fφ x)

    tT-val : ∀ θ x → atSg tT ftT (θ , x) ≃ tv θ x
    tT-val θ x = trans (atSg-+T abT dT fabT fdT ftT (θ , x))
      (+-cong (trans (atSg-+T aT bT faT fbT fabT (θ , x))
                     (+-cong (atSg-∘T a (fstQ S) fa faT (θ , x)) (atSg-∘T b (sndQ S) fb fbT (θ , x))))
              (dot-val k wT φT fwT fφT fdT (θ , x)))

    raw-val : ∀ θ x → atSg raw fraw (θ , x) ≃ (atSg s fin (θ , x) +S (-S (tv θ x)))
    raw-val θ x = trans (atSg-+T s (-T tT) fin (FinT-negT {X} {tT} ftT) fraw (θ , x))
      (+-cong {atSg s fin (θ , x)} refl (-‿cong (tT-val θ x)))

    raw-bnds : ∀ z → (atSg raw fraw z ≤S ε) × (0S ≤S (atSg raw fraw z +S ε))
    raw-bnds (θ , x) =
      ≤S-resp (sym (raw-val θ x)) refl
        (move sv (tv θ x +S ε) (sv +S (-S (tv θ x))) ε
          (solve 3 (λ s t u → u :+ (:- (s :+ (:- t))) := (t :+ u) :+ (:- s)) refl sv (tv θ x) ε)
          (proj₁ (sep x θ))) ,
      ≤S-resp refl (+-cong (sym (raw-val θ x)) refl)
        (move (tv θ x) (sv +S ε) 0S ((sv +S (-S (tv θ x))) +S ε)
          (solve 3 (λ s t u → ((s :+ (:- t)) :+ u) :+ (:- con (+ 0)) := (s :+ u) :+ (:- t)) refl sv (tv θ x) ε)
          (proj₂ (sep x θ)))
      where
      sv : Sg
      sv = atSg s fin (θ , x)

    eb : SgT X
    eb = ē ν s pm raw fraw ε small raw-bnds

    feb : FinT eb
    feb = fē ν s pm raw fraw ε small raw-bnds

    eb-val : ∀ z → atSg eb feb z ≃ atSg raw fraw z
    eb-val = ē-val ν s pm raw fraw ε small raw-bnds

    split : ∀ θ x → atSg s fin (θ , x) ≃ (tv θ x +S atSg eb feb (θ , x))
    split θ x = sym (trans (+-cong {tv θ x} refl (trans (eb-val (θ , x)) (raw-val θ x)))
      (solve 2 (λ s t → t :+ (s :+ (:- t)) := s) refl (atSg s fin (θ , x)) (tv θ x)))

    eb-bnds : ∀ z → (atSg eb feb z ≤S ε) × (0S ≤S (atSg eb feb z +S ε))
    eb-bnds z = ≤S-resp (sym (eb-val z)) refl (proj₁ (raw-bnds z)) ,
                ≤S-resp refl (+-cong (sym (eb-val z)) refl) (proj₂ (raw-bnds z))

    sq : Int {X} (J1 {Θ} {D} π ν ps s fin) (eb *T eb)
    sq = sq-int π ν s πm pm raw fraw ε small raw-bnds

    Esq : Sg
    Esq = Ex {X} (J1 {Θ} {D} π ν ps s fin) (eb *T eb) sq

    Esq≤ : Esq ≤S (ε *S ε)
    Esq≤ = sq≤ π ν s πm pm raw fraw ε small raw-bnds (ε *S ε) (λ z →
      ≤S-resp (sym (atSg-*T raw raw fraw fraw (FinT-*T raw raw fraw fraw) z)) refl
        (square-le (atSg raw fraw z) ε (proj₁ (raw-bnds z)) (proj₂ (raw-bnds z))))

    weaken : LossAtMost {Θ} {D} π ν s fin φ fφ Esq → LossAtMost {Θ} {D} π ν s fin φ fφ (ε *S ε)
    weaken (rr , frr , pm′ , loss) = rr , frr , pm′ , λ N →
      proj₁ (loss N) , ≤S-trans {meanKL {Θ} {D} π ν ps rr frr N (proj₁ (loss N))} {scaleA N Esq} {scaleA N (ε *S ε)}
        (proj₂ (loss N)) (scale-mono N Esq (ε *S ε) Esq≤)
