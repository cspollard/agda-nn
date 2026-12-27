{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- Step 1 of B9a (Stats.Pairs.LossStatements), for any measure M of mass
-- 1.  If |l| ≤ 1, E_M e^{−l} = 1 and ExpSquare K, then
-- E_M l² ≤ K E_M l.  (So E l² is at most K times a KL divergence.)
--
-- The parts of l are asked to be at most 1 too, so that no integrability
-- is a hypothesis.
--
-- Also value-bound: Jensen over a second parameter, for step 2, and
-- split-λ, the identity it needs.
--
-- Route.  l² + K ≤ K (e^{−l} + l) at every point, integrated, gives
-- E l² + K ≤ K (1 + E l).
------------------------------------------------------------------------

open import QBS.Classical using (LEM₁; lemOf)

module Stats.Pairs.LossSquare (lem₁ : LEM₁) where

open import Data.Product.Base using (_×_; _,_; proj₁; proj₂)
open import Function.Bundles using (_⟨$⟩_)
open import Level using () renaming (suc to lsuc; zero to 0ℓ)
open import Algebra.Bundles using (CommutativeRing)

open import QBS.Core
open import QBS.Analysis.Lebesgue using (module Lebesgue)
open import QBS.Analysis.LowerReals using (Cut)
open import QBS.Analysis.Omega using (module OmegaSemiring)
open import QBS.Analysis.Signed using (SubSemiring)
open import QBS.Analysis.SignedOmega using (module Bounded)
open import QBS.Continuous.Entropy using (module Entropy)
open import QBS.Continuous.ExpWeight using (module ExpWeight)
open import QBS.Continuous.FatouAux using (module FatouAux)
open import QBS.Continuous.Product using (module Product)
open import QBS.Continuous.Sample using (S)
open import QBS.Continuous.SFinite using (module SFinite)
open import QBS.Continuous.SFiniteReweight using (module SFiniteReweight)
open import QBS.Continuous.SignedExpect using (module SignedExpect)
open import QBS.Continuous.SignedOrderTotal using (module SignedOrderTotal)
open import QBS.Continuous.SignedTest using (module SignedTest)
open import QBS.Continuous.SupTest using (module SupTest)
open import QBS.Continuous.Weights using (module Weights)
open import QBS.Reals.EmbeddingSize using (module EmbeddingSizeReals)

open Lebesgue (lemOf lem₁) using (A)
open OmegaSemiring A using (_≈_; _≤_; _+_; _*_; 0#; 1#; refl; sym; trans; +-cong; *-cong; *-comm; *-identityˡ;
  *-identityʳ; +-identityˡ; zeroˡ; +-mono; *-mono; ≤-trans; ≤-reflexive; ≤-+ʳ; 0-least)
open Bounded A using (Bnd; Sg; _≃_; _+S_; _*S_; -S_; 0S; 1S; finite; mk≃; ≃-sym; ≃-trans)
open Sg
open SubSemiring finite using (Is-0; Is-1; Is-+; Is-*)
open Weights (lemOf lem₁) using (WQ; constW)
open SFinite (lemOf lem₁) using (XW; ∫ᴹ; ∫ᴹ-cong; module C)
open SFiniteReweight (lemOf lem₁) using (mulH)
open Product (lemOf lem₁) using (cmul)
open FatouAux lem₁ using (addX; ∫ᴹ-addX)
open SupTest (lemOf lem₁) using (∫ᴹ-monoX)
open SignedTest lem₁ using (SgT; posT; negT; FinT; -T_; _*T_; fromW)
open ExpWeight lem₁ using (expW; expWT; atSg; expW-+; expW-0; expW-cong; expW-fin)
open Entropy lem₁ using (logT)
open SignedExpect lem₁ using (Int; Ex; bnd≤; bnd≈)
open SignedOrderTotal lem₁ using (_≤S_; ≤S-intro; ≤S-cancel; ≤S-stable; ≤S⇒≯S; ≃⇒≤S)
open EmbeddingSizeReals lem₁ using (expS; isNaturalExp)
open Hom using (map)
open QBS using () renaming (∣_∣ to Pt)

open import Stats.Pairs.AverageFreeBase lem₁ renaming (val-+ to valᵗ-+; val-* to valᵗ-*)
open import Stats.Pairs.AverageFreeMoments lem₁ using (module Moments)
open import Stats.Pairs.LossStatements lem₁ using (ExpSquare)
open import Stats.Pairs.LossBase lem₁
import Stats.Pairs.LossAlg

open import Data.Real.Abstract.Field.Structures using (module IsOrderedHeytingField)
open IsOrderedHeytingField F using (≤-respˡ-≈; ≤-respʳ-≈; -‿inverseʳ; -‿cong) renaming (≤-trans to ≤F-trans; *-comm to *S-comm)
open import Data.Real.Abstract.Field.Properties F using (*-mono-≤-nonneg; +-mono-≤; +-reflects-≤; -‿anti-≤; -‿involutive)

private
  module R′ = Stats.Pairs.LossAlg.Ring CR
  module Sq = Stats.Pairs.LossAlg.Square F isNaturalExp

-- signed numbers with equal parts
parts≃ : ∀ {s t : Sg} → pos s ≈ pos t → neg s ≈ neg t → s ≃ t
parts≃ a b = mk≃ 0# Is-0 (+-cong (+-cong a (sym b)) refl)

module _ {X : QBS S} (J : C.Pre (XW X)) (J-mass : ∫ᴹ {X} J (constW {X} 1#) ≈ 1#)
         (l : SgT X) (finl : FinT l)
         (bounds : ∀ z → ((-S 1S) ≤S atSg l finl z) × (atSg l finl z ≤S 1S))
         (small : ∀ z → (map (posT l) ⟨$⟩ z ≤ 1#) × (map (negT l) ⟨$⟩ z ≤ 1#))
         (normal : ∫ᴹ {X} J (expWT (-T l)) ≈ 1#) where

  open Expect J J-mass

  private
    c : Pt X → Sg
    c z = atSg l finl z

    fin⁻ : FinT (-T l)
    fin⁻ z = proj₂ (finl z) , proj₁ (finl z)

    m⁻ : Pt X → Sg
    m⁻ z = atSg (-T l) fin⁻ z

    e⁻ : Hom S X WQ
    e⁻ = expWT (-T l)

    m⁻≤1 : ∀ z → m⁻ z ≤F 1S
    m⁻≤1 z = ≤-respˡ-≈ (≃-sym {m⁻ z} { -S c z} (parts≃ refl refl))
      (≤-respʳ-≈ (-‿involutive 1S) (-‿anti-≤ (≤S⇒≯S (proj₁ (bounds z)))))

    -- e^{−l} ≤ e
    e⁻≤ : ∀ z → map e⁻ ⟨$⟩ z ≤ expW 1S
    e⁻≤ z = ≤-trans (≤-reflexive (trans (expW-cong {m⁻ z} {1S +S (m⁻ z +S (-S 1S))} (R′.one-shift (m⁻ z) 1S))
                                  (expW-+ 1S (m⁻ z +S (-S 1S)))))
        (≤-trans (*-mono (expW 1S) (exp≤1 (m⁻ z +S (-S 1S)) below)) (≤-reflexive (*-identityʳ _)))
      where
      below : (m⁻ z +S (-S 1S)) ≤S 0S
      below = ≤S-stable (≤-respʳ-≈ (-‿inverseʳ 1S) (+-mono-≤ (-S 1S) (m⁻≤1 z)))

    Λ Em : FT X
    Λ = ft l finl
    Em = ft (fromW e⁻) (λ z → expW-fin (m⁻ z) , Is-0)

    Λ-sq : SqInt Λ
    Λ-sq = bounded J J-mass Λ 1# Is-1 small

    Em-sq : SqInt Em
    Em-sq = bounded J J-mass Em (expW 1S) (expW-fin 1S) (λ z → e⁻≤ z , 0-least)

  l-int : Int {X} J l
  l-int = int Λ Λ-sq

  El : Sg
  El = E Λ l-int

  -- l²
  sqW : Hom S X WQ
  sqW = posT (logT (expWT (l *T l)))

  private
    Em-int : Intᵗ Em
    Em-int = int Em Em-sq

    Em-E : E Em Em-int ≃ 1S
    Em-E = parts≃ {E Em Em-int} {1S} normal
      (∫const₁ J J-mass 0#)

    sq-val : ∀ z → Val (c z *S c z) (map sqW ⟨$⟩ z)
    sq-val z = nn-val (c z *S c z) (square-nonneg (c z))

    Λ² : FT X
    Λ² = sqᵗ Λ

    Λ²-int : Intᵗ Λ²
    Λ²-int = sq-neg-int Λ Λ-sq

    split : ∫ᴹ {X} J (posT (test Λ²)) ≈ ∫ᴹ {X} J sqW + ∫ᴹ {X} J (negT (test Λ²))
    split = trans (∫ᴹ-cong {X} J {posT (test Λ²)} {addX {X} sqW (negT (test Λ²))} sq-val)
                  (∫ᴹ-addX {X} J sqW (negT (test Λ²)))

  sq-fin : Bnd (∫ᴹ {X} J sqW)
  sq-fin = bnd≤ {X} (≤-trans ≤-+ʳ (≤-reflexive (sym split))) (proj₁ Λ²-int)

  Msg : Sg
  Msg = ι (∫ᴹ {X} J sqW) sq-fin

  private
    M-E : E Λ² Λ²-int ≃ Msg
    M-E = ≃-sym {Msg} {E Λ² Λ²-int} (val-ι≃ {s = E Λ² Λ²-int} {c = ∫ᴹ {X} J sqW} split sq-fin)

  module _ (K : Sg) (expsq : ExpSquare K) (κ : Sg) (le : El ≤S κ) where

    private
      sum rhs lhs : FT X
      lhs = Λ² ⊕ᵗ κᵗ K
      sum = Em ⊕ᵗ Λ
      rhs = κᵗ K ⊗ᵗ sum

      sum-sq : SqInt sum
      sum-sq = sqInt-+ Em Λ Em-sq Λ-sq

      sum-int : Intᵗ sum
      sum-int = int sum sum-sq

      lhs-int : Intᵗ lhs
      lhs-int = SignedExpect.Int-+ lem₁ {X} J {test Λ²} {test (κᵗ K)} Λ²-int (int-κ K)

      rhs-int : Intᵗ rhs
      rhs-int = int rhs (sqInt-scale K sum sum-sq)

      pointwise : ∀ z → val lhs z ≤S val rhs z
      pointwise z = ≤S-stable (≤-respˡ-≈ (≃-sym {val lhs z} {(c z *S c z) +S K} left)
          (≤-respʳ-≈ (≃-sym {val rhs z} {K *S (expS (-S c z) +S c z)} right)
            (≤S⇒≯S (proj₂ expsq (c z) (proj₁ (bounds z)) (proj₂ (bounds z))))))
        where
        left : val lhs z ≃ ((c z *S c z) +S K)
        left = parts≃ refl refl

        e≃ : val Em z ≃ expS (-S c z)
        e≃ = parts≃ (expW-cong {m⁻ z} { -S c z} (parts≃ refl refl)) refl

        right : val rhs z ≃ (K *S (expS (-S c z) +S c z))
        right = trans-S (valᵗ-* (κᵗ K) sum z)
          (*S-cong (val-κ K z) (trans-S (valᵗ-+ Em Λ z) (+S-cong e≃ (parts≃ refl refl))))

      -- E l² + K ≤ K (1 + E l)
      integrated : (Msg +S K) ≤F (K *S (1S +S El))
      integrated = ≤-respˡ-≈ left (≤-respʳ-≈ right (≤S⇒≯S (E-mono lhs rhs lhs-int rhs-int pointwise)))
        where
        left : E lhs lhs-int ≃ (Msg +S K)
        left = trans-S (E-+ Λ² (κᵗ K) Λ²-int (int-κ K) lhs-int) (+S-cong M-E (E-κ K (int-κ K)))

        right : E rhs rhs-int ≃ (K *S (1S +S El))
        right = trans-S (E-scale K sum sum-int rhs-int)
          (*S-cong (refl-S {K}) (trans-S (E-+ Em Λ Em-int l-int sum-int) (+S-cong Em-E (refl-S {El}))))

    square-bound : Msg ≤S (K *S κ)
    square-bound = ≤S-stable (≤F-trans lower upper)
      where
      lower : Msg ≤F (K *S El)
      lower = +-reflects-≤ K (≤-respʳ-≈ (trans-S (R′.one-factor K 1S El) (+S-cong (refl-S {K *S El}) (*-identityʳ-S K)))
                integrated)
        where open IsOrderedHeytingField F using () renaming (*-identityʳ to *-identityʳ-S)

      upper : (K *S El) ≤F (K *S κ)
      upper = ≤-respˡ-≈ (*S-comm El K) (≤-respʳ-≈ (*S-comm κ K)
                (*-mono-≤-nonneg (≤S⇒≯S (proj₁ expsq)) (≤S⇒≯S le)))

----------------------------------------------------------------------------
-- Jensen over a second parameter.  If F = (a − s) + e with E e = 0, then
-- s² ≤ (E (a − F))² ≤ E (a − F)² ≤ 2 a² + 2 E F².

module _ {X : QBS S} (M : C.Pre (XW X)) (M-mass : ∫ᴹ {X} M (constW {X} 1#) ≈ 1#)
         (F e : FT X) (B : Cut) (B-fin : Bnd B)
         (F-parts : ∀ x → (map (posT (test F)) ⟨$⟩ x ≤ B) × (map (negT (test F)) ⟨$⟩ x ≤ B))
         (e-parts : ∀ x → (map (posT (test e)) ⟨$⟩ x ≤ B) × (map (negT (test e)) ⟨$⟩ x ≤ B)) where

  open Expect M M-mass
  open Moments M M-mass

  private
    F-sq : SqInt F
    F-sq = bounded M M-mass F B B-fin F-parts

    e-sq : SqInt e
    e-sq = bounded M M-mass e B B-fin e-parts

  F²-int : Intᵗ (sqᵗ F)
  F²-int = sq-neg-int F F-sq

  F² : Sg
  F² = E (sqᵗ F) F²-int

  module _ (a s : Sg) (i : Intᵗ e) (zero : E e i ≃ 0S)
           (split : ∀ x → val F x ≃ ((a +S (-S s)) +S val e x)) where

    private
      f : FT X
      f = κᵗ a ⊕ᵗ negᵗ F

      f-sq : SqInt f
      f-sq = sqInt-+ (κᵗ a) (negᵗ F) (sqInt-κ a) (sqInt-neg F F-sq)

      f-int : Intᵗ f
      f-int = int f f-sq

      f²-int : Intᵗ (sqᵗ f)
      f²-int = sq-neg-int f f-sq

      f-val : ∀ x → val f x ≃ (a +S (-S val F x))
      f-val x = trans-S (valᵗ-+ (κᵗ a) (negᵗ F) x) (+S-cong (val-κ a x) (val-- F x))

      f-E : E f f-int ≃ s
      f-E = trans-S (E-cong f (κᵗ s ⊕ᵗ negᵗ e) f-int other
                      (λ x → trans-S (f-val x) (trans-S (+S-cong (refl-S {a}) (-‿cong (split x)))
                        (trans-S (R′.residual a s (val e x))
                          (sym-S (trans-S (valᵗ-+ (κᵗ s) (negᵗ e) x) (+S-cong (val-κ s x) (val-- e x))))))))
              (trans-S (E-+ (κᵗ s) (negᵗ e) (int-κ s) neg-int other)
                (trans-S (+S-cong (E-κ s (int-κ s)) (trans-S (E-neg e i neg-int) (-‿cong zero)))
                  (R′.minus-zero s)))
        where
        neg-int : Intᵗ (negᵗ e)
        neg-int = int (negᵗ e) (sqInt-neg e e-sq)
        other : Intᵗ (κᵗ s ⊕ᵗ negᵗ e)
        other = int (κᵗ s ⊕ᵗ negᵗ e) (sqInt-+ (κᵗ s) (negᵗ e) (sqInt-κ s) (sqInt-neg e e-sq))

      a² : Sg
      a² = a *S a

      twice bound : FT X
      twice = sqᵗ F ⊕ᵗ sqᵗ F
      bound = κᵗ (a² +S a²) ⊕ᵗ twice

      twice-int : Intᵗ twice
      twice-int = SignedExpect.Int-+ lem₁ {X} M {test (sqᵗ F)} {test (sqᵗ F)} F²-int F²-int

      bound-int : Intᵗ bound
      bound-int = SignedExpect.Int-+ lem₁ {X} M {test (κᵗ (a² +S a²))} {test twice} (int-κ (a² +S a²)) twice-int

      pointwise : ∀ x → val (sqᵗ f) x ≤S val bound x
      pointwise x = ≤S-stable (≤-respˡ-≈ (sym-S left) (≤-respʳ-≈ (sym-S right) (Sq.square-diff a b (≤S⇒≯S (square-nonneg (a +S b))))))
        where
        b : Sg
        b = val F x

        left : val (sqᵗ f) x ≃ ((a +S (-S b)) *S (a +S (-S b)))
        left = trans-S (valᵗ-* f f x) (*S-cong (f-val x) (f-val x))

        right : val bound x ≃ ((a² +S a²) +S ((b *S b) +S (b *S b)))
        right = trans-S (valᵗ-+ (κᵗ (a² +S a²)) twice x)
          (+S-cong (val-κ (a² +S a²) x) (trans-S (valᵗ-+ (sqᵗ F) (sqᵗ F) x) (+S-cong (valᵗ-* F F x) (valᵗ-* F F x))))

    square-shift : (s *S s) ≤S ((a² +S a²) +S (F² +S F²))
    square-shift = ≤S-stable (≤F-trans (≤-respˡ-≈ (*S-cong f-E f-E) (jensen f f-sq f-int f²-int))
                     (≤-respʳ-≈ value (≤S⇒≯S (E-mono (sqᵗ f) bound f²-int bound-int pointwise))))
      where
      value : E bound bound-int ≃ ((a² +S a²) +S (F² +S F²))
      value = trans-S (E-+ (κᵗ (a² +S a²)) twice (int-κ (a² +S a²)) twice-int bound-int)
        (+S-cong (E-κ (a² +S a²) (int-κ (a² +S a²))) (E-+ (sqᵗ F) (sqᵗ F) F²-int F²-int twice-int))

    -- the same in [0, ∞]
    value-bound : ∀ {sc ac fc : Cut} → Val (s *S s) sc → Val (a *S a) ac → Val F² fc → sc ≤ (ac + ac) + (fc + fc)
    value-bound vs va vf =
      val-le {s = s *S s} {t = ((a *S a) +S (a *S a)) +S (F² +S F²)} vs
        (val-+ {s = (a *S a) +S (a *S a)} {t = F² +S F²}
           (val-+ {s = a *S a} {t = a *S a} va va) (val-+ {s = F²} {t = F²} vf vf))
        square-shift

----------------------------------------------------------------------------
-- λ at θ′ against λ at θ, over variables

abstract
  split-λ : ∀ (l a s e a₁ a₂ b₁ b₂ z₁ z₂ g u₁ u₂ v₁ v₂ : Sg) →
    l ≃ ((b₁ +S b₂) +S g) → a ≃ ((a₁ +S a₂) +S g) → s ≃ (u₁ +S u₂) → e ≃ (v₁ +S v₂) →
    u₁ ≃ (a₁ +S (-S z₁)) → u₂ ≃ (a₂ +S (-S z₂)) → v₁ ≃ (b₁ +S (-S z₁)) → v₂ ≃ (b₂ +S (-S z₂)) →
    l ≃ ((a +S (-S s)) +S e)
  split-λ l a s e a₁ a₂ b₁ b₂ z₁ z₂ g u₁ u₂ v₁ v₂ hl ha hs he h₁ h₂ k₁ k₂ =
    trans-S hl (trans-S (R′.second a₁ a₂ b₁ b₂ z₁ z₂ g)
      (sym-S (+S-cong (+S-cong ha (-‿cong (trans-S hs (+S-cong h₁ h₂)))) (trans-S he (+S-cong k₁ k₂)))))
