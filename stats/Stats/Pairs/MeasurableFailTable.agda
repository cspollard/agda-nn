{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- A table of countably many points c k l with values w k l ≥ 0, equal
-- points with equal values, read at a point z = p − n given by p and n in
-- [0, ∞], is a measurable function of (p , n) (UAT.md, B24d).
--
--   read        the function, the supremum of the values at the points
--               that equal z, as a map of quasi-Borel spaces
--   read-at     its value w k l at z = c k l
--   read-off    and 0 off the table
--   read-fin    finite everywhere, if the values are at most 2
------------------------------------------------------------------------

open import QBS.Classical using (LEM₁; lemOf)
open import QBS.Analysis.Lebesgue using (module Lebesgue)
open import QBS.Analysis.SignedOmega using (module Bounded)

open import Data.Nat.Base using (ℕ)

module Stats.Pairs.MeasurableFailTable (lem₁ : LEM₁)
  (c w : ℕ → ℕ → Bounded.Sg (Lebesgue.A (lemOf lem₁))) where

open import Data.Empty using (⊥; ⊥-elim)
open import Data.Product.Base using (Σ-syntax; _×_; _,_; proj₁; proj₂)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Function.Bundles using (_⟨$⟩_)
open import Level using (lift)
open import Relation.Binary.Bundles using (Setoid)

open import QBS.Core
open import QBS.Limits using (_×Q_; fstQ; sndQ)
open import QBS.Analysis.LevelSets using (module LevelSets)
open import QBS.Analysis.LowerReals using (Cut; unionC; union-ub; union-lub; mk⊑; module _⊑_; module Cut)
open Cut using (mem)
open import QBS.Analysis.LowerRealsNear using (module Near)
open import QBS.Analysis.Meas using (module Meas)
open import QBS.Analysis.Omega using (module OmegaSemiring)
open import QBS.Borel.Core using (Borel; compl; union₂; inter₂; resp)
open import QBS.Borel.Source using (R₁)
open import QBS.Continuous.LebesgueShiftAlg using (module LebesgueShiftAlg)
open import QBS.Continuous.Monus using (module Monus)
open import QBS.Continuous.Sample using (S)
open import QBS.Continuous.SignedOrderTotal using (module SignedOrderTotal)
open import QBS.Continuous.SignedTest using (module SignedTest)
open import QBS.Continuous.SupTest using (module SupTest)
open import QBS.Continuous.Weights using (module Weights)

private
  Leb = Lebesgue.A (lemOf lem₁)

open Bounded Leb using (Bnd; finite; Sg; _≃_; _+S_; -S_; 0S; 1S; mk≃; ≃-sym; ≃-trans)
open import QBS.Analysis.Signed using (SubSemiring)
open SubSemiring finite using (Is-0; Is-1; Is-+)
open Sg
open OmegaSemiring Leb using (_≈_; _≤_; _+_; 0#; refl; sym; trans; +-cong; +-comm; +-identityˡ; +-identityʳ;
  ≤-trans; ≤-reflexive; ≤-antisym; 0-least; commutativeSemiring)
open Near (lemOf lem₁) using (cancel-bnd-⊑)
open Meas (lemOf lem₁) using (Meas; all-enum)
open LevelSets (lemOf lem₁) using (LS-ind)
open Weights (lemOf lem₁) using (WQ)
open LebesgueShiftAlg (lemOf lem₁) using (bnd-rat)
open Monus lem₁ using (monus; monus-add)
open SignedTest lem₁ using (SgT; _+T_; -T_; constT; +T-pt⁺; +T-pt⁻)
open SupTest (lemOf lem₁) using (supH; supH-pt)
open SignedOrderTotal lem₁ using (_<S_; ≤S-cancel; ≤S-stable)
open _⊑_ using (ap)
import Algebra.Solver.Ring.NaturalCoefficients.Default commutativeSemiring as N
open Hom using (map; map-random)
open QBS

-- (p , n), the point p − n
X : QBS S
X = _×Q_ S WQ WQ

Pt : Set₁
Pt = Setoid.Carrier (QBS.Carrier X)

module _ (Nonneg : ∀ k l → (w k l <S 0S) → ⊥) (same : ∀ k l k′ l′ → c k l ≃ c k′ l′ → w k l ≃ w k′ l′) where

  -- the value as a point of [0, ∞]
  value : ℕ → ℕ → Cut
  value k l = monus (pos (w k l)) (neg (w k l))

  value+ : ∀ k l → neg (w k l) + value k l ≈ pos (w k l)
  value+ k l = monus-add (pos (w k l)) (neg (w k l)) (neg-fin (w k l))
    (≤-trans (≤-reflexive (sym (+-identityˡ _)))
      (≤-trans (≤S-cancel (≤S-stable (Nonneg k l))) (≤-reflexive (+-identityʳ _))))

  private
    point : SgT X
    point = fstQ S , sndQ S

    difference : ℕ → ℕ → SgT X
    difference k l = point +T (-T constT (c k l))

    -- (p , n) is the point c k l
    -- a ≤ b as a proposition of Set, so that it can be a Borel predicate
    Below : Cut → Cut → Set
    Below a b = ∀ q → mem a q → mem b q

    At : ℕ → ℕ → Pt → Set
    At k l x = Below (map (proj₁ (difference k l)) ⟨$⟩ x) (map (proj₂ (difference k l)) ⟨$⟩ x) ×
               Below (map (proj₂ (difference k l)) ⟨$⟩ x) (map (proj₁ (difference k l)) ⟨$⟩ x)

    at→ : ∀ k l x → At k l x → map (proj₁ (difference k l)) ⟨$⟩ x ≈ map (proj₂ (difference k l)) ⟨$⟩ x
    at→ k l x (h , h′) = mk⊑ h , mk⊑ h′

    →at : ∀ k l x → map (proj₁ (difference k l)) ⟨$⟩ x ≈ map (proj₂ (difference k l)) ⟨$⟩ x → At k l x
    →at k l x (h , h′) = ap h , ap h′

    at-resp : ∀ k l {x y} → Setoid._≈_ (QBS.Carrier X) x y → At k l x → At k l y
    at-resp k l {x} {y} e h = →at k l y (trans (sym (Function.Bundles.Func.cong (map (proj₁ (difference k l))) e))
      (trans (at→ k l x h) (Function.Bundles.Func.cong (map (proj₂ (difference k l))) e)))

    tv : ∀ k l x → At k l x ⊎ (At k l x → ⊥) → Cut
    tv k l x (inj₁ _) = value k l
    tv k l x (inj₂ _) = 0#

    decide : ∀ k l x → At k l x ⊎ (At k l x → ⊥)
    decide k l x = lemOf lem₁ (At k l x)

    tv-in : ∀ k l x d → At k l x → tv k l x d ≈ value k l
    tv-in k l x (inj₁ _) _ = refl
    tv-in k l x (inj₂ no) h = ⊥-elim (no h)

    tv-out : ∀ k l x d → (At k l x → ⊥) → tv k l x d ≈ 0#
    tv-out k l x (inj₁ h) no = ⊥-elim (no h)
    tv-out k l x (inj₂ _) _ = refl

    tv-cong : ∀ k l x y d d′ → Setoid._≈_ (QBS.Carrier X) x y → tv k l x d ≈ tv k l y d′
    tv-cong k l x y (inj₁ h) d′ e = sym (tv-in k l y d′ (at-resp k l {x} {y} e h))
    tv-cong k l x y (inj₂ no) d′ e = sym (tv-out k l y d′
      (λ h → no (at-resp k l {y} {x} (Setoid.sym (QBS.Carrier X) e) h)))

    -- where one measurable function is below another is a Borel set
    below : ∀ {f g : R₁ → Cut} → Meas f → Meas g → Borel (λ b → Below (f (lift b)) (g (lift b)))
    below {f} {g} mf mg = all-enum (λ q b → mem (f (lift b)) q → mem (g (lift b)) q)
      (λ q → resp (λ b → either b q , split b q) (union₂ (compl (mf q)) (mg q)))
      where
      either : ∀ b q → (mem (f (lift b)) q → ⊥) ⊎ mem (g (lift b)) q → mem (f (lift b)) q → mem (g (lift b)) q
      either b q (inj₁ no) m = ⊥-elim (no m)
      either b q (inj₂ y) _ = y

      split : ∀ b q → (mem (f (lift b)) q → mem (g (lift b)) q) → (mem (f (lift b)) q → ⊥) ⊎ mem (g (lift b)) q
      split b q h = pick (lemOf lem₁ (mem (f (lift b)) q))
        where
        pick : mem (f (lift b)) q ⊎ (mem (f (lift b)) q → ⊥) → (mem (f (lift b)) q → ⊥) ⊎ mem (g (lift b)) q
        pick (inj₁ m) = inj₂ (h m)
        pick (inj₂ no) = inj₁ no

    equal : ∀ {f g : R₁ → Cut} → Meas f → Meas g →
      Borel (λ b → Below (f (lift b)) (g (lift b)) × Below (g (lift b)) (f (lift b)))
    equal mf mg = inter₂ (below mf mg) (below mg mf)

  -- the value of the entry (k , l) at its point, 0 elsewhere
  entry : ℕ → ℕ → Hom S X WQ
  entry k l = record
    { map = record { to = λ x → tv k l x (decide k l x) ; cong = λ {x} {y} e → tv-cong k l x y _ _ e }
    ; map-random = λ {α} mα → LS-ind (value k l)
        (equal (map-random (proj₁ (difference k l)) {α} mα) (map-random (proj₂ (difference k l)) {α} mα))
        (λ x h → tv-in k l (α ⟨$⟩ x) _ h) (λ x no → tv-out k l (α ⟨$⟩ x) _ no)
    }

  read : Hom S X WQ
  read = supH (λ k → supH (λ l → entry k l))

  private
    upper : ∀ x {b : Cut} → (∀ k l → map (entry k l) ⟨$⟩ x ≤ b) → map read ⟨$⟩ x ≤ b
    upper x h = ≤-trans (≤-reflexive (supH-pt (λ k → supH (λ l → entry k l)) x))
      (union-lub _ (λ k → ≤-trans (≤-reflexive (supH-pt (λ l → entry k l) x)) (union-lub _ (h k))))

    lower : ∀ x k l → map (entry k l) ⟨$⟩ x ≤ map read ⟨$⟩ x
    lower x k l = ≤-trans (union-ub (λ l → map (entry k l) ⟨$⟩ x) l)
      (≤-trans (≤-reflexive (sym (supH-pt (λ l → entry k l) x)))
      (≤-trans (union-ub (λ k → map (supH (λ l → entry k l)) ⟨$⟩ x) k)
        (≤-reflexive (sym (supH-pt (λ k → supH (λ l → entry k l)) x)))))

  module _ (p n : Cut) (p-fin : Bnd p) (n-fin : Bnd n) where

    z : Sg
    z = record { pos = p ; neg = n ; pos-fin = p-fin ; neg-fin = n-fin }

    private
      at-eq : ∀ k l → At k l (p , n) → z ≃ c k l
      at-eq k l h = mk≃ 0# Is-0 (+-cong (trans (sym (+T-pt⁺ point (-T constT (c k l)) (p , n)))
        (trans (at→ k l (p , n) h) (trans (+T-pt⁻ point (-T constT (c k l)) (p , n)) (+-comm n (pos (c k l)))))) refl)

      eq-at : ∀ k l → z ≃ c k l → At k l (p , n)
      eq-at k l (mk≃ e fin h) = →at k l (p , n) (trans (+T-pt⁺ point (-T constT (c k l)) (p , n))
        (trans (≤-antisym (cancel-bnd-⊑ {e} (bnd-rat e fin) (≤-reflexive both)) (cancel-bnd-⊑ {e} (bnd-rat e fin) (≤-reflexive (sym both))))
          (sym (+T-pt⁻ point (-T constT (c k l)) (p , n)))))
        where
        both : e + (p + neg (c k l)) ≈ e + (n + pos (c k l))
        both = trans (+-comm e _) (trans h (trans (+-cong (+-comm (pos (c k l)) n) refl) (+-comm _ e)))

      -- equal signed values that are ≥ 0 have equal values in [0, ∞]
      values : ∀ k l k′ l′ → w k l ≃ w k′ l′ → value k l ≈ value k′ l′
      values k l k′ l′ (mk≃ e fin h) = ≤-antisym (cancel-bnd-⊑ {d} (bnd-rat d d-fin) (≤-reflexive both))
        (cancel-bnd-⊑ {d} (bnd-rat d d-fin) (≤-reflexive (sym both)))
        where
        a = neg (w k l)
        b = neg (w k′ l′)
        d = (a + b) + e
        d-fin : Bnd d
        d-fin = Is-+ (Is-+ (neg-fin (w k l)) (neg-fin (w k′ l′))) fin

        both : d + value k l ≈ d + value k′ l′
        both = trans (shuffle a b e (value k l)) (trans (+-cong (+-cong (value+ k l) refl) refl)
          (trans h (trans (+-cong (+-cong (sym (value+ k′ l′)) refl) refl) (sym (shuffle′ a b e (value k′ l′))))))
          where
          shuffle : ∀ a b e v → ((a + b) + e) + v ≈ ((a + v) + b) + e
          shuffle = N.solve 4 (λ a b e v → ((a N.:+ b) N.:+ e) N.:+ v N.:= ((a N.:+ v) N.:+ b) N.:+ e) refl
          shuffle′ : ∀ a b e v → ((a + b) + e) + v ≈ ((b + v) + a) + e
          shuffle′ = N.solve 4 (λ a b e v → ((a N.:+ b) N.:+ e) N.:+ v N.:= ((b N.:+ v) N.:+ a) N.:+ e) refl

    read-at : ∀ k l → z ≃ c k l → map read ⟨$⟩ (p , n) ≈ value k l
    read-at k l h = ≤-antisym (upper (p , n) each)
      (≤-trans (≤-reflexive (sym (tv-in k l (p , n) _ (eq-at k l h)))) (lower (p , n) k l))
      where
      each : ∀ k′ l′ → map (entry k′ l′) ⟨$⟩ (p , n) ≤ value k l
      each k′ l′ = pick (decide k′ l′ (p , n))
        where
        pick : (d : At k′ l′ (p , n) ⊎ (At k′ l′ (p , n) → ⊥)) → tv k′ l′ (p , n) d ≤ value k l
        pick (inj₂ _) = 0-least
        pick (inj₁ h′) = ≤-reflexive (values k′ l′ k l (same k′ l′ k l (≃-trans (≃-sym (at-eq k′ l′ h′)) h)))

    read-off : (∀ k l → z ≃ c k l → ⊥) → map read ⟨$⟩ (p , n) ≈ 0#
    read-off no = ≤-antisym (upper (p , n) (λ k l → ≤-reflexive
      (tv-out k l (p , n) _ (λ h → no k l (at-eq k l h))))) 0-least

  -- the function is finite everywhere if the values are at most 2
  read-fin : (∀ k l → ((1S +S 1S) <S w k l) → ⊥) → ∀ x → Bnd (map read ⟨$⟩ x)
  read-fin small x = proj₁ two-fin , ≤-trans (upper x each) (proj₂ two-fin)
    where
    two : Cut
    two = pos (1S +S 1S)

    two-fin : Bnd two
    two-fin = Is-+ Is-1 Is-1

    value≤ : ∀ k l → value k l ≤ two
    value≤ k l = cancel-bnd-⊑ {neg (w k l)} (bnd-rat _ (neg-fin (w k l)))
      (≤-trans (≤-reflexive (value+ k l)) (≤-trans (≤-reflexive (sym (trans (+-cong refl (+-identityˡ 0#)) (+-identityʳ _))))
        (≤-trans (≤S-cancel (≤S-stable (small k l))) (≤-reflexive (+-comm two (neg (w k l)))))))

    each : ∀ k l → map (entry k l) ⟨$⟩ x ≤ two
    each k l = pick (decide k l x)
      where
      pick : (d : At k l x ⊎ (At k l x → ⊥)) → tv k l x d ≤ two
      pick (inj₁ _) = value≤ k l
      pick (inj₂ _) = 0-least
