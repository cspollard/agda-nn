{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- From a head at size M back to the statistic (steps 3 and 4 of B22).
-- head-near has the type HeadNear of Stats.Pairs.HiddenStatements.
--
-- Route.  Data sets of size M with equal pools have the same head, so
-- their marginal ratios are within 2 e, and by strong minimality each
-- coordinate of Σ t within w.  That is a defect w of each coordinate of t,
-- and UAT.Pairs.TuplesStable turns it into an affine function of tω.
------------------------------------------------------------------------

open import QBS.Classical using (LEM₁; lemOf)

module Stats.Pairs.HiddenNear (lem₁ : LEM₁) where

open import Algebra.Bundles using (CommutativeRing)
open import Data.Fin.Base using (Fin; toℕ)
open import Data.Fin.Properties using (toℕ<n)
open import Data.Nat.Base using (ℕ; suc; _+_) renaming (_<_ to _<ℕ_; _≤_ to _≤ℕ_)
open import Data.Vec.Base using () renaming (replicate to constant)
open import Data.Product.Base using (Σ-syntax; _×_; _,_; proj₁; proj₂)
open import Level using () renaming (suc to lsuc; zero to 0ℓ)

open import QBS.Core
open import QBS.Analysis.ExpFamAlg using (module ExpFamAlg)
open import QBS.Analysis.Lebesgue using (module Lebesgue)
open import QBS.Analysis.SgLinAlg using (module SgLinAlg)
open import QBS.Analysis.SignedOmega using (module Bounded)
open import QBS.Continuous.Sample using (S)
open import QBS.Continuous.SFinite using (module SFinite)
open import QBS.Continuous.SignedOrderTotal using (module SignedOrderTotal)
open import QBS.Continuous.SignedTest using (module SignedTest)
open import QBS.Reals.SignedInstance using (module SignedInstance)

open Lebesgue (lemOf lem₁) using (A)
open Bounded A using (Sg; _≃_; _+S_; _*S_; -S_; signedRing)
open SgLinAlg signedRing using (Vec; _·_) renaming (Σ to ΣS; Σ-cong to ΣS-cong)
open ExpFamAlg signedRing using (sumV)
open SFinite (lemOf lem₁) using (module C; XW)
open SignedTest lem₁ using (SgT; FinT; FinTs)
open SignedOrderTotal lem₁ using (_<S_)
open SignedInstance lem₁
  using (isArchimedean) renaming (isOrderedHeytingField to F; isPseudoOrderedLattice to L)

open import Data.Real.Abstract.Field.Structures using (module IsOrderedHeytingField)
open IsOrderedHeytingField F using (_-_; isCommutativeRing) renaming (_≤_ to _≤F_; refl to refl-S; sym to sym-S;
  trans to trans-S; +-cong to +S-cong; -‿cong to -S-cong; *-cong to *S-cong; ≤-respˡ-≈ to ≤F-respˡ)
open import Data.Real.Abstract.Field.Abs F L using (∣_∣; ∣∣≤-resp-≈; ∣-∣-tri; ∣x-y∣≈∣y-x∣)
open import Data.Real.Abstract.Series.Base F L using (Σ[<_]_)

open import UAT.Base F L using (Point)
open import UAT.Pairs.Connected F L using (JoinedToBox)
open import UAT.Pairs.Tuples F L using (tuple-sum)
open import UAT.Pairs.StableStatements F L using (Defect; Filled; InBox; steps)
open import UAT.Pairs.TuplesStable F L using (tupleEps; tuple-value)
open import UAT.Pairs.HiddenNearAlgebra F L using (near-coordinates)

open import Stats.Pairs.Coordinates lem₁ using (ext; res; ext-toℕ; ≡⇒≃; Σ-fin; Σ-ext)
open import Stats.Pairs.HiddenStatements lem₁

private
  CR : CommutativeRing (lsuc 0ℓ) (lsuc 0ℓ)
  CR = record { isCommutativeRing = isCommutativeRing }

open import Data.Real.Abstract.Solver.Ring CR using (solve; _:+_; :-_; _:=_)

private
  -- two errors at most e: the gaps are within 2 e
  two-errors : ∀ (g g′ q q′ e : Sg) → q ≃ q′ → ∣ g - q ∣ ≤F e → ∣ g′ - q′ ∣ ≤F e → ∣ g - g′ ∣ ≤F (e +S e)
  two-errors g g′ q q′ e same one two = ∣-∣-tri one
    (∣∣≤-resp-≈ (+S-cong (sym-S same) refl-S)
      (≤F-respˡ (∣x-y∣≈∣y-x∣ g′ q′) two))

  -- the residual after c + ⟨ w , ext z ⟩, in the field's operations, is the
  -- error after c + ⟨ w , z ⟩.  Over variables: at the instance Agda is slow
  -- to compare these terms.
  to-vec : ∀ {e e′} {D : Set e} {I : Set e′} {d} (f : D → I → Sg) (c : I → Sg) (w : I → ℕ → Sg)
    (z : D → Vec d) (ζ : Sg) →
    (∀ x a → ∣ f x a - (c a +S (Σ[< d ] (λ i → w a i *S ext (z x) i))) ∣ ≤F ζ) →
    ∀ x a → ∣ f x a - (c a +S (res (w a) · z x)) ∣ ≤F ζ
  to-vec f c w z ζ close x a =
    ∣∣≤-resp-≈ (+S-cong refl-S (-S-cong (+S-cong refl-S (Σ-ext (w a) (z x))))) (close x a)

-- Everything a variable: with the module parameters of the statements in
-- these types Agda takes minutes to compare them.
private
  abstract
    defects : ∀ {δ} {D : Set δ} {n k d′ M : ℕ} (t : D → Vec k) (tω : D → Vec (suc d′))
      (ℓ : (Fin M → D) → Fin n → Sg) (h : Vec (suc d′) → Fin n → Sg) (e w : Sg) →
      (∀ z z′ → (∀ j → z j ≃ z′ j) → ∀ i → h z i ≃ h z′ i) →
      (∀ xs i j → ∣ (ℓ xs i - ℓ xs j) - (h (sumV (λ m → tω (xs m))) i - h (sumV (λ m → tω (xs m))) j) ∣ ≤F e) →
      (∀ xs ys → (∀ i j → ∣ (ℓ xs i - ℓ xs j) - (ℓ ys i - ℓ ys j) ∣ ≤F (e +S e)) →
         ∀ a → ∣ sumV (λ m → t (xs m)) a - sumV (λ m → t (ys m)) a ∣ ≤F w) →
      ∀ a → Defect (suc d′) (λ x → ext (tω x)) (λ x → t x a) M w
    defects {D = D} {d′ = d′} {M = M} t tω ℓ h e w resp close minimal a xs ys equal =
      ∣∣≤-resp-≈ (sym-S (+S-cong (coords xs) (-S-cong (coords ys)))) (minimal (on xs) (on ys) gaps a)
      where
      on : (ℕ → D) → Fin M → D
      on v m = v (toℕ m)

      coords : ∀ v → (Σ[< M ] (λ m → t (v m) a)) ≃ sumV (λ m → t (on v m)) a
      coords v = Σ-fin M (λ m → t (v m) a)

      coord : ∀ (v : ℕ → D) j → (Σ[< M ] (λ m → ext (tω (v m)) (toℕ j))) ≃ sumV (λ m → tω (on v m)) j
      coord v j = trans-S (Σ-fin M (λ m → ext (tω (v m)) (toℕ j)))
        (ΣS-cong M (λ m → ≡⇒≃ (ext-toℕ (tω (on v m)) j)))

      pools : ∀ j → sumV (λ m → tω (on xs m)) j ≃ sumV (λ m → tω (on ys m)) j
      pools j = trans-S (sym-S (coord xs j)) (trans-S (equal (toℕ j) (toℕ<n j)) (coord ys j))

      heads : ∀ i → h (sumV (λ m → tω (on xs m))) i ≃ h (sumV (λ m → tω (on ys m))) i
      heads = resp (sumV (λ m → tω (on xs m))) (sumV (λ m → tω (on ys m))) pools

      gaps : ∀ i j → ∣ (ℓ (on xs) i - ℓ (on xs) j) - (ℓ (on ys) i - ℓ (on ys) j) ∣ ≤F (e +S e)
      gaps i j = two-errors (ℓ (on xs) i - ℓ (on xs) j) (ℓ (on ys) i - ℓ (on ys) j)
        (h (sumV (λ m → tω (on xs m))) i - h (sumV (λ m → tω (on xs m))) j)
        (h (sumV (λ m → tω (on ys m))) i - h (sumV (λ m → tω (on ys m))) j)
        e (+S-cong (heads i) (-S-cong (heads j))) (close (on xs) i j) (close (on ys) i j)

    assemble : ∀ {δ} {D : Set δ} {k : ℕ} (d′ : ℕ) (t : D → Vec k) (tω : D → Vec (suc d′))
      (m′ J M : ℕ) (w : Sg) (l u : Point) → (∀ i → i <ℕ suc d′ → l i <S u i) →
      (∀ a → Filled d′ (tuple-sum (suc d′) (λ x → ext (tω x)) (suc m′)) (tuple-value (λ x → t x a)) l u) →
      (∀ a → Σ[ B ∈ Sg ] (∀ v → InBox d′ (tuple-sum (suc d′) (λ x → ext (tω x)) (suc m′))
         (tuple-value (λ x → t x a)) l u v → ∣ tuple-value (λ x → t x a) v ∣ ≤F B)) →
      (joined : JoinedToBox (suc d′) (tuple-sum (suc d′) (λ x → ext (tω x)) (suc m′)) l u) →
      (∀ x → steps (proj₂ (proj₂ (joined (constant (suc m′) x)))) ≤ℕ J) →
      (suc m′ + suc m′) ≤ℕ M → (∀ a → Defect (suc d′) (λ x → ext (tω x)) (λ x → t x a) M w) →
      Σ[ b ∈ Vec k ] Σ[ W ∈ (Fin k → Vec (suc d′)) ]
        (∀ x a → ∣ t x a - (b a +S (W a · tω x)) ∣ ≤F tupleEps d′ m′ J w)
    assemble d′ t tω m′ J M w l u l<u fill bounded joined short large defect =
      from (near-coordinates isArchimedean d′ (λ x → ext (tω x)) t m′ J M w l u l<u fill bounded joined short
              large defect)
      where
      from : Σ[ b ∈ (Fin _ → Sg) ] Σ[ s ∈ (Fin _ → Point) ]
               (∀ x a → ∣ t x a - (b a +S (Σ[< suc d′ ] (λ i → s a i *S ext (tω x) i))) ∣ ≤F tupleEps d′ m′ J w) →
             Σ[ b ∈ Vec _ ] Σ[ W ∈ (Fin _ → Vec (suc d′)) ]
               (∀ x a → ∣ t x a - (b a +S (W a · tω x)) ∣ ≤F tupleEps d′ m′ J w)
      from (b , s , close) = b , (λ a → res (s a)) , to-vec t b s tω (tupleEps d′ m′ J w) close

module _ {Ψ : QBS S} {n k : ℕ}
         (η : Fin n → Fin k → SgT Ψ) (A-stat : Fin n → SgT Ψ)
         (finη : ∀ i → FinTs (η i)) (finA : ∀ i → FinT (A-stat i))
         (ρ : Fin n → C.Pre (XW Ψ)) (α : Fin n → Sg)
         {δ} {D : Set δ} (t : D → Vec k) (d′ : ℕ) (tω : D → Vec (suc d′))
         {M : ℕ} (ℓ : (Fin M → D) → Fin n → Sg) (h : Vec (suc d′) → Fin n → Sg) where

  head-near : HeadNear η A-stat finη finA ρ α t d′ tω ℓ h
  head-near e w (resp , close) minimal m′ J (l , u , l<u , fill , bounded , joined , short) large =
    assemble d′ t tω m′ J M w l u l<u fill bounded joined short large
      (defects t tω ℓ h e w resp close minimal)
