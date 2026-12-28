{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- A small training loss on sets of size M gives a head within e of the
-- marginal ratios on every set (step 2 of B22).  set-loss has the type
-- SetLoss of Stats.Pairs.HiddenStatements.
--
-- Route.  That of Stats.Pairs.Small, with the log-weights of a data set in
-- place of those of a pair: at a set where the hypotheses hold,
-- ratio-square gives c error² ≤ 16 KL, and mean-to-uniform does the rest.
-- i and j are given, so no cover of the parameters is needed.
------------------------------------------------------------------------

open import QBS.Classical using (LEM₁; lemOf)

module Stats.Pairs.HiddenLoss (lem₁ : LEM₁) where

open import Data.Fin.Base using (Fin)
open import Data.Nat.Base using (ℕ; suc)
open import Data.Product.Base using (_×_; _,_; proj₁; proj₂)
open import Function.Bundles using (_⟨$⟩_)

open import QBS.Core
open import QBS.Analysis.Lebesgue using (module Lebesgue)
open import QBS.Analysis.Omega using (module OmegaSemiring)
open import QBS.Analysis.SgLinAlg using (module SgLinAlg)
open import QBS.Analysis.SignedOmega using (module Bounded)
open import QBS.Continuous.ExpWeight using (module ExpWeight)
open import QBS.Continuous.Product using (module Product)
open import QBS.Continuous.Sample using (S)
open import QBS.Continuous.SFinite using (module SFinite)
open import QBS.Continuous.SFiniteReweight using (module SFiniteReweight)
open import QBS.Continuous.SignedOrderTotal using (module SignedOrderTotal)
open import QBS.Continuous.SignedTest using (module SignedTest)
open import QBS.Continuous.Weights using (module Weights)
open import QBS.Reals.EmbeddingSize using (module EmbeddingSizeReals)
open import QBS.Reals.SignedInstance using (module SignedInstance)

open Lebesgue (lemOf lem₁) using (A)
open OmegaSemiring A using (_≈_; _≤_; _*_; 0#; refl; sym; trans; *-mono; ≤-trans; ≤-reflexive)
open Bounded A using (Sg; _≃_; _+S_; _*S_; -S_; 0S; 1S; signedRing)
open SgLinAlg signedRing using (Vec)
open Weights (lemOf lem₁) using (WQ; constW)
open SFinite (lemOf lem₁) using (XW; ∫ᴹ; module C)
open SFiniteReweight (lemOf lem₁) using (mulH)
open Product (lemOf lem₁) using (cmul)
open SignedTest lem₁ using (SgT; FinT; FinTs)
open SignedOrderTotal lem₁ using (≤S-stable; ≃⇒≤S)
open EmbeddingSizeReals lem₁ using (isNaturalExp)
open SignedInstance lem₁ using () renaming (isOrderedHeytingField to F; isPseudoOrderedLattice to L)
open Hom using (map)
open QBS using () renaming (∣_∣ to Pt)

open import Data.Real.Abstract.Field.Structures using (module IsOrderedHeytingField)
open IsOrderedHeytingField F using (_-_; isCommutativeRing) renaming (_≤_ to _≤F_; refl to refl-S; sym to sym-S;
  trans to trans-S; +-cong to +S-cong; -‿cong to -S-cong; *-cong to *S-cong; *-assoc to *S-assoc;
  <⇒≤ to <S⇒≤S; 0<1 to 0<1F; ≤-respˡ-≈ to ≤F-respˡ; <-respˡ-≈ to <S-respˡ)
open import Data.Real.Abstract.Field.Properties F using (0≤+0≤)
open import Data.Real.Abstract.Field.Abs F L using (∣_∣; 0≤*0≤)

open import Algebra.Bundles using (CommutativeRing)
open import Level using () renaming (suc to lsuc; zero to 0ℓ)

open import UAT.Pairs.SmallStatements F L isNaturalExp
  using (four; sixteen; posterior; logodds; mean; ExpSquare; Normalises)
open import UAT.Pairs.SmallSquare F L isNaturalExp using (ratio-square; posteriors; cancel)

open import Stats.Pairs.LossBase lem₁ using (Val; val-*; val-le; nn; nn-val; exp-square-F)
open import Stats.Pairs.SmallStatements lem₁ using (Dominated)
open import Stats.Pairs.SmallUniform lem₁ using (mean-to-uniform)
open import Stats.Pairs.SmallPosterior lem₁ using (log-evidence)
open import Stats.Pairs.HiddenStatements lem₁

private
  CR : CommutativeRing (lsuc 0ℓ) (lsuc 0ℓ)
  CR = record { isCommutativeRing = isCommutativeRing }

open import Data.Real.Abstract.Solver.Ring CR using (solve; _:+_; :-_; _:=_)

private
  expsq : ExpSquare
  expsq t high = exp-square-F t (≤S-stable high)

  0≤two : 0S ≤F (1S +S 1S)
  0≤two = 0≤+0≤ (<S⇒≤S 0<1F) (<S⇒≤S 0<1F)

  0≤sixteen : 0S ≤F sixteen
  0≤sixteen = 0≤*0≤ (0≤+0≤ 0≤two 0≤two) (0≤+0≤ 0≤two 0≤two)

  -- the prior weights cancel in a ratio of the errors
  drop : ∀ ai aj ℓi ℓj hi hj →
    ((ℓi - ℓj) - (hi - hj)) ≃ (((ai +S ℓi) - (aj +S ℓj)) - ((ai +S hi) - (aj +S hj)))
  drop = solve 6 (λ ai aj li lj hi hj → (li :+ (:- lj)) :+ (:- (hi :+ (:- hj)))
                   := ((ai :+ li) :+ (:- (aj :+ lj))) :+ (:- ((ai :+ hi) :+ (:- (aj :+ hj))))) refl-S

module _ {Ψ : QBS S} {n k : ℕ}
         (η : Fin n → Fin k → SgT Ψ) (A-stat : Fin n → SgT Ψ)
         (finη : ∀ i → FinTs (η i)) (finA : ∀ i → FinT (A-stat i))
         (ρ : Fin n → C.Pre (XW Ψ)) (α : Fin n → Sg)
         {δ} {D : Set δ} (t : D → Vec k) (d′ : ℕ) (tω : D → Vec (suc d′))
         {M : ℕ} (ℓ : (Fin M → D) → Fin n → Sg) (h : Vec (suc d′) → Fin n → Sg)
         (𝒯 : QBS S) (draws : Pt 𝒯 → Fin M → D) (Q : C.Pre (XW 𝒯)) where

  set-loss : SetLoss η A-stat finη finA ρ α t d′ tω ℓ h 𝒯 draws Q
  set-loss c e b κ kl (hresp , 0≤c , 0≤b , (bad , null , good) , kl-is , balls) 0≤κ mean-loss strict =
    hresp , close
    where
    err : (Fin M → D) → Fin n → Fin n → Sg
    err = error η A-stat finη finA ρ α t d′ tω ℓ h

    tr gs : (Fin M → D) → Fin n → Sg
    tr = truth η A-stat finη finA ρ α t d′ tω ℓ h
    gs = guess η A-stat finη finA ρ α t d′ tω ℓ h

    sixteen-val : Val sixteen (nn sixteen)
    sixteen-val = nn-val sixteen (≤S-stable 0≤sixteen)

    G : Hom S 𝒯 WQ
    G = mulH {𝒯} (constW {𝒯} (nn sixteen)) kl

    integral : ∫ᴹ {𝒯} Q G ≤ nn (sixteen *S κ)
    integral = ≤-trans (≤-reflexive (cmul Q (nn sixteen) kl))
      (≤-trans (*-mono (nn sixteen) mean-loss)
        (val-le {sixteen *S κ} {sixteen *S κ} (val-* {sixteen} {κ} sixteen-val (nn-val κ (≤S-stable 0≤κ)))
          (nn-val (sixteen *S κ) (≤S-stable (0≤*0≤ 0≤sixteen 0≤κ))) (≃⇒≤S {sixteen *S κ} {sixteen *S κ} refl-S)))

    abstract
      dominated : ∀ i j → Dominated Q (λ y → err (draws y) i j) c bad G
      dominated i j y zero-bad =
        sixteen *S mean p l ,
        val-* {sixteen} {mean p l} sixteen-val (kl-is y u v hu hv) ,
        ≤F-respˡ (*S-cong refl-S (*S-cong (sym-S same) (sym-S same)))
          (ratio-square expsq p l (posteriors as bs u v hu hv) (λ m → proj₂ (good y zero-bad u v hu hv m))
             c 0≤c (λ m → proj₁ (good y zero-bad u v hu hv m)) i j)
        where
        as bs : Fin n → Sg
        as = tr (draws y)
        bs = gs (draws y)

        u v : Sg
        u = proj₁ (log-evidence as i)
        v = proj₁ (log-evidence bs i)

        hu : Normalises as u
        hu = proj₂ (log-evidence as i)
        hv : Normalises bs v
        hv = proj₂ (log-evidence bs i)

        p l : Fin n → Sg
        p = posterior as u
        l = logodds as u bs v

        same : err (draws y) i j ≃ (l i - l j)
        same = trans-S (drop (α i) (α j) (ℓ (draws y) i) (ℓ (draws y) j)
                             (h (pool η A-stat finη finA ρ α t d′ tω (draws y)) i)
                             (h (pool η A-stat finη finA ρ α t d′ tω (draws y)) j))
                       (sym-S (cancel as bs u v i j))

    close : ∀ ys i j → ∣ err ys i j ∣ ≤F e
    close ys i j =
      mean-to-uniform Q (λ y → err (draws y) i j) (err ys i j) c e b (sixteen *S κ) 0≤c 0≤b
        (0≤*0≤ 0≤sixteen 0≤κ) bad G (proj₁ (balls ys i j)) null (dominated i j) integral (proj₂ (balls ys i j))
        (<S-respˡ (*S-assoc four sixteen κ) strict)
