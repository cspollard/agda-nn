{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- Iid of Stats.Pairs.QualityStatements: each block of M data, with θ, has
-- the law of size M.  At each (θ , ψ) the data are independent with one
-- law of mass 1, so those outside the block integrate to 1: the block of
-- prodⁿ (B M) has the law prodⁿ M.  Integrating (θ , ψ) out gives it for
-- the laws of (θ , data), and Represents carries it to the expectations.
------------------------------------------------------------------------

open import QBS.Classical using (LEM₁; lemOf)

module Stats.Pairs.QualityIid (lem₁ : LEM₁) where

open import Data.Fin.Base using (Fin; zero; suc)
open import Data.Nat.Base using (ℕ; zero; suc) renaming (_+_ to _+ℕ_; _*_ to _*ℕ_)
open import Data.Product.Base using (_×_; _,_; proj₁; proj₂)
open import Function.Bundles using (_⟨$⟩_)
open import Relation.Binary.PropositionalEquality.Core using (_≡_; cong; subst)
  renaming (refl to ≡-refl; sym to ≡-sym)

open import QBS.Core
open import QBS.Limits using (_×Q_; fstQ; sndQ; pairQ; !Q)
open import QBS.Analysis.Lebesgue using (module Lebesgue)
open import QBS.Analysis.Omega using (module OmegaSemiring)
open import QBS.Analysis.Signed using (SubSemiring)
open import QBS.Analysis.SignedOmega using (module Bounded)
open import QBS.Continuous.ExpWeight using (module ExpWeight)
open import QBS.Continuous.FinProd using (module FinProd)
open import QBS.Continuous.Product using (module Product)
open import QBS.Continuous.Sample using (S)
open import QBS.Continuous.SFinite using (module SFinite)
open import QBS.Continuous.SFiniteStrong using (module SFiniteStrong)
open import QBS.Continuous.SignedExpect using (module SignedExpect)
open import QBS.Continuous.SignedTest using (module SignedTest)
open import QBS.Continuous.SignedTransport using (module SignedTransport)
open import QBS.Continuous.Weights using (module Weights)
open import QBS.Inference.CondIID using (module CondIID)
open import QBS.Reals.SignedInstance using (module SignedInstance)

open Lebesgue (lemOf lem₁) using (A)
open OmegaSemiring A using (_≈_; _*_; _+_; 1#; 0#; refl; sym; trans; *-cong; +-cong; *-identityˡ; *-identityʳ)
open Bounded A using (Sg; _≃_; mk≃; finite)
open SubSemiring finite using (Is-0)
open Weights (lemOf lem₁) using (WQ; constW)
open SFinite (lemOf lem₁) using (XW; TQ; ∫ᴹ; ∫ᴹ-cong; ∫ᴹ-η; _≈ᴹ_; mapM; ∫ᴹ-map; module C)
open SFiniteStrong (lemOf lem₁) using (fixH)
open Product (lemOf lem₁) using (prodPre; intR; intR-pt; ∫-prod′)
open FinProd lem₁ using (ΠQ; prodⁿ; mass-prodⁿ)
open SignedTest lem₁ using (SgT; FinT; _∘T_; FinT-∘T)
open ExpWeight lem₁ using (atSg)
open SignedExpect lem₁ using (Int; Ex; bnd≈)
open SignedTransport lem₁ using (Int-map; Ex-map)
open CondIID lem₁ using (jointM; ∫-constW)
open SignedInstance lem₁ using () renaming (isOrderedHeytingField to F; isPseudoOrderedLattice to L)
open Hom using (map)
open QBS using () renaming (∣_∣ to Pt)

open import Data.Real.Abstract.Field.Structures using (module IsOrderedHeytingField)
open IsOrderedHeytingField F using () renaming (refl to refl-≃; sym to sym-≃; trans to trans-≃)
open import UAT.Pairs.ScalingStatements F L using (Expectation)
open import UAT.Pairs.FeatureStatements F L using (Copies)

open import Stats.Pairs.AverageStatements lem₁ using (DN)
open import Stats.Pairs.NearLinearDensity lem₁ using (atSg-∘T)
open import Stats.Pairs.QualityLaw lem₁
open import Stats.Pairs.QualityStatements lem₁

------------------------------------------------------------------------
-- The blocks as morphisms, and their laws under independent data

module _ {D : QBS S} where

  private
    DNᴰ : ℕ → QBS S
    DNᴰ n = ΠQ n (λ _ → D)

  takeH : ∀ m n → Hom S (DNᴰ (m +ℕ n)) (DNᴰ m)
  takeH zero    n = !Q S
  takeH (suc m) n = pairQ S (fstQ S {D} {DNᴰ (m +ℕ n)}) (_∘H_ S (takeH m n) (sndQ S {D} {DNᴰ (m +ℕ n)}))

  dropH : ∀ m n → Hom S (DNᴰ (m +ℕ n)) (DNᴰ n)
  dropH zero    n = idH S
  dropH (suc m) n = _∘H_ S (dropH m n) (sndQ S {D} {DNᴰ (m +ℕ n)})

  blockH : ∀ B M → Fin B → Hom S (DNᴰ (B *ℕ M)) (DNᴰ M)
  blockH (suc B) M zero    = takeH M (B *ℕ M)
  blockH (suc B) M (suc b) = _∘H_ S (blockH B M b) (dropH M (B *ℕ M))

  takeH-is : ∀ m n xs → map (takeH m n) ⟨$⟩ xs ≡ take {D} m n xs
  takeH-is zero    n xs       = ≡-refl
  takeH-is (suc m) n (x , xs) = cong (x ,_) (takeH-is m n xs)

  dropH-is : ∀ m n xs → map (dropH m n) ⟨$⟩ xs ≡ drop {D} m n xs
  dropH-is zero    n xs       = ≡-refl
  dropH-is (suc m) n (x , xs) = dropH-is m n xs

  blockH-is : ∀ B M b xs → map (blockH B M b) ⟨$⟩ xs ≡ block {D} B M b xs
  blockH-is (suc B) M zero    xs = takeH-is M (B *ℕ M) xs
  blockH-is (suc B) M (suc b) xs = subst (λ z → map (blockH B M b) ⟨$⟩ (map (dropH M (B *ℕ M)) ⟨$⟩ xs) ≡ block {D} B M b z)
    (dropH-is M (B *ℕ M) xs) (blockH-is B M b (map (dropH M (B *ℕ M)) ⟨$⟩ xs))

  module _ (P : C.Pre (XW D)) (mass : ∫ᴹ {D} P (constW {D} 1#) ≈ 1#) where

    private
      Pⁿ : ∀ n → C.Pre (XW (DNᴰ n))
      Pⁿ n = prodⁿ n (λ _ → D) (λ _ → P)

      -- a constant under a law of mass 1
      const₁ : ∀ c → ∫ᴹ {D} P (constW {D} c) ≈ c
      const₁ c = trans (∫-constW {D} P c) (trans (*-cong refl mass) (*-identityʳ _))

      constⁿ : ∀ n c → ∫ᴹ {DNᴰ n} (Pⁿ n) (constW {DNᴰ n} c) ≈ c
      constⁿ n c = trans (∫-constW {DNᴰ n} (Pⁿ n) c)
        (trans (*-cong refl (mass-prodⁿ n (λ _ → D) (λ _ → P) (λ _ → mass))) (*-identityʳ _))

      -- the first datum outside
      first : ∀ n (h : Hom S (DNᴰ (suc n)) WQ) (k : Hom S D WQ) →
        (∀ x → ∫ᴹ {DNᴰ n} (Pⁿ n) (fixH {D} {DNᴰ n} x h) ≈ map k ⟨$⟩ x) →
        ∫ᴹ {DNᴰ (suc n)} (Pⁿ (suc n)) h ≈ ∫ᴹ {D} P k
      first n h k e = trans (∫-prod′ {D} {DNᴰ n} P (Pⁿ n) h)
        (∫ᴹ-cong {D} P {intR {D} {DNᴰ n} (Pⁿ n) h} {k} (λ x → trans (intR-pt {D} {DNᴰ n} (Pⁿ n) h x) (e x)))

    abstract
      ∫take : ∀ m n (g : Hom S (DNᴰ m) WQ) →
        ∫ᴹ {DNᴰ (m +ℕ n)} (Pⁿ (m +ℕ n)) (_∘H_ S g (takeH m n)) ≈ ∫ᴹ {DNᴰ m} (Pⁿ m) g
      ∫take zero n g = trans (∫ᴹ-cong {DNᴰ n} (Pⁿ n) {_∘H_ S g (takeH zero n)} {constW {DNᴰ n} (map g ⟨$⟩ _)} (λ _ → refl))
        (trans (constⁿ n _) (sym (∫ᴹ-η {DNᴰ zero} _ g)))
      ∫take (suc m) n g = trans (first (m +ℕ n) (_∘H_ S g (takeH (suc m) n)) k
          (λ x → trans (∫ᴹ-cong {DNᴰ (m +ℕ n)} (Pⁿ (m +ℕ n))
                    {fixH {D} {DNᴰ (m +ℕ n)} x (_∘H_ S g (takeH (suc m) n))}
                    {_∘H_ S (fixH {D} {DNᴰ m} x g) (takeH m n)} (λ _ → refl))
                  (trans (∫take m n (fixH {D} {DNᴰ m} x g)) (sym (intR-pt {D} {DNᴰ m} (Pⁿ m) g x)))))
        (sym (∫-prod′ {D} {DNᴰ m} P (Pⁿ m) g))
        where
        k : Hom S D WQ
        k = intR {D} {DNᴰ m} (Pⁿ m) g

      ∫drop : ∀ m n (g : Hom S (DNᴰ n) WQ) →
        ∫ᴹ {DNᴰ (m +ℕ n)} (Pⁿ (m +ℕ n)) (_∘H_ S g (dropH m n)) ≈ ∫ᴹ {DNᴰ n} (Pⁿ n) g
      ∫drop zero n g = ∫ᴹ-cong {DNᴰ n} (Pⁿ n) {_∘H_ S g (dropH zero n)} {g} (λ _ → refl)
      ∫drop (suc m) n g = trans (first (m +ℕ n) (_∘H_ S g (dropH (suc m) n)) (constW {D} c)
          (λ x → trans (∫ᴹ-cong {DNᴰ (m +ℕ n)} (Pⁿ (m +ℕ n))
                    {fixH {D} {DNᴰ (m +ℕ n)} x (_∘H_ S g (dropH (suc m) n))} {_∘H_ S g (dropH m n)} (λ _ → refl))
                  (∫drop m n g)))
        (const₁ c)
        where
        c : OmegaSemiring.Carrier A
        c = ∫ᴹ {DNᴰ n} (Pⁿ n) g

      ∫block : ∀ B M b (g : Hom S (DNᴰ M) WQ) →
        ∫ᴹ {DNᴰ (B *ℕ M)} (Pⁿ (B *ℕ M)) (_∘H_ S g (blockH B M b)) ≈ ∫ᴹ {DNᴰ M} (Pⁿ M) g
      ∫block (suc B) M zero    g = ∫take M (B *ℕ M) g
      ∫block (suc B) M (suc b) g = trans
        (∫ᴹ-cong {DNᴰ (M +ℕ B *ℕ M)} (Pⁿ (M +ℕ B *ℕ M)) {_∘H_ S g (blockH (suc B) M (suc b))}
           {_∘H_ S (_∘H_ S g (blockH B M b)) (dropH M (B *ℕ M))} (λ _ → refl))
        (trans (∫drop M (B *ℕ M) (_∘H_ S g (blockH B M b))) (∫block B M b g))

------------------------------------------------------------------------
-- PAIRS

module _ {Θ Ψ D : QBS S} (π : C.Pre (XW Θ)) (ρ : Hom S Θ (TQ Ψ)) (ν : C.Pre (XW D))
         (s : SgT (_×Q_ S (_×Q_ S Θ Ψ) D)) (fin : FinT s) where

  private
    Φ : QBS S
    Φ = _×Q_ S Θ Ψ

    μ : C.Pre (XW Φ)
    μ = jointM {Θ} {Ψ} π ρ

    Atⁿ : ℕ → QBS S
    Atⁿ = At {Θ} {Ψ} {D} π ρ ν s fin

    lawⁿ : ∀ n → C.Pre (XW (Atⁿ n))
    lawⁿ = law {Θ} {Ψ} {D} π ρ ν s fin

  -- (θ , xs) ↦ (θ , block b xs)
  blockAt : ∀ B M → Fin B → Hom S (Atⁿ (B *ℕ M)) (Atⁿ M)
  blockAt B M b = pairQ S (fstQ S {Θ} {DN {Φ} {D} (B *ℕ M)})
    (_∘H_ S (blockH {D} B M b) (sndQ S {Θ} {DN {Φ} {D} (B *ℕ M)}))

  iid : Iid {Θ} {Ψ} {D} π ρ ν s fin
  iid good B M E₁ Eᴮ rep₁ repᴮ b f ok =
    Expectation.ok-cong Eᴮ at (proj₁ inᴮ) ,
    trans-≃ (mean-cong Eᴮ (λ y → sym-≃ (at y)) (Expectation.ok-cong Eᴮ at (proj₁ inᴮ)) (proj₁ inᴮ))
      (trans-≃ (proj₂ inᴮ) (trans-≃ same (trans-≃ (sym-≃ (proj₂ in₁))
        (mean-cong E₁ val (proj₁ in₁) ok))))
    where
    mean-cong : ∀ {X : Set₁} (E : Expectation X) {g h : X → Sg} → (∀ y → g y ≃ h y) →
      Expectation.Ok E g → Expectation.Ok E h → Expectation.mean E g ≃ Expectation.mean E h
    mean-cong E {g} {h} e okg okh = ≤-antisym
      (Expectation.mean-mono E okg okh (λ y → ≤-reflexive (e y)))
      (Expectation.mean-mono E okh okg (λ y → ≤-reflexive (sym-≃ (e y))))
      where open IsOrderedHeytingField F using (≤-antisym; ≤-reflexive)

    h : Hom S (Atⁿ (B *ℕ M)) (Atⁿ M)
    h = blockAt B M b

    push : ∀ g → ∫ᴹ {Atⁿ M} (mapM {Atⁿ (B *ℕ M)} {Atⁿ M} h (lawⁿ (B *ℕ M))) g ≈ ∫ᴹ {Atⁿ M} (lawⁿ M) g
    push g = trans (∫ᴹ-map {Atⁿ (B *ℕ M)} {Atⁿ M} h (lawⁿ (B *ℕ M)) g)
      (trans (∫law π ρ ν s fin (B *ℕ M) (_∘H_ S g h))
        (trans (∫ᴹ-cong {Φ} μ {meanφ π ρ ν s fin (B *ℕ M) (_∘H_ S g h)} {meanφ π ρ ν s fin M g} at-φ)
          (sym (∫law π ρ ν s fin M g))))
      where
      at-φ : ∀ φ → map (meanφ π ρ ν s fin (B *ℕ M) (_∘H_ S g h)) ⟨$⟩ φ ≈ map (meanφ π ρ ν s fin M g) ⟨$⟩ φ
      at-φ φ = trans (meanφ-at π ρ ν s fin (B *ℕ M) (_∘H_ S g h) φ)
        (trans (∫ᴹ-cong {DN {Φ} {D} (B *ℕ M)} (dataLaw π ρ ν s fin φ (B *ℕ M))
                  {atφ π ρ ν s fin (B *ℕ M) (_∘H_ S g h) φ} {_∘H_ S (atφ π ρ ν s fin M g φ) (blockH {D} B M b)} (λ _ → refl))
          (trans (∫block {D} (datumLaw π ρ ν s fin φ) (datum-mass π ρ ν s fin φ (proj₂ good φ)) B M b (atφ π ρ ν s fin M g φ))
            (sym (meanφ-at π ρ ν s fin M g φ))))

    onlyf : _
    onlyf = Represents.only rep₁ f ok
    t : SgT (Atⁿ M)
    t = proj₁ onlyf
    ft : FinT t
    ft = proj₁ (proj₂ onlyf)
    i : Int {Atⁿ M} (lawⁿ M) t
    i = proj₁ (proj₂ (proj₂ onlyf))
    val : ∀ z → atSg t ft z ≃ f z
    val = proj₂ (proj₂ (proj₂ onlyf))

    u : SgT (Atⁿ (B *ℕ M))
    u = t ∘T h
    fu : FinT u
    fu = FinT-∘T {Atⁿ (B *ℕ M)} {Atⁿ M} {t} h ft

    i′ : Int {Atⁿ M} (mapM {Atⁿ (B *ℕ M)} {Atⁿ M} h (lawⁿ (B *ℕ M))) t
    i′ = bnd≈ {Atⁿ M} (push _) (proj₁ i) , bnd≈ {Atⁿ M} (push _) (proj₂ i)

    iu : Int {Atⁿ (B *ℕ M)} (lawⁿ (B *ℕ M)) u
    iu = Int-map h (lawⁿ (B *ℕ M)) t i′

    in₁ = Represents.into rep₁ t ft i
    inᴮ = Represents.into repᴮ u fu iu

    at : ∀ y → atSg u fu y ≃ f (proj₁ y , block {D} B M b (proj₂ y))
    at y = trans-≃ (atSg-∘T t h ft fu y) (subst (λ z → atSg t ft (map h ⟨$⟩ y) ≃ f (proj₁ y , z))
      (blockH-is {D} B M b (proj₂ y)) (val (map h ⟨$⟩ y)))

    -- Ex under the pushed law is Ex under the law of size M
    same : Ex {Atⁿ (B *ℕ M)} (lawⁿ (B *ℕ M)) u iu ≃ Ex {Atⁿ M} (lawⁿ M) t i
    same = trans-≃ (sym-≃ (Ex-map h (lawⁿ (B *ℕ M)) t i′))
      (mk≃ 0# Is-0 (+-cong (+-cong (push _) (sym (push _))) refl))
