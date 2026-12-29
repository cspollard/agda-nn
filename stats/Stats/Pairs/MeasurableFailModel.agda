{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- The model that shows that theorem-1-right (Stats.Pairs.TheoremOne)
-- needs a continuous head (UAT.md, B24d).  A is any function on Θ.
--
--   Θ           two points, true (θ = 1) and false (θ = 0); Ψ the same,
--               with ψ = true surely, and not used by the likelihood
--   data        x in [0, 1], with likelihood e^{θ x² − A θ}
--   embedder    tω x = x
--   statistic   s x = x²
--   atoms       0, 1/4, 3/4 and, for n ≥ 0, a point of level n + 1 over
--               3ⁿ⁺¹ (UAT.Pairs.AtomField); they are dense in [0, 1]
--   data sets   pairs of atoms; 𝒳 = ℕ × ℕ, sets (m , n) the atoms m, n,
--               and the law puts a positive weight on every pair
--   head        q z θ = θ (x² + y²) − 2 A θ if z = x + y for atoms x, y,
--               and −2 A θ otherwise
--   head₁       the same for one atom: θ x² − A θ if z = x
--
-- The heads are defined by cases, with excluded middle;
-- Stats.Pairs.MeasurableFailMeasurable shows that they are measurable.
-- pos-hp says that 2⁻ⁿ > 0.
------------------------------------------------------------------------

open import QBS.Classical using (LEM₁; lemOf)
open import QBS.Core
open import QBS.BoolQ using (module BoolOn)
open import QBS.Analysis.Lebesgue using (module Lebesgue)
open import QBS.Analysis.SignedOmega using (module Bounded)
open import QBS.Continuous.Sample using (S)
open import Function.Bundles using (_⟨$⟩_)
open import Relation.Binary.Bundles using (Setoid)

module Stats.Pairs.MeasurableFailModel (lem₁ : LEM₁)
  (A : Setoid.Carrier (QBS.Carrier (BoolOn.BoolQ S)) → Bounded.Sg (Lebesgue.A (lemOf lem₁))) where

open import Data.Empty using (⊥; ⊥-elim)
open import Data.Fin.Base using (Fin; zero; suc)
open import Data.Nat.Base using (ℕ; zero; suc)
open import Data.Product.Base using (Σ-syntax; _×_; _,_; proj₁; proj₂)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Data.Unit.Polymorphic.Base using (tt)
open import Level using (lift; lower; Lift)
import Level

open import QBS.Limits using (_×Q_; fstQ; 1Q)
open import QBS.Complete using (ΣQ; copairΣ)
open import QBS.Analysis.Omega using (module OmegaSemiring)
open import QBS.Analysis.SgLinAlg using (module SgLinAlg)
open import QBS.Continuous.ExpWeight using (module ExpWeight)
open import QBS.Continuous.SFinite using (module SFinite)
open import QBS.Continuous.SFiniteSum using (module SFiniteSum)
open import QBS.Continuous.Product using (module Product)
open import QBS.Continuous.SignedTest using (module SignedTest)
open import QBS.Continuous.Weights using (module Weights)
open import QBS.Inference.NuisanceStatements using (module NuisanceStatements)
open import QBS.Reals.SignedInstance using (module SignedInstance)

private
  Leb = Lebesgue.A (lemOf lem₁)

open Bounded Leb using (Sg; _+S_; _*S_; -S_; 0S; 1S; signedRing)
open OmegaSemiring Leb using (_≤_; _+_; 0#; 1#; _*_; sym; trans; +-mono; +-identityʳ; ≤-trans; ≤-reflexive)
open import QBS.Analysis.LowerReals using (module _⊑_)
open _⊑_ using (ap)
open import QBS.Continuous.SignedLog using (module SignedLog)
open import QBS.Continuous.XLog using (module XLog)
open SignedLog lem₁ using (PosQ; PosQ-one)
open XLog lem₁ using (nonpos)
import Data.Rational.Unnormalised.Properties as ℚP
open SgLinAlg signedRing using (Vec)
open ExpWeight lem₁ using (expWT)
open Weights (lemOf lem₁) using (WQ; constW)
open SFinite (lemOf lem₁) using (module C; XW; TQ)
open SFiniteSum (lemOf lem₁) using (sumPre; scalePre)
open Product (lemOf lem₁) using (prodPre)
open SignedTest lem₁ using (SgT; FinT; _∘T_)
open NuisanceStatements lem₁ using (Lik; Pt)
open BoolOn S using (BoolQ; trueQ; falseQ; constQ; ifQ)
open Hom using (map)

open SignedInstance lem₁ using () renaming (isOrderedHeytingField to F; isPseudoOrderedLattice to L)
open import Data.Real.Abstract.Field.Structures using (module IsOrderedHeytingField)
open IsOrderedHeytingField F using () renaming (_≤_ to _≤F_)

open import UAT.Pairs.AtomArithmetic using (Ix; z0; q1; q3; lv) public
open import Stats.Pairs.MeasurableFailAtoms lem₁ using (atom; atom-bounds) public
open import QBS.Analysis.Half using (module Half)
open import QBS.Analysis.Archimedean using (Arch)
open import QBS.Analysis.LowerRealsArch using (lowerRealsArch)
open Arch (lowerRealsArch (lemOf lem₁)) using (half) renaming (half+half to hh)
open Half Leb half hh using (hp; hp-zero; hp-double)
open import Stats.Pairs.Affine lem₁ using (_≤1/_)
open import Stats.Pairs.MarginalStatements lem₁ using (Prior)
open import Stats.Pairs.Theorem lem₁ using (two)

------------------------------------------------------------------------
-- Data, embedder, statistic

Data : Set₁
Data = Σ[ x ∈ Sg ] (0S ≤F x × x ≤F 1S)

value : Data → Sg
value = proj₁

tω s : Data → Vec 1
tω x _ = value x
s  x _ = value x *S value x

datum : Ix → Data
datum a = atom a , atom-bounds a

sq : Ix → Sg
sq a = atom a *S atom a

Near : ℕ → Data → Data → Set₁
Near n x y = (value y +S -S value x) ≤1/ n

------------------------------------------------------------------------
-- Likelihood

-- the signed test with the value a at true and b at false
two-valued : Sg → Sg → SgT BoolQ
two-valued a b = ifQ {WQ} (Sg.pos a) (Sg.pos b) , ifQ {WQ} (Sg.neg a) (Sg.neg b)

two-valued-fin : ∀ a b → FinT (two-valued a b)
two-valued-fin a b (inj₁ _) = Sg.pos-fin a , Sg.neg-fin a
two-valued-fin a b (inj₂ _) = Sg.pos-fin b , Sg.neg-fin b

-- θ x² − A θ
datumTest : Data → SgT BoolQ
datumTest x = two-valued ((value x *S value x) +S -S A trueQ) (-S A falseQ)

datumTest-fin : ∀ x → FinT (datumTest x)
datumTest-fin x = two-valued-fin ((value x *S value x) +S -S A trueQ) (-S A falseQ)

L-lik : Data → Lik {BoolQ} {BoolQ}
L-lik x = expWT (datumTest x ∘T fstQ S)

-- ψ = true surely
ρ : Hom S BoolQ (TQ BoolQ)
ρ = constQ {BoolQ} {TQ BoolQ} (C.ηPre {XW BoolQ} (1# , trueQ))

------------------------------------------------------------------------
-- The heads

headTest : Sg → Sg → SgT BoolQ
headTest at1 at0 = two-valued at1 at0

headFin : ∀ a b → FinT (headTest a b)
headFin = two-valued-fin

-- z is a sum of two atoms, an atom
IsPair IsAtom : Sg → Set₁
IsPair z = Lift (Level.suc Level.zero) (Σ[ a ∈ Ix ] Σ[ b ∈ Ix ] Bounded._≃_ Leb z (atom a +S atom b))
IsAtom z = Lift (Level.suc Level.zero) (Σ[ a ∈ Ix ] Bounded._≃_ Leb z (atom a))

pairSquares : ∀ {z} → IsPair z ⊎ (IsPair z → ⊥) → Sg
pairSquares (inj₁ (lift (a , b , _))) = sq a +S sq b
pairSquares (inj₂ _) = 0S

atomSquare : ∀ {z} → IsAtom z ⊎ (IsAtom z → ⊥) → Sg
atomSquare (inj₁ (lift (a , _))) = sq a
atomSquare (inj₂ _) = 0S

G G₁ : Sg → Sg
G  z = pairSquares (lem₁ (IsPair z))
G₁ z = atomSquare (lem₁ (IsAtom z))

q q₁ : Vec 1 → SgT BoolQ
q  z = headTest (G (z zero) +S -S (A trueQ +S A trueQ)) (-S (A falseQ +S A falseQ))
q₁ z = headTest (G₁ (z zero) +S -S A trueQ) (-S A falseQ)

finq : ∀ z → FinT (q z)
finq z = headFin (G (z zero) +S -S (A trueQ +S A trueQ)) (-S (A falseQ +S A falseQ))

finq₁ : ∀ z → FinT (q₁ z)
finq₁ z = headFin (G₁ (z zero) +S -S A trueQ) (-S A falseQ)

------------------------------------------------------------------------
-- Data sets

ℕQ : QBS S
ℕQ = ΣQ S {I = Lift _ ℕ} (λ _ → 1Q S)

numQ : ℕ → Pt ℕQ
numQ n = lift n , tt

decode : ℕ → Ix
decode 0                   = z0
decode 1                   = q1
decode 2                   = q3
decode (suc (suc (suc n))) = lv n

code : Ix → ℕ
code z0     = 0
code q1     = 1
code q3     = 2
code (lv n) = suc (suc (suc n))

𝒳 : QBS S
𝒳 = _×Q_ S ℕQ ℕQ

index : Pt ℕQ → Ix
index n = decode (lower (proj₁ n))

sets : Pt 𝒳 → (Fin 2 → Data)
sets x = two (datum (index (proj₁ x))) (datum (index (proj₂ x)))

-- the weight 2⁻⁽ⁿ⁺¹⁾ at n
ν : C.Pre (XW ℕQ)
ν = sumPre {ℕQ} (λ n → scalePre {ℕQ} (hp (suc n)) (C.ηPre {XW ℕQ} (1# , numQ n)))

P : Prior 𝒳
P = prodPre {ℕQ} {ℕQ} ν ν

bad : Hom S 𝒳 WQ
bad = constW {𝒳} 0#

abstract
  pos-hp : ∀ n → PosQ (hp n)
  pos-hp n = decide (lemOf lem₁ (PosQ (hp n)))
    where
    no-mass : ∀ n → hp n ≤ 0# → hp 0 ≤ 0#
    no-mass zero h = h
    no-mass (suc n) h = no-mass n (≤-trans (≤-reflexive (sym (hp-double n)))
      (≤-trans (+-mono h h) (≤-reflexive (+-identityʳ 0#))))

    no-pos : PosQ 0# → ⊥
    no-pos (q′ , 0<q , q<0) = ℚP.<-irrefl ℚP.≃-refl (ℚP.<-trans 0<q q<0)

    decide : PosQ (hp n) ⊎ (PosQ (hp n) → ⊥) → PosQ (hp n)
    decide (inj₁ p) = p
    decide (inj₂ np) = ⊥-elim (no-pos (let q′ , 0<q , m = PosQ-one in
      q′ , 0<q , ap (≤-trans (≤-reflexive (sym hp-zero)) (no-mass n (nonpos (hp n) np))) q′ m))

