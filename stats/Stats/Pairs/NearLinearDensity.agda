{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- The surrogate of Stats.Pairs.NearLinearStatements, for any error e with
-- ∣e∣ ≤ ε and 2 ε ≤ 1 (no φ).
--
--   Z θ = E_θ e^{−e},   e^{−ε} ≤ Z ≤ e^{ε},   ∣log Z∣ ≤ ε
--   r = ē + log Z:   ∣r∣ ≤ 2 ε,  r ≥ −1,  ∫ p e^{−r} = 1
--
-- ē = log e^{e} has the value of e, and its parts are bounded; those of e
-- need not be.
------------------------------------------------------------------------

open import QBS.Classical using (LEM₁; lemOf)

module Stats.Pairs.NearLinearDensity (lem₁ : LEM₁) where

open import Data.Product.Base using (_×_; _,_; proj₁; proj₂)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂; [_,_]′)
open import Function.Bundles using (_⟨$⟩_)
open import Level using () renaming (suc to lsuc; zero to 0ℓ)
open import Algebra.Bundles using (CommutativeRing)

open import QBS.Core
open import QBS.Limits using (_×Q_; fstQ)
open import QBS.Analysis.ExpLower using (expC-zero; expC-cong)
open import QBS.Analysis.Lebesgue using (module Lebesgue)
open import QBS.Analysis.LowerReals using (Cut; _⊑_; module _⊑_; mk⊑; oneC)
open import QBS.Analysis.LowerRealsNear using (BndQ)
open import QBS.Analysis.NegExp using (module NegExp)
open import QBS.Analysis.Omega using (module OmegaSemiring)
open import QBS.Analysis.Signed using (SubSemiring)
open import QBS.Analysis.SignedOmega using (module Bounded)
open import QBS.Continuous.Entropy using (module Entropy)
open import QBS.Continuous.ExpWeight using (module ExpWeight)
open import QBS.Continuous.MonusAlg using (module MonusAlg)
open import QBS.Continuous.Product using (module Product)
open import QBS.Continuous.Sample using (S)
open import QBS.Continuous.SFinite using (module SFinite)
open import QBS.Continuous.SFiniteReweight using (module SFiniteReweight)
open import QBS.Continuous.SFiniteStrong using (module SFiniteStrong)
open import QBS.Continuous.SignedLog using (module SignedLog)
open import QBS.Continuous.SignedOrderTotal using (module SignedOrderTotal)
open import QBS.Continuous.SignedTest using (module SignedTest)
open import QBS.Continuous.SupTest using (module SupTest)
open import QBS.Continuous.Weights using (module Weights)
open import QBS.Reals.EmbeddingSize using (module EmbeddingSizeReals)
open import QBS.Reals.SignedInstance using (module SignedInstance)

open Lebesgue (lemOf lem₁) using (A)
open OmegaSemiring A using (_≈_; _≤_; _+_; _*_; 0#; 1#)
  renaming (refl to ≈-refl; sym to ≈-sym; trans to ≈-trans; *-cong to ⊗-cong′; +-cong to ⊕-cong′;
            *-comm to ⊗-comm; *-identityˡ to ⊗-identityˡ; *-identityʳ to ⊗-identityʳ; +-identityʳ to ⊕-identityʳ;
            ≤-trans to ⊑-trans; ≤-reflexive to ⊑-reflexive; +-mono to ⊕-mono)
open Bounded A using (Bnd; Sg; _≃_; _+S_; _*S_; -S_; 0S; 1S; finite; mk≃)
open SubSemiring finite using (Is-0)
open NegExp (lemOf lem₁) using (negExp; negExp-zero)
open MonusAlg lem₁ using (cut-total)
open Weights (lemOf lem₁) using (WQ; constW)
open SFinite (lemOf lem₁) using (XW; ∫ᴹ; ∫ᴹ-cong; module C)
open SFiniteStrong (lemOf lem₁) using (fixH)
open SFiniteReweight (lemOf lem₁) using (mulH)
open Product (lemOf lem₁) using (intR; intR-pt; cmul)
open SupTest (lemOf lem₁) using (∫ᴹ-monoX)
open SignedTest lem₁ using (SgT; posT; negT; FinT; _+T_; -T_; _∘T_; FinT-+T; FinT-∘T; FinT-negT)
open ExpWeight lem₁ using (expW; expWT; atSg; expW-+; expW-0; expW-cong; expW-pos; expW-bnd; log-expW)
open SignedLog lem₁ using (PosQ; logP; logN; logS; logP-le; logP-ge; logN-le; logN-ge; logP-fin; logN-fin;
  logP-mono; logN-anti)
open Entropy lem₁ using (logT)
open SignedOrderTotal lem₁ using (_≤S_; ≤S-intro; ≤S-cancel; ≤S-stable; ≤S⇒≯S; ≤S-trans; ≃⇒≤S; ≤S-resp; +S-mono-≤)
open EmbeddingSizeReals lem₁ using (expS; isNaturalExp)
open SignedInstance lem₁ using () renaming (isOrderedHeytingField to F)
open QBS using () renaming (∣_∣ to Pt)
open Hom using (map)

open import Data.Real.Abstract.Field.Structures using (module IsOrderedHeytingField)
open IsOrderedHeytingField F using (refl; sym; trans; +-cong; -‿cong; *-cong; isCommutativeRing)
open import Data.Real.Abstract.Exp.Natural using (module IsNaturalExp)
open import Data.Real.Abstract.Exp.Properties (IsNaturalExp.isExp isNaturalExp) using (exp-mono-≤)

private
  CR : CommutativeRing (lsuc 0ℓ) (lsuc 0ℓ)
  CR = record { isCommutativeRing = isCommutativeRing }

open import Data.Real.Abstract.Solver.Ring CR
open import Data.Integer.Base using (+_)

--------------------------------------------------------------------
-- order and algebra of signed values

neg-mono : ∀ x y → x ≤S y → (-S y) ≤S (-S x)
neg-mono x y le = ≤S-intro (⊑-trans (⊑-reflexive (OmegaSemiring.+-comm A _ _))
  (⊑-trans (≤S-cancel le) (⊑-reflexive (OmegaSemiring.+-comm A _ _))))

-- x ≤ y gives x + z ≤ y + z′ for z ≤ z′, and moves of terms
move : ∀ x y x′ y′ → (y′ +S (-S x′)) ≃ (y +S (-S x)) → x ≤S y → x′ ≤S y′
move x y x′ y′ eq le =
  ≤S-resp {0S +S x′} {x′} {(y′ +S (-S x′)) +S x′} {y′}
    (solve 1 (λ a → con (+ 0) :+ a := a) refl x′)
    (solve 2 (λ a b → (b :+ (:- a)) :+ a := b) refl x′ y′)
    (+S-mono-≤ {0S} {y′ +S (-S x′)} {x′} {x′}
      (≤S-resp {x +S (-S x)} {0S} {y +S (-S x)} {y′ +S (-S x′)}
        (solve 1 (λ a → a :+ (:- a) := con (+ 0)) refl x) (sym eq)
        (+S-mono-≤ {x} {y} { -S x} { -S x} le (≃⇒≤S refl)))
      (≃⇒≤S refl))

expW-mono : ∀ x y → x ≤S y → expW x ≤ expW y
expW-mono x y le = ⊑-trans (⊑-reflexive (≈-sym (⊕-identityʳ (expW x))))
  (⊑-trans (≤S-cancel (≤S-stable (exp-mono-≤ (≤S⇒≯S le)))) (⊑-reflexive (⊕-identityʳ (expW y))))

PosQ-mono : ∀ {x y} → x ≤ y → PosQ x → PosQ y
PosQ-mono le (q , 0<q , m) = q , 0<q , _⊑_.ap le q m

BndQ-mono : ∀ {x y} → x ≤ y → BndQ y → BndQ x
BndQ-mono le (M , h) = M , λ r m → h r (_⊑_.ap le r m)

-- e^{log x} = x
expW-logS : ∀ x (px : PosQ x) (bx : BndQ x) → expW (logS x px bx) ≈ x
expW-logS x px bx = [ small , big ]′ (cut-total x oneC)
  where
  small : x ≤ 1# → expW (logS x px bx) ≈ x
  small x≤1 = ≈-trans (⊗-cong′ (≈-trans (expC-cong (lemOf lem₁) (logP-le x x≤1)) (expC-zero (lemOf lem₁)))
                               (logN-le x px x≤1))
                      (⊗-identityˡ x)
  big : 1# ≤ x → expW (logS x px bx) ≈ x
  big 1≤x = ≈-trans (⊗-cong′ (logP-ge x 1≤x bx) (≈-trans (NegExp.negExp-cong (lemOf lem₁) (logN-ge x 1≤x)) negExp-zero))
                    (⊗-identityʳ x)

expW-neg : ∀ x → expW (-S x) * expW x ≈ 1#
expW-neg x = ≈-trans (≈-sym (expW-+ (-S x) x))
  (≈-trans (expW-cong { (-S x) +S x} {0S} (solve 1 (λ a → (:- a) :+ a := con (+ 0)) refl x)) expW-0)

--------------------------------------------------------------------
-- values of tests, over variables: comparing them at given tests is slow

atSg-+T : ∀ {Y : QBS S} (f g : SgT Y) (ff : FinT f) (fg : FinT g) (h : FinT (f +T g)) y →
  atSg (f +T g) h y ≃ (atSg f ff y +S atSg g fg y)
atSg-+T f g ff fg h y = mk≃ 0# Is-0 ≈-refl

atSg-∘T : ∀ {Y W : QBS S} (g : SgT W) (φ : Hom S Y W) (fg : FinT g) (h : FinT (g ∘T φ)) y →
  atSg (g ∘T φ) h y ≃ atSg g fg (map φ ⟨$⟩ y)
atSg-∘T g φ fg h y = mk≃ 0# Is-0 ≈-refl

atSg-logT : ∀ {Y : QBS S} (g : Hom S Y WQ) (f : FinT (logT g)) y (px : PosQ (map g ⟨$⟩ y)) (bx : BndQ (map g ⟨$⟩ y)) →
  atSg (logT g) f y ≃ logS (map g ⟨$⟩ y) px bx
atSg-logT g f y px bx = mk≃ 0# Is-0 ≈-refl

module _ {Θ D : QBS S} (ν : C.Pre (XW D)) (s : SgT (_×Q_ S Θ D))
         (p-mass : ∀ θ → ∫ᴹ {D} ν (fixH {Θ} {D} θ (expWT s)) ≈ 1#)
         (e : SgT (_×Q_ S Θ D)) (fe : FinT e) (ε : Sg) (small : (ε +S ε) ≤S 1S)
         (bnds : ∀ z → (atSg e fe z ≤S ε) × (0S ≤S (atSg e fe z +S ε))) where

  private
    X : QBS S
    X = _×Q_ S Θ D

    p E : Hom S X WQ
    p = expWT s
    E = expWT (-T e)

    ev : Pt X → Sg
    ev = atSg e fe

  -- e^{e}, and its logarithm
  eW : Hom S X WQ
  eW = expWT e

  ē : SgT X
  ē = logT eW

  fē : FinT ē
  fē z = logP-fin _ (expW-bnd (ev z)) , logN-fin _ (expW-pos (ev z))

  ē-val : ∀ z → atSg ē fē z ≃ ev z
  ē-val z = trans (atSg-logT eW fē z (expW-pos (ev z)) (expW-bnd (ev z))) (log-expW (ev z))

  e-lo : ∀ z → (-S ε) ≤S ev z
  e-lo z = move 0S (ev z +S ε) (-S ε) (ev z)
    (solve 2 (λ t u → t :+ (:- (:- u)) := (t :+ u) :+ (:- con (+ 0))) refl (ev z) ε) (proj₂ (bnds z))

  abstract
    Z : Hom S Θ WQ
    Z = intR {Θ} {D} ν (mulH {X} p E)

    Z-pt : ∀ θ → map Z ⟨$⟩ θ ≈ ∫ᴹ {D} ν (mulH {D} (fixH {Θ} {D} θ p) (fixH {Θ} {D} θ E))
    Z-pt θ = ≈-trans (intR-pt {Θ} {D} ν (mulH {X} p E) θ)
      (∫ᴹ-cong {D} ν {fixH {Θ} {D} θ (mulH {X} p E)} {mulH {D} (fixH {Θ} {D} θ p) (fixH {Θ} {D} θ E)} (λ _ → ≈-refl))

  private
    ∫const : ∀ θ c → ∫ᴹ {D} ν (mulH {D} (constW {D} c) (fixH {Θ} {D} θ p)) ≈ c
    ∫const θ c = ≈-trans (cmul ν c (fixH {Θ} {D} θ p)) (≈-trans (⊗-cong′ ≈-refl (p-mass θ)) (⊗-identityʳ c))

  Z-lo : ∀ θ → expW (-S ε) ≤ map Z ⟨$⟩ θ
  Z-lo θ = ⊑-trans (⊑-reflexive (≈-sym (∫const θ (expW (-S ε)))))
    (⊑-trans (∫ᴹ-monoX ν {mulH {D} (constW {D} (expW (-S ε))) (fixH {Θ} {D} θ p)}
                          {mulH {D} (fixH {Θ} {D} θ p) (fixH {Θ} {D} θ E)}
                 (λ x → ⊑-trans (⊑-reflexive (⊗-comm _ _))
                    (OmegaSemiring.*-mono A _
                       (expW-mono (-S ε) (-S (ev (θ , x))) (neg-mono (ev (θ , x)) ε (proj₁ (bnds (θ , x))))))))
      (⊑-reflexive (≈-sym (Z-pt θ))))

  Z-hi : ∀ θ → map Z ⟨$⟩ θ ≤ expW ε
  Z-hi θ = ⊑-trans (⊑-reflexive (Z-pt θ))
    (⊑-trans (∫ᴹ-monoX ν {mulH {D} (fixH {Θ} {D} θ p) (fixH {Θ} {D} θ E)}
                          {mulH {D} (constW {D} (expW ε)) (fixH {Θ} {D} θ p)}
                 (λ x → ⊑-trans (OmegaSemiring.*-mono A _
                          (expW-mono (-S (ev (θ , x))) ε
                             (move (-S ε) (ev (θ , x)) (-S (ev (θ , x))) ε
                                (solve 2 (λ t u → u :+ (:- (:- t)) := t :+ (:- (:- u))) refl (ev (θ , x)) ε)
                                (e-lo (θ , x)))))
                          (⊑-reflexive (⊗-comm _ _))))
      (⊑-reflexive (∫const θ (expW ε))))

  Z-pos : ∀ θ → PosQ (map Z ⟨$⟩ θ)
  Z-pos θ = PosQ-mono (Z-lo θ) (expW-pos (-S ε))

  Z-bnd : ∀ θ → BndQ (map Z ⟨$⟩ θ)
  Z-bnd θ = BndQ-mono (Z-hi θ) (expW-bnd ε)

  logZ : SgT Θ
  logZ = logT Z

  flogZ : FinT logZ
  flogZ θ = logP-fin _ (Z-bnd θ) , logN-fin _ (Z-pos θ)

  l : Pt Θ → Sg
  l = atSg logZ flogZ

  expW-l : ∀ θ → expW (l θ) ≈ map Z ⟨$⟩ θ
  expW-l θ = ≈-trans (expW-cong {l θ} {logS (map Z ⟨$⟩ θ) (Z-pos θ) (Z-bnd θ)} (atSg-logT Z flogZ θ (Z-pos θ) (Z-bnd θ)))
    (expW-logS _ (Z-pos θ) (Z-bnd θ))

  l-hi : ∀ θ → l θ ≤S ε
  l-hi θ = ≤S-trans {l θ} {logS (expW ε) (expW-pos ε) (expW-bnd ε)} {ε}
    (≤S-intro (⊕-mono (logP-mono (Z-hi θ)) (logN-anti (Z-hi θ)))) (≃⇒≤S (log-expW ε))

  l-lo : ∀ θ → (-S ε) ≤S l θ
  l-lo θ = ≤S-trans { -S ε} {logS (expW (-S ε)) (expW-pos (-S ε)) (expW-bnd (-S ε))} {l θ}
    (≃⇒≤S (sym (log-expW (-S ε)))) (≤S-intro (⊕-mono (logP-mono (Z-lo θ)) (logN-anti (Z-lo θ))))

  --------------------------------------------------------------------

  r : SgT X
  r = ē +T (logZ ∘T fstQ S)

  fr : FinT r
  fr = FinT-+T {X} {ē} {logZ ∘T fstQ S} fē (FinT-∘T {X} {Θ} {logZ} (fstQ S) flogZ)

  rv : ∀ z → atSg r fr z ≃ (ev z +S l (proj₁ z))
  rv z = trans (atSg-+T ē (logZ ∘T fstQ S) fē (FinT-∘T {X} {Θ} {logZ} (fstQ S) flogZ) fr z)
    (+-cong (ē-val z) (atSg-∘T logZ (fstQ S) flogZ (FinT-∘T {X} {Θ} {logZ} (fstQ S) flogZ) z))

  r-lo : ∀ z → (-S 1S) ≤S atSg r fr z
  r-lo z = ≤S-resp { -S 1S} { -S 1S} {ev z +S l (proj₁ z)} {atSg r fr z} refl (sym (rv z))
    (≤S-trans { -S 1S} { -S ε +S -S ε} {ev z +S l (proj₁ z)}
      (≤S-resp { -S 1S} { -S 1S} { -S (ε +S ε)} { -S ε +S -S ε} refl
         (solve 1 (λ u → :- (u :+ u) := (:- u) :+ (:- u)) refl ε) (neg-mono (ε +S ε) 1S small))
      (+S-mono-≤ { -S ε} {ev z} { -S ε} {l (proj₁ z)} (e-lo z) (l-lo (proj₁ z))))

  q-mass : ∀ θ → ∫ᴹ {D} ν (fixH {Θ} {D} θ (mulH {X} p (expWT (-T r)))) ≈ 1#
  q-mass θ = ≈-trans (∫ᴹ-cong {D} ν {fixH {Θ} {D} θ (mulH {X} p (expWT (-T r)))}
                        {mulH {D} (constW {D} c) (mulH {D} (fixH {Θ} {D} θ p) (fixH {Θ} {D} θ E))} pointwise)
    (≈-trans (cmul ν c (mulH {D} (fixH {Θ} {D} θ p) (fixH {Θ} {D} θ E)))
      (≈-trans (⊗-cong′ ≈-refl (≈-trans (≈-sym (Z-pt θ)) (≈-sym (expW-l θ)))) (expW-neg (l θ))))
    where
    c : Cut
    c = expW (-S (l θ))

    pointwise : ∀ x → map (fixH {Θ} {D} θ (mulH {X} p (expWT (-T r)))) ⟨$⟩ x ≈
                      map (mulH {D} (constW {D} c) (mulH {D} (fixH {Θ} {D} θ p) (fixH {Θ} {D} θ E))) ⟨$⟩ x
    pointwise x = ≈-trans (⊗-cong′ ≈-refl split) (rearr _ _ _)
      where
      z : Pt X
      z = θ , x

      split : expW (-S (atSg r fr z)) ≈ expW (-S (ev z)) * c
      split = ≈-trans
        (expW-cong { -S (atSg r fr z)} { (-S (ev z)) +S (-S (l θ))}
           (trans (-‿cong (rv z)) (solve 2 (λ a b → :- (a :+ b) := (:- a) :+ (:- b)) refl (ev z) (l θ))))
        (expW-+ (-S (ev z)) (-S (l θ)))

      rearr : ∀ a b d → a * (b * d) ≈ d * (a * b)
      rearr a b d = ≈-trans (≈-sym (OmegaSemiring.*-assoc A a b d)) (⊗-comm _ _)
