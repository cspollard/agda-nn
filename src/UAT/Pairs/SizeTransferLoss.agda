{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- What the mismatch of the sizes costs: the proofs of MismatchQuarter,
-- Carries, CarriesLoss and CarriesFree of
-- UAT.Pairs.SizeTransferStatements.
--
--   quarter       flat prior on θ.  z₀ = (x₀ , 0), where the variance
--                 with ψ known is attained, and h = z_m − z₀.  Stationarity
--                 in the directions (x , 0) gives m ⟨S h , S (x , 0)⟩ = 0,
--                 so the value of the free variance at z₀ + 2 h is
--                 known + 4 P z_m z_m.  With MismatchPrior this bounds w − vN
--   carries       vm ≤ (N/m) vN (Shrink) and known ≤ vm turn the two losses
--                 at m into shares of vN, which SizeTransfer adds up
--   carries-free  w = vN, so uN ≤ vN + (1 + s′) (um − vm) for every s′ > 0;
--                 the s′ = δ / (1 + um − vm) shows that uN − vN is at most
--                 um − vm
------------------------------------------------------------------------

open import Algebra.Core using (Op₁; Op₂)
open import Relation.Binary.Core using (Rel)
open import Data.Real.Abstract.Field.Structures using (IsOrderedHeytingField)
open import Data.Real.Abstract.Lattice.Structures using (IsPseudoOrderedLattice)

module UAT.Pairs.SizeTransferLoss
  {a ℓ ℓ₂ ℓ₃} {A : Set a} {_≈_ : Rel A ℓ} {_#_ : Rel A ℓ₂} {_<_ : Rel A ℓ₃}
  {_+_ _*_ : Op₂ A} { -_ : Op₁ A} {0# 1# : A} {_⊔_ _⊓_ : Op₂ A}
  (F : IsOrderedHeytingField _≈_ _#_ _+_ _*_ -_ 0# 1# _<_)
  (L : IsPseudoOrderedLattice _≈_ _<_ _⊔_ _⊓_) where

open import Algebra.Bundles using (CommutativeRing)
open import Data.Fin.Base using (Fin)
open import Data.Integer.Base using (+_)
open import Data.Nat.Base using (ℕ)
open import Data.Product.Base using (Σ-syntax; _×_; _,_; proj₁; proj₂)
open import Data.Sum.Base using (_⊎_)
open import Function.Bundles using (module Equivalence)

open IsOrderedHeytingField F hiding (zero)
open import Data.Real.Abstract.Archimedean F using (fromℕ; 0≤fromℕ)
open import Data.Real.Abstract.Field.Properties F using (+-mono-≤; +-mono-≤ˡ; +-mono-≤-≤; *-mono-≤-nonneg;
  *-mono-<-pos; 0<+0≤; 0<⇒#0; 0<⇒0<⁻¹; _⁻¹[_]; ⁻¹-inverse)
import Data.Real.Abstract.Solver.Ring

open import UAT.Pairs.MetricStatements F L using (total)
open import UAT.Pairs.SpreadStatements F L using (Law; Matrix; form)
open import UAT.Pairs.FloorStatements F L
open import UAT.Pairs.Floor F L
open import UAT.Pairs.FloorVariance F L using (below)
open import UAT.Pairs.SizeTransferStatements F L
open import UAT.Pairs.SizeTransferForms F L
open import UAT.Pairs.SizeTransfer F L

private
  CR : CommutativeRing a ℓ
  CR = record { isCommutativeRing = isCommutativeRing }

open Data.Real.Abstract.Solver.Ring CR using (solve; con; _:+_; _:*_; :-_; _:=_)

private
  two four : A
  two = 1# + 1#
  four = two + two

  0<two : 0# < two
  0<two = 0<+0≤ 0<1 (<⇒≤ 0<1)

  0<four : 0# < four
  0<four = 0<+0≤ 0<two (<⇒≤ 0<two)

  *-cancel : ∀ {x y c} → 0# < c → (x * c) ≤ (y * c) → x ≤ y
  *-cancel 0<c h y<x = h (*-mono-<-pos 0<c y<x)

  0≤1+ : ∀ {x} → 0# ≤ x → 0# ≤ (1# + x)
  0≤1+ h = 0≤+ (<⇒≤ 0<1) h

  two²≈four : (two * two) ≈ four
  two²≈four = trans (distribʳ two 1# 1#) (+-cong (*-identityˡ _) (*-identityˡ _))

module _ {R : ℕ} (law : Law R) (k n : ℕ) {l : ℕ} (φ : Fin l → Fin R → A) (M : Model law k n φ) where

  open Law law using (mean)
  open Model M
  open Setting law k n φ M

  private
    U₀ : Fin 0 → Fin R → A
    U₀ ()
    H₀ : Matrix 0
    H₀ ()
    module Kn = Forms law k 0 Pθ H₀ symθ (λ ()) posθ (λ _ → ≤-refl) T U₀

    Qknown : ℕ → Precision law k 0
    Qknown m x _ = form k Pθ x x + (fromℕ m * energy law (along law x T))

    known-after : ∀ m x y → Qknown m x y ≈ after law k 0 Pθ H₀ T U₀ m x y
    known-after m x y = +-cong (sym (+-identityʳ _))
      (*-cong refl (energy-cong law (λ r → sym (+-identityʳ _))))

    z0ψ : Fin n → A
    z0ψ _ = 0#

    form-zeroʳ : ∀ p (H : Matrix p) x → form p H x (λ _ → 0#) ≈ 0#
    form-zeroʳ p H x = total-zero p (λ i → total-zero p (λ j → zeroʳ _))

    respell : ∀ m c v → Variance law k 0 (Qknown m) c v → Variance law k 0 (after law k 0 Pθ H₀ T U₀ m) c v
    respell m c v (bound , x , y , at) =
      (λ x′ y′ → ≤-respˡ-≈ (+-cong refl (-‿cong (known-after m x′ y′))) (bound x′ y′)) ,
      x , y , trans (+-cong refl (-‿cong (sym (known-after m x y)))) at

    module Known-at (flat : Flatθ law k n φ M) (m : ℕ) (c : Fin k → A) (vm known : A)
      (var : Variance law k n (full m) c vm) (kvar : Known law k n φ M m c known) where

      module Z = At m c vm var
      module K = Kn.Stationary m c known (respell m c known kvar)

      f : A
      f = fromℕ m
      zm z₀ h : D
      zm = Z.point
      x₀ : Fin k → A
      x₀ = proj₁ K.point
      z₀ = x₀ , z0ψ
      h = zm ⊖ z₀

      flat-form : ∀ x y → form k Pθ x y ≈ 0#
      flat-form = form-flat law k n φ M k Pθ flat

      along-zero : ∀ {p} (V : Fin p → Fin R → A) r → along law (λ _ → 0#) V r ≈ 0#
      along-zero {p} V r = total-zero p (λ i → zeroˡ _)

      S₀ : ∀ x r → S (x , z0ψ) r ≈ along law x T r
      S₀ x r = trans (+-cong refl (along-zero U r)) (+-identityʳ _)

      -- the known-ψ stationarity, in the model with ψ
      known-lin : ∀ x → dot c (x , z0ψ) ≈ (f * inner law (S z₀) (S (x , z0ψ)))
      known-lin x = trans (K.lin (x , (λ ()))) (trans (+-cong (*-cong refl (mean-cong law (λ r →
            *-cong (trans (+-identityʳ _) (sym (S₀ x₀ r))) (trans (+-identityʳ _) (sym (S₀ x r))))))
          (trans (+-cong (flat-form _ _) refl) (+-identityˡ 0#)))
        (+-identityʳ _))

      full-lin : ∀ x → dot c (x , z0ψ) ≈ (f * inner law (S zm) (S (x , z0ψ)))
      full-lin x = trans (Z.lin (x , z0ψ)) (trans (+-cong refl
          (trans (+-cong (flat-form _ _) (form-zeroʳ n Pψ _)) (+-identityˡ 0#)))
        (+-identityʳ _))

      h-orth : ∀ x → (f * inner law (S h) (S (x , z0ψ))) ≈ 0#
      h-orth x = trans (*-cong refl (trans (mean-cong law (λ r → trans
            (*-cong (Full.S-comb 1# zm (- 1#) z₀ r) refl)
            (solve 5 (λ o o′ a b v → (o :* a :+ o′ :* b) :* v := o :* (a :* v) :+ o′ :* (b :* v))
              refl 1# (- 1#) (S zm r) (S z₀ r) (S (x , z0ψ) r))))
          (trans (mean-+ law _ _) (+-cong (mean-*ˡ law 1# _) (mean-*ˡ law (- 1#) _)))))
        (trans (solve 5 (λ f o o′ a b → f :* (o :* a :+ o′ :* b) := o :* (f :* a) :+ o′ :* (f :* b)) refl
            f 1# (- 1#) _ _)
          (trans (+-cong (*-identityˡ _) (-1* _))
            (trans (+-cong (trans (sym (full-lin x)) (known-lin x)) refl) (-‿inverseʳ _))))

      zψ : (f * inner law (S z₀) (S h)) ≈ 0#
      zψ = trans (*-cong refl (mean-cong law (λ r → *-comm _ _))) (h-orth x₀)

      S-zm : ∀ r → S zm r ≈ (S z₀ r + S h r)
      S-zm r = sym (trans (+-cong refl (trans (Full.S-comb 1# zm (- 1#) z₀ r)
          (+-cong (*-identityˡ _) (-1* _))))
        (solve 2 (λ a b → b :+ (a :+ (:- b)) := a) refl (S zm r) (S z₀ r)))

      P-h : P zm h ≈ P zm zm
      P-h = trans (Full.P-comb zm 1# zm (- 1#) z₀) (trans (+-cong (*-identityˡ _)
          (trans (-1* _) (-‿cong (trans (+-cong (flat-form _ _) (form-zeroʳ n Pψ _)) (+-identityˡ 0#)))))
        (trans (+-cong refl -0≈0) (+-identityʳ _)))
        where
        -0≈0 : (- 0#) ≈ 0#
        -0≈0 = trans (sym (+-identityˡ _)) (-‿inverseʳ 0#)

      ch : dot c h ≈ ((f * energy law (S h)) + P zm zm)
      ch = trans (Z.lin h) (+-cong (trans (*-cong refl (trans (mean-cong law (λ r →
              trans (*-cong (S-zm r) refl) (distribʳ (S h r) (S z₀ r) (S h r))))
            (mean-+ law _ _)))
          (trans (distribˡ f _ _) (trans (+-cong zψ refl) (+-identityˡ _))))
        P-h)

      cz₀ : dot c z₀ ≈ known
      cz₀ = trans (K.lin K.point) (sym K.val)

      e₀ : (f * energy law (S z₀)) ≈ known
      e₀ = trans (sym (trans (known-lin x₀) refl)) cz₀

      P-z₀ : P z₀ z₀ ≈ 0#
      P-z₀ = trans (+-cong (flat-form _ _) (form-zeroʳ n Pψ _)) (+-identityˡ 0#)

      -- known is a value of the variance of the data
      known≤vm : known ≤ vm
      known≤vm = ≤-respˡ-≈ value (proj₁ var x₀ z0ψ)
        where
        value : ((dot c z₀ + dot c z₀) - full m x₀ z0ψ) ≈ known
        value = trans (+-cong (+-cong cz₀ cz₀) (-‿cong (trans (+-cong P-z₀ e₀) (+-identityˡ _))))
          (solve 1 (λ k → (k :+ k) :+ (:- k) := k) refl known)

      -- and known + 4 P z_m z_m is a value of the free one
      quarter-value : ∀ free → Free law k n φ M m c free → (known + (four * P zm zm)) ≤ free
      quarter-value free (bound , _) = ≤-respˡ-≈ value (bound (proj₁ w) (proj₂ w))
        where
        w : D
        w = comb 1# z₀ two h
        eh e0 pz : A
        eh = f * energy law (S h)
        pz = P zm zm
        e0 = f * energy law (S z₀)
        cw : dot c w ≈ (known + (two * (eh + pz)))
        cw = trans (Full.dot-comb c 1# z₀ two h) (+-cong (trans (*-identityˡ _) cz₀) (*-cong refl ch))
        Sw : (f * energy law (S w)) ≈ (known + (four * eh))
        Sw = trans (*-cong refl (trans (energy-cong law (λ r → Full.S-comb 1# z₀ two h r))
              (energy-comb law 1# two (S z₀) (S h))))
          (trans (solve 5 (λ f t A B m → f :* ((con (+ 1) :* con (+ 1)) :* A :+ ((t :* t) :* B
                :+ ((con (+ 1) :* t) :* m :+ (con (+ 1) :* t) :* m)))
                := f :* A :+ ((t :* t) :* (f :* B) :+ (t :+ t) :* (f :* m)))
              refl f two (energy law (S z₀)) (energy law (S h)) (inner law (S z₀) (S h)))
            (trans (+-cong e₀ (trans (+-cong refl (trans (*-cong refl zψ) (zeroʳ _))) (+-identityʳ _)))
              (+-cong refl (*-cong two²≈four refl))))
        value : ((dot c w + dot c w) - (form k Pθ (proj₁ w) (proj₁ w) + (f * energy law (toward law k n φ M (proj₁ w) (proj₂ w))))) ≈
          (known + (four * pz))
        value = trans (+-cong (+-cong cw cw) (-‿cong (trans (+-cong (flat-form _ _) Sw) (+-identityˡ _))))
          (solve 4 (λ t k e p → ((k :+ (t :* (e :+ p))) :+ (k :+ (t :* (e :+ p)))) :+ (:- (k :+ ((t :+ t) :* e)))
              := k :+ ((t :+ t) :* p)) refl two known eh pz)

  mismatch-quarter : MismatchQuarter law k n φ M
  mismatch-quarter flat m N λ′ sh c vm vN w free known var varN re fvar kvar =
    ≤-trans (≤-respˡ-≈ (*-comm _ _) (≤-respʳ-≈ (*-comm _ _) (*-mono-≤-nonneg (<⇒≤ 0<four) w-v≤p))) p≤
    where
    module Q = Known-at flat m c vm known var kvar
    p : A
    p = P Q.zm Q.zm
    w-v≤p : (w - vN) ≤ p
    w-v≤p = ≤-trans (mismatch-prior law k n φ M m N λ′ sh c vm vN w var varN re)
      (≤-by (0≤* (Share.0≤λ sh) (Full.0≤P Q.zm))
        (trans (+-cong (trans (distribʳ p 1# (- λ′)) (+-cong (*-identityˡ p) (sym (-‿distribˡ-* λ′ p)))) refl)
          (solve 2 (λ a b → (a :+ (:- b)) :+ b := a) refl p (λ′ * p))))
      where
      open import Algebra.Properties.Ring (CommutativeRing.ring CR) using (-‿distribˡ-*)
    p≤ : (four * p) ≤ (free - known)
    p≤ = ≤-respˡ-≈ (solve 2 (λ k q → (k :+ q) :+ (:- k) := q) refl known (four * p))
      (+-mono-≤ (- known) (Q.quarter-value free fvar))

  -- the losses at m as shares of vN, added up by SizeTransfer
  private
    add-up : ∀ m N λ′ ratio → Share m N λ′ → 0# ≤ ratio → ∀ c vm um vN uN w →
      (var : Variance law k n (full m) c vm) → Variance law k n (pooled m) c um →
      Variance law k n (full N) c vN → Variance law k n (pooled N) c uN → Reused law k n φ M λ′ m c vm var N w →
      ∀ q η s s′ → (w - vN) ≤ (q * (ratio * vN)) → (um - vm) ≤ (η * (ratio * vN)) →
      0# ≤ s → 0# ≤ s′ → (s * s′) ≈ 1# →
      uN ≤ ((1# + (ratio * (((1# + s) * q) + ((1# + s′) * η)))) * vN)
    add-up m N λ′ ratio sh 0≤ratio c vm um vN uN w var varp varN varpN re q η s s′ hq hη 0≤s 0≤s′ ss′ =
      ≤-respʳ-≈ eq (≤-trans (size-transfer law k n φ M m N λ′ sh c vm um vN uN w var varp varN varpN re s s′ 0≤s 0≤s′ ss′)
        (+-mono-≤ˡ vN (+-mono-≤-≤ (scale (0≤1+ 0≤s) hq) (scale (0≤1+ 0≤s′) hη))))
      where
      scale : ∀ {x y c′} → 0# ≤ c′ → x ≤ y → (c′ * x) ≤ (c′ * y)
      scale = *-monoˡ
      eq : (vN + (((1# + s) * (q * (ratio * vN))) + ((1# + s′) * (η * (ratio * vN))))) ≈
        ((1# + (ratio * (((1# + s) * q) + ((1# + s′) * η)))) * vN)
      eq = trans (+-cong (sym (*-identityˡ vN)) refl)
        (trans (solve 7 (λ o v a b q η r → o :* v :+ (a :* (q :* (r :* v)) :+ b :* (η :* (r :* v)))
            := o :* v :+ (r :* (a :* q :+ b :* η)) :* v) refl 1# vN (1# + s) (1# + s′) q η ratio)
          (sym (distribʳ vN 1# (ratio * (((1# + s) * q) + ((1# + s′) * η))))))

    ratio-up : ∀ m N λ′ ratio → Share m N λ′ → 0# ≤ ratio → (ratio * λ′) ≈ 1# → ∀ c vm vN →
      Variance law k n (full m) c vm → Variance law k n (full N) c vN → vm ≤ (ratio * vN)
    ratio-up m N λ′ ratio sh 0≤ratio rλ c vm vN var varN =
      ≤-respˡ-≈ (trans (sym (*-assoc ratio λ′ vm)) (trans (*-cong rλ refl) (*-identityˡ vm)))
        (*-monoˡ 0≤ratio (shrink law k n φ M m N λ′ sh c vm vN var varN))

    loss-share : ∀ {d η vm r} → 0# ≤ η → d ≤ (η * vm) → vm ≤ r → d ≤ (η * r)
    loss-share 0≤η h k′ = ≤-trans h (*-monoˡ 0≤η k′)

    diff≤ : ∀ {um vm η} → um ≤ ((1# + η) * vm) → (um - vm) ≤ (η * vm)
    diff≤ {um} {vm} {η} h = ≤-respʳ-≈ (trans (+-cong (trans (distribʳ vm 1# η) (+-cong (*-identityˡ vm) refl)) refl)
        (solve 2 (λ v p → (v :+ p) :+ (:- v) := p) refl vm (η * vm)))
      (+-mono-≤ (- vm) h)

  carries : Carries law k n φ M
  carries flat m N λ′ ratio sh 0≤ratio rλ c vm um vN uN w free known var varp varN varpN re fvar kvar
    q η 0≤q 0≤η free≤ um≤ s s′ 0≤s 0≤s′ ss′ =
    add-up m N λ′ ratio sh 0≤ratio c vm um vN uN w var varp varN varpN re q η s s′ w-v
      (loss-share 0≤η (diff≤ um≤) vm≤) 0≤s 0≤s′ ss′
    where
    module Q = Known-at flat m c vm known var kvar
    vm≤ : vm ≤ (ratio * vN)
    vm≤ = ratio-up m N λ′ ratio sh 0≤ratio rλ c vm vN var varN
    free-known : (free - known) ≤ ((four * q) * known)
    free-known = ≤-respʳ-≈ (trans (+-cong (trans (distribʳ known 1# (four * q)) (+-cong (*-identityˡ known) refl)) refl)
        (solve 2 (λ v p → (v :+ p) :+ (:- v) := p) refl known ((four * q) * known)))
      (+-mono-≤ (- known) free≤)
    w-v : (w - vN) ≤ (q * (ratio * vN))
    w-v = *-cancel 0<four (≤-respˡ-≈ (*-comm _ _) (≤-respʳ-≈ (trans (*-assoc four q _) (*-comm _ _))
      (≤-trans (mismatch-quarter flat m N λ′ sh c vm vN w free known var varN re fvar kvar)
        (≤-trans free-known (*-monoˡ (0≤* (<⇒≤ 0<four) 0≤q) (≤-trans Q.known≤vm vm≤))))))

  module _ (exp : Op₁ A) (above : ∀ x → (1# + x) ≤ exp x) where

    private
      -- e^{2κ} − 1 is not negative, and bounds the loss of the pool
      0≤e : ∀ κ → 0# ≤ κ → 0# ≤ (exp (κ + κ) - 1#)
      0≤e κ 0≤κ = 0≤- (≤-trans (≤-respˡ-≈ (+-identityʳ 1#) (+-mono-≤ˡ 1# (0≤+ 0≤κ 0≤κ))) (above (κ + κ)))

      pool≤ : ∀ κ vm um → Gap exp κ vm um → um ≤ ((1# + (exp (κ + κ) - 1#)) * vm)
      pool≤ κ vm um gap = ≤-reflexive (trans (sym gap) (*-cong (solve 2 (λ e o → e := o :+ (e :+ (:- o))) refl
        (exp (κ + κ)) 1#) refl))

      conclude : ∀ g vN uN X → 0# < vN → Gap exp g vN uN → uN ≤ ((1# + X) * vN) → (g + g) ≤ X
      conclude g vN uN X 0<vN gap h = ≤-respˡ-≈ (cancel (g + g)) (≤-respʳ-≈ (cancel X) (+-mono-≤ (- 1#) le))
        where
        cancel : ∀ x → ((1# + x) - 1#) ≈ x
        cancel x = solve 2 (λ o x → (o :+ x) :+ (:- o) := x) refl 1# x
        le : (1# + (g + g)) ≤ (1# + X)
        le = ≤-trans (above (g + g)) (*-cancel 0<vN (≤-respˡ-≈ (sym gap) h))

    carries-loss : CarriesLoss law k n φ M exp above
    carries-loss flat m N λ′ ratio sh 0≤ratio rλ c vm um vN uN w free known var varp varN varpN re fvar kvar
      q κ g 0≤q 0≤κ free≤ 0<vN gapκ gapg s s′ 0≤s 0≤s′ ss′ =
      conclude g vN uN _ 0<vN gapg
        (carries flat m N λ′ ratio sh 0≤ratio rλ c vm um vN uN w free known var varp varN varpN re fvar kvar
          q (exp (κ + κ) - 1#) 0≤q (0≤e κ 0≤κ) free≤ (pool≤ κ vm um gapκ) s s′ 0≤s 0≤s′ ss′)

    carries-free : CarriesFree law k n φ M exp above
    carries-free flat other m N λ′ ratio sh 0≤ratio rλ c vm um vN uN var varp varN varpN κ g 0≤κ 0<vN gapκ gapg =
      conclude g vN uN (ratio * η) 0<vN gapg
        (≤-respʳ-≈ (trans (+-cong (sym (*-identityˡ vN)) refl)
            (trans (+-cong refl (solve 3 (λ η r v → η :* (r :* v) := (r :* η) :* v) refl η ratio vN))
              (sym (distribʳ vN 1# (ratio * η)))))
          (≤-trans uN≤ (+-mono-≤ˡ vN (loss-share (0≤e κ 0≤κ) (diff≤ (pool≤ κ vm um gapκ))
            (ratio-up m N λ′ ratio sh 0≤ratio rλ c vm vN var varN)))))
      where
      η w d : A
      η = exp (κ + κ) - 1#
      d = um - vm
      exists : Σ[ w ∈ A ] Reused law k n φ M λ′ m c vm var N w
      exists = reused-exists m N λ′ sh c vm var
      w = proj₁ exists
      w≈v : w ≈ vN
      w≈v = no-mismatch law k n φ M flat other m N λ′ sh c vm vN w var varN (proj₂ exists)
      0≤d : 0# ≤ d
      0≤d = 0≤- (below law k n φ M m c vm um var varp)

      -- uN ≤ vN + (um − vm), as uN ≤ vN + (1 + s′) (um − vm) for every s′ > 0
      uN≤ : uN ≤ (vN + d)
      uN≤ lt = size-transfer law k n φ M m N λ′ sh c vm um vN uN w var varp varN varpN (proj₂ exists)
          s s′ (<⇒≤ 0<s) (<⇒≤ 0<s′) ss′ strict
        where
        δ k₁ i s′ s : A
        δ = uN - (vN + d)
        k₁ = 1# + d
        0<k₁ : 0# < k₁
        0<k₁ = 0<+0≤ 0<1 0≤d
        0<δ : 0# < δ
        0<δ = Equivalence.to y<x⇔0<x-y lt
        i = k₁ ⁻¹[ 0<⇒#0 0<k₁ ]
        s′ = δ * i
        0<s′ : 0# < s′
        0<s′ = *-pos 0<δ (0<⇒0<⁻¹ 0<k₁ (0<⇒#0 0<k₁))
        s = s′ ⁻¹[ 0<⇒#0 0<s′ ]
        0<s : 0# < s
        0<s = 0<⇒0<⁻¹ 0<s′ (0<⇒#0 0<s′)
        ss′ : (s * s′) ≈ 1#
        ss′ = trans (*-comm s s′) (⁻¹-inverse (0<⇒#0 0<s′))
        δ≈ : (s′ + (s′ * d)) ≈ δ
        δ≈ = trans (+-cong (sym (*-identityʳ s′)) refl) (trans (sym (distribˡ s′ 1# d))
          (trans (*-assoc δ i k₁) (trans (*-cong refl (trans (*-comm i k₁) (⁻¹-inverse (0<⇒#0 0<k₁)))) (*-identityʳ δ))))
        -- the right-hand side of SizeTransfer is below uN
        strict : (vN + (((1# + s) * (w - vN)) + ((1# + s′) * d))) < uN
        strict = <-respˡ-≈ (sym rhs) (<-respʳ-≈ total′ (+-mono-< (vN + (d + (s′ * d))) 0<s′))
          where
          w-v : (w - vN) ≈ 0#
          w-v = trans (+-cong w≈v refl) (-‿inverseʳ vN)
          rhs : (vN + (((1# + s) * (w - vN)) + ((1# + s′) * d))) ≈ (0# + (vN + (d + (s′ * d))))
          rhs = trans (+-cong refl (trans (+-cong (trans (*-cong refl w-v) (zeroʳ _))
                (trans (distribʳ d 1# s′) (+-cong (*-identityˡ d) refl))) (+-identityˡ _)))
            (sym (+-identityˡ _))
          total′ : (s′ + (vN + (d + (s′ * d)))) ≈ uN
          total′ = trans (solve 4 (λ s v d p → s :+ (v :+ (d :+ p)) := (v :+ d) :+ (s :+ p)) refl s′ vN d (s′ * d))
            (trans (+-cong refl δ≈) (solve 2 (λ a u → a :+ (u :+ (:- a)) := u) refl (vN + d) uN))
