{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- Vectors gen x, x : I, of length k over a commutative ring span all
-- vectors exactly if they separate them: for Stats.Pairs.Minimal, which
-- takes for the gen x the differences of natural parameters.
--
--   spans⇒separates    if every vector is a finite linear combination of
--                      the gen x, then v and w with gen x · v = gen x · w
--                      for all x are equal
--   separates⇒spans    the converse, if the ring is a field in the sense of
--                      `find`: a family of elements has an invertible one,
--                      or vanishes
--
-- Route.  For the first, apply a combination giving the i-th unit vector to
-- v and to w.  For the second, induction on k (elimination): some gen x₀ has
-- an invertible first coordinate; the other coordinates of the gen x, with
-- the first one eliminated by gen x₀, separate vectors of length k − 1.
------------------------------------------------------------------------

open import Algebra.Bundles using (CommutativeRing)

module Stats.Pairs.SpanAlg {c ℓ} (CR : CommutativeRing c ℓ) where

open import Data.Fin.Base using (Fin; zero; suc)
open import Data.Integer.Base using (+_)
open import Data.Nat.Base using (ℕ; zero; suc)
open import Data.Product.Base using (Σ-syntax; _,_)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Level using () renaming (_⊔_ to _⊔ˡ_)

open import QBS.Analysis.SgLinAlg using (module SgLinAlg)

open import Data.Real.Abstract.Solver.Ring CR

open CommutativeRing CR
  using (Carrier; _≈_; _+_; _*_; -_; 0#; 1#; refl; sym; trans; +-cong; *-cong; *-assoc; *-identityʳ; zeroʳ; setoid)
open SgLinAlg CR using (Vec; _≈V_; _·_; Σ; Σ-cong; Σ-scale; Σ-scaleʳ; Σ-swap; idM; idM-*Mv)
open import Relation.Binary.Reasoning.Setoid setoid

module _ {i} {I : Set i} where

  Spanning : ∀ {k} → (I → Vec k) → Set (c ⊔ˡ ℓ ⊔ˡ i)
  Spanning {k} gen = ∀ (v : Vec k) → Σ[ n ∈ ℕ ] Σ[ r ∈ Vec n ] Σ[ at ∈ (Fin n → I) ]
    v ≈V (λ j → Σ n (λ a → r a * gen (at a) j))

  Separating : ∀ {k} → (I → Vec k) → Set (c ⊔ˡ ℓ ⊔ˡ i)
  Separating {k} gen = ∀ (v w : Vec k) → (∀ x → gen x · v ≈ gen x · w) → v ≈V w

  private
    combine : ∀ {k} (gen : I → Vec k) (u : Vec k) n (r : Vec n) (at : Fin n → I) →
      u ≈V (λ j → Σ n (λ a → r a * gen (at a) j)) → ∀ v → u · v ≈ Σ n (λ a → r a * (gen (at a) · v))
    combine {k} gen u n r at eq v = begin
      Σ k (λ j → u j * v j)
        ≈⟨ Σ-cong k (λ j → trans (*-cong (eq j) refl) (Σ-scaleʳ n (v j) (λ a → r a * gen (at a) j))) ⟩
      Σ k (λ j → Σ n (λ a → (r a * gen (at a) j) * v j))
        ≈⟨ Σ-swap k n (λ j a → (r a * gen (at a) j) * v j) ⟩
      Σ n (λ a → Σ k (λ j → (r a * gen (at a) j) * v j))
        ≈⟨ Σ-cong n (λ a → trans (Σ-cong k (λ j → *-assoc (r a) (gen (at a) j) (v j)))
             (sym (Σ-scale k (r a) (λ j → gen (at a) j * v j)))) ⟩
      Σ n (λ a → r a * (gen (at a) · v)) ∎

  spans⇒separates : ∀ {k} (gen : I → Vec k) → Spanning gen → Separating gen
  spans⇒separates {k} gen spans v w same j = go (spans (idM j))
    where
    go : (Σ[ n ∈ ℕ ] Σ[ r ∈ Vec n ] Σ[ at ∈ (Fin n → I) ]
           idM j ≈V (λ l → Σ n (λ a → r a * gen (at a) l))) → v j ≈ w j
    go (n , r , at , eq) = begin
      v j                                    ≈⟨ sym (idM-*Mv v j) ⟩
      idM j · v                              ≈⟨ combine gen (idM j) n r at eq v ⟩
      Σ n (λ a → r a * (gen (at a) · v))    ≈⟨ Σ-cong n (λ a → *-cong refl (same (at a))) ⟩
      Σ n (λ a → r a * (gen (at a) · w))    ≈⟨ sym (combine gen (idM j) n r at eq w) ⟩
      idM j · w                              ≈⟨ idM-*Mv w j ⟩
      w j                                    ∎

  private
    eliminate : ∀ n (r F G : Vec n) p →
      Σ n (λ a → r a * (F a + (- (G a * p)))) ≈ Σ n (λ a → r a * F a) + (- (Σ n (λ a → r a * G a) * p))
    eliminate zero r F G p = solve 1 (λ p → con (+ 0) := con (+ 0) :+ (:- (con (+ 0) :* p))) refl p
    eliminate (suc n) r F G p = trans (+-cong refl (eliminate n _ _ _ p))
      (solve 6 (λ r F G p S T → r :* (F :+ (:- (G :* p))) :+ (S :+ (:- (T :* p)))
                               := (r :* F :+ S) :+ (:- ((r :* G :+ T) :* p))) refl
         (r zero) (F zero) (G zero) p (Σ n (λ a → r (suc a) * F (suc a))) (Σ n (λ a → r (suc a) * G (suc a))))

    reduced-dot : ∀ n (F P v : Vec n) g →
      Σ n (λ a → (F a + (- (g * P a))) * v a) ≈ (F · v) + (- (g * (P · v)))
    reduced-dot zero F P v g = solve 1 (λ g → con (+ 0) := con (+ 0) :+ (:- (g :* con (+ 0)))) refl g
    reduced-dot (suc n) F P v g = trans (+-cong refl (reduced-dot n _ _ _ g))
      (solve 6 (λ F P v g S T → (F :+ (:- (g :* P))) :* v :+ (S :+ (:- (g :* T)))
                               := (F :* v :+ S) :+ (:- (g :* (P :* v :+ T)))) refl
         (F zero) (P zero) (v zero) g ((λ a → F (suc a)) · (λ a → v (suc a))) ((λ a → P (suc a)) · (λ a → v (suc a))))

  module _ (find : (g : I → Carrier) → (Σ[ x ∈ I ] Σ[ y ∈ Carrier ] g x * y ≈ 1#) ⊎ (∀ x → g x ≈ 0#)) where

    separates⇒spans : ∀ k (gen : I → Vec k) → Separating gen → Spanning gen
    separates⇒spans zero gen sep v = 0 , (λ ()) , (λ ()) , λ ()
    separates⇒spans (suc k) gen sep v = go (find (λ x → gen x zero))
      where
      Result : Set (c ⊔ˡ ℓ ⊔ˡ i)
      Result = Σ[ n ∈ ℕ ] Σ[ r ∈ Vec n ] Σ[ at ∈ (Fin n → I) ] v ≈V (λ j → Σ n (λ a → r a * gen (at a) j))

      go : (Σ[ x ∈ I ] Σ[ y ∈ Carrier ] gen x zero * y ≈ 1#) ⊎ (∀ x → gen x zero ≈ 0#) → Result
      go (inj₂ none) = 0 , (λ ()) , (λ ()) , λ j →
        trans (sym (*-identityʳ (v j))) (trans (*-cong refl one≈zero) (zeroʳ (v j)))
        where
        unit zeros : Vec (suc k)
        unit = idM zero
        zeros _ = 0#

        flat : ∀ x → gen x · unit ≈ gen x · zeros
        flat x = begin
          gen x zero * 1# + Σ k (λ j → gen x (suc j) * 0#)
            ≈⟨ +-cong (trans (*-cong (none x) refl) (solve 0 (con (+ 0) :* con (+ 1) := con (+ 0) :* con (+ 0)) refl))
                      refl ⟩
          0# * 0# + Σ k (λ j → gen x (suc j) * 0#)
            ≈⟨ +-cong (*-cong (sym (none x)) refl) refl ⟩
          gen x zero * 0# + Σ k (λ j → gen x (suc j) * 0#) ∎

        one≈zero : 1# ≈ 0#
        one≈zero = sep unit zeros flat zero
      go (inj₁ (x₀ , y , inv)) = suc n , r′ , at′ , equal
        where
        p : Vec (suc k)
        p j = y * gen x₀ j

        gen′ : I → Vec k
        gen′ x j = gen x (suc j) + (- (gen x zero * p (suc j)))

        lift : Vec k → Vec (suc k)
        lift u zero    = - ((λ j → p (suc j)) · u)
        lift u (suc j) = u j

        lift-dot : ∀ x u → gen x · lift u ≈ gen′ x · u
        lift-dot x u = trans
          (solve 3 (λ g s t → g :* (:- s) :+ t := t :+ (:- (g :* s))) refl
             (gen x zero) ((λ j → p (suc j)) · u) ((λ j → gen x (suc j)) · u))
          (sym (reduced-dot k (λ j → gen x (suc j)) (λ j → p (suc j)) u (gen x zero)))

        sep′ : Separating gen′
        sep′ u w same j = sep (lift u) (lift w)
          (λ x → trans (lift-dot x u) (trans (same x) (sym (lift-dot x w)))) (suc j)

        d : Vec k
        d j = v (suc j) + (- (v zero * p (suc j)))

        rest = separates⇒spans k gen′ sep′ d
        n = Data.Product.Base.proj₁ rest
        r = Data.Product.Base.proj₁ (Data.Product.Base.proj₂ rest)
        at = Data.Product.Base.proj₁ (Data.Product.Base.proj₂ (Data.Product.Base.proj₂ rest))
        eq = Data.Product.Base.proj₂ (Data.Product.Base.proj₂ (Data.Product.Base.proj₂ rest))

        T β : Carrier
        T = Σ n (λ a → r a * gen (at a) zero)
        β = (v zero + (- T)) * y

        r′ : Vec (suc n)
        r′ zero    = β
        r′ (suc a) = r a

        at′ : Fin (suc n) → I
        at′ zero    = x₀
        at′ (suc a) = at a

        equal : v ≈V (λ j → Σ (suc n) (λ a → r′ a * gen (at′ a) j))
        equal zero = sym (begin
          β * gen x₀ zero + T
            ≈⟨ +-cong (solve 3 (λ a y g → (a :* y) :* g := a :* (g :* y)) refl (v zero + (- T)) y (gen x₀ zero)) refl ⟩
          (v zero + (- T)) * (gen x₀ zero * y) + T
            ≈⟨ +-cong (*-cong refl inv) refl ⟩
          (v zero + (- T)) * 1# + T
            ≈⟨ solve 2 (λ v T → (v :+ (:- T)) :* con (+ 1) :+ T := v) refl (v zero) T ⟩
          v zero ∎)
        equal (suc j) = sym (begin
          β * gen x₀ (suc j) + U
            ≈⟨ +-cong (*-assoc (v zero + (- T)) y (gen x₀ (suc j))) refl ⟩
          (v zero + (- T)) * p (suc j) + U
            ≈⟨ solve 4 (λ v T p U → (v :+ (:- T)) :* p :+ U := (U :+ (:- (T :* p))) :+ v :* p) refl
                 (v zero) T (p (suc j)) U ⟩
          (U + (- (T * p (suc j)))) + v zero * p (suc j)
            ≈⟨ +-cong (sym (trans (eq j)
                 (eliminate n r (λ a → gen (at a) (suc j)) (λ a → gen (at a) zero) (p (suc j))))) refl ⟩
          d j + v zero * p (suc j)
            ≈⟨ solve 3 (λ a v p → (a :+ (:- (v :* p))) :+ v :* p := a) refl (v (suc j)) (v zero) (p (suc j)) ⟩
          v (suc j) ∎)
          where
          U = Σ n (λ a → r a * gen (at a) (suc j))
