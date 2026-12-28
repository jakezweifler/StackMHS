module

public import StackMHS.Duality.GermRelativeDiagram

/-!
# Descent of the complex of vanishing germs

The ambient cutoff may have support meeting the closed subspace. In a
cartesian square every lift of a point in that subspace lies over the
subspace. Thus the weighted sum along the first face preserves vanishing
and the ambient row contraction restricts to a relative contraction.
-/

@[expose] public noncomputable section

open CategoryTheory Opposite AlgebraicGeometry
open OAI.NumberTheory.Transcendence
open StackMHS.Descent StackMHS.Descent.SimplicialCell
open scoped Simplicial

namespace StackMHS.Betti.GermSum.Relative

variable {S : Scheme.{0}} {s : S.pt ℂ} {X : Arrow (SimplicialObject (SFT S))}
    (h : Faces X.right) (hp : IsCartesian X.hom)
    {c : (cochains (level s X.right 0)).E 0}
    (hc : ProperSupport (drop s X.right 0) (along s X.right 0 c))

abbrev subcomplex (s : S.pt ℂ) (X : Arrow (SimplicialObject (SFT S))) (p : ℕ) :=
  vanishing (Set.range (atLevel s X.hom p))

include hp in
theorem mem_locus_of_drop {p : ℕ} {z : level s X.right (p+1)}
    (hz : drop s X.right p z ∈ Set.range (atLevel s X.hom p)) :
    z ∈ Set.range (atLevel s X.hom (p+1)) := by
  obtain ⟨y,hy⟩ := hz
  obtain ⟨x,⟨hx,_⟩,_⟩ := FiniteTransfer.cart s (hp.face_square (0 : Fin (p+2))) y z hy.symm
  exact ⟨x,hx⟩

include hp in
theorem average_mem (p : ℕ) (q : ℤ)
    (x : (cochains (level s X.right (p+1))).E q) (hx : x ∈ subcomplex s X (p+1) q) :
    average _ (h.localHomeo s p) _ (along_proper h hc p) q x ∈ subcomplex s X p q := by
  rw [subcomplex, mem_vanishing_iff] at hx ⊢
  intro y hy
  obtain ⟨z,hz,rfl⟩ := support_push _ (h.localHomeo s p) (act (along s X.right p c) x)
    (properSupport_of_subset _ (along_proper h hc p) (support_act _ _)) hy
  exact fun he => hx (support_act_right _ _ hz) (mem_locus_of_drop hp he)

def averageVanishing (p : ℕ) (q : ℤ) :
    (subcomplex s X (p+1)).cx.E q →+ (subcomplex s X p).cx.E q :=
  ((average _ (h.localHomeo s p) _ (along_proper h hc p) q).comp
    (subcomplex s X (p+1)).val).codRestrict _ fun x =>
      average_mem h hp hc p q _ ((subcomplex s X (p+1)).val_mem x)

include hp in
theorem positiveRows (hn : Normalized s h c) :
    PositiveRows (diagram s) (augment X) := by
  obtain ⟨hc, hone⟩ := hn
  apply positiveRows_of_contraction _ _ (averageVanishing h hp hc)
  · intro p q x
    apply (subcomplex s X p).val_ext
    exact average_pull _ _ _ _ (sumAlong_one h hc hone p) ((subcomplex s X p).val x)
  · intro p i q x
    apply (subcomplex s X (p+1)).val_ext
    exact average_square _ (h.localHomeo s p) _ (along_proper h hc p) _
      (h.localHomeo s (p+1)) _ _ (h.comm s i) (h.lift s i) _ (along_proper h hc (p+1))
      (along_succ s X.right i c) ((subcomplex s X (p+1)).val x)

include hp in
theorem inv_bijective (hn : Normalized s h c) {n : ℕ} {a : ℤ} (ha : a < (n : ℤ)) :
    Function.Bijective ((fromInvariant (diagram s) (augment X) n).H a) :=
  bijective_fromInvariant (diagram s) (augment X) (positiveRows h hp hn)
    (b := 0) (column_ge s X) (by omega)

/-- Invariants determine the total cohomology already in the finite stable range. -/
def invariantEquiv (hn : Normalized s h c) {n : ℕ} {a : ℤ} (ha : a < (n : ℤ)) :
    (invariant s X).H a ≃ₗ[ℚ] (total (diagram s) (augment X) n).H a :=
  LinearEquiv.ofBijective ((fromInvariant (diagram s) (augment X) n).H a).toRatLinearMap
    (inv_bijective h hp hn ha)

end StackMHS.Betti.GermSum.Relative
