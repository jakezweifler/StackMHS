module

public import StackMHS.Weights.ProjectiveSimplicialMap
public import StackMHS.Hodge.GradedDual

/-!
# Pure vertices and invariant classes

The equalizer on the nth grade recovers an equalizer on ungraded
cohomology as soon as the vertex cohomology is pure. The arrow scheme
may be singular. The actual restriction factors through the canonical
highest-weight quotient, with image equal to that equalizer.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open OAI.NumberTheory.Transcendence StackMHS.Betti
open scoped Simplicial

universe u

namespace StackMHS.MHSCat

variable {A B T : MHSCat.{u}} {w : ℤ} (f g : A ⟶ B)

/-- On maps from a pure object, the corresponding grade detects equality. -/
theorem eq_of_pure_source (hA : A.str.IsPure w)
    (h : (grWeight w).map f = (grWeight w).map g) : f = g := by
  apply sub_eq_zero.mp
  apply eq_zero_of_grWeight_map_eq_zero
  intro i
  by_cases hi : i = w
  · subst i
    rw [Functor.map_sub, h, sub_self]
  · exact ((isPure_iff_grWeight_zero A w).mp hA i hi).eq_of_src _ _

theorem pure_equalizer_iff (hA : A.str.IsPure w) (hT : T.str.IsPure w) (t : T ⟶ A) :
    t ≫ f = t ≫ g ↔ (t ≫ (pureGrWeightIso hA).hom) ≫ (grWeight w).map f =
      (t ≫ (pureGrWeightIso hA).hom) ≫ (grWeight w).map g := by
  rw [pureGrWeightIso_naturality t hT hA, Category.assoc, Category.assoc,
    ← Functor.map_comp, ← Functor.map_comp, cancel_epi (pureGrWeightIso hT).hom]
  exact ⟨congrArg _, eq_of_pure_source _ _ hT⟩

/-- An equalizer with pure source can be computed on the corresponding
grade. No condition on weights of the target is needed. -/
def pureEqualizerIso (hA : A.str.IsPure w) :
    equalizer ((grWeight w).map f) ((grWeight w).map g) ≅ equalizer f g := by
  let i := equalizer.ι ((grWeight w).map f) ((grWeight w).map g)
  let e := pureGrWeightIso hA
  have hp : (equalizer ((grWeight w).map f) ((grWeight w).map g)).str.IsPure w :=
    isPure_of_mono i (A.str.isPure_grWeight w)
  have h : (i ≫ e.inv) ≫ f = (i ≫ e.inv) ≫ g := by
    apply (pure_equalizer_iff f g hA hp _).mpr
    change ((i ≫ e.inv) ≫ e.hom) ≫ _ = ((i ≫ e.inv) ≫ e.hom) ≫ _
    rw [Category.assoc i, Iso.inv_hom_id, Category.comp_id]
    exact equalizer.condition _ _
  have k := (pure_equalizer_iff f g hA (isPure_of_mono (equalizer.ι f g) hA)
    (equalizer.ι f g)).mp (equalizer.condition _ _)
  refine ⟨equalizer.lift _ h, equalizer.lift _ k, ?_, ?_⟩
  · apply equalizer.hom_ext
    rw [Category.assoc, equalizer.lift_ι, ← Category.assoc, equalizer.lift_ι, Category.id_comp]
    exact (Category.assoc i e.inv e.hom).trans (by rw [Iso.inv_hom_id, Category.comp_id])
  · apply equalizer.hom_ext
    rw [Category.assoc, equalizer.lift_ι, ← Category.assoc, equalizer.lift_ι, Category.id_comp]
    exact (Category.assoc (equalizer.ι f g) e.hom e.inv).trans (by rw [Iso.hom_inv_id, Category.comp_id])

@[reassoc]
theorem pureEqualizerIso_ι (hA : A.str.IsPure w) :
    (pureEqualizerIso f g hA).hom ≫ equalizer.ι _ _ =
      equalizer.ι _ _ ≫ (pureGrWeightIso hA).inv :=
  equalizer.lift_ι _ _

/-- The canonical arrow to the highest weight grade. -/
abbrev projectGrade (hT : T.str.W w = ⊤) : T ⟶ (grWeight w).obj T :=
  ofHom (T.str.projectTopWeight w hT)

instance (hT : T.str.W w = ⊤) : Epi (projectGrade (T := T) hT) :=
  (epi_iff_surjective _).mpr (T.str.projectTopWeight_surjective _ hT)

/-- The natural grade map out of an upper-bounded object, followed by
the identification of the pure target, is the original map. -/
@[reassoc]
theorem projectTopWeight_factor (t : T ⟶ A) (hT : T.str.W w = ⊤) (hA : A.str.IsPure w) :
    projectGrade (T := T) hT ≫ (grWeight w).map t ≫ (pureGrWeightIso hA).inv = t := by
  have := isIso_weightι_of_pure hA
  have := isIso_grWeightπ_of_pure hA
  have k : (weightι w).app T ≫ projectGrade (T := T) hT = (grWeightπ w).app T :=
    hom_ext (LinearMap.ext fun _ => rfl)
  have : Epi ((weightι w).app T) :=
    (epi_iff_surjective _).mpr fun x => ⟨⟨x,hT.symm ▸ Submodule.mem_top⟩,rfl⟩
  apply (cancel_epi ((weightι w).app T)).mp
  erw [← Category.assoc, k, ← Category.assoc, ← (grWeightπ w).naturality, Category.assoc]
  change (weight w).map t ≫ (grWeightπ w).app A ≫
    inv ((grWeightπ w).app A) ≫ (weightι w).app A = _
  rw [IsIso.hom_inv_id_assoc, (weightι w).naturality, Functor.id_map]

/-- If a restriction induces the indicated graded comparison, it already
surjects onto the ordinary equalizer. -/
theorem exact_of_top_equalizer (t : T ⟶ A) (hT : T.str.W w = ⊤) (hA : A.str.IsPure w)
    (e : (grWeight w).obj T ≅ equalizer ((grWeight w).map f) ((grWeight w).map g))
    (he : e.hom ≫ equalizer.ι _ _ = (grWeight w).map t) :
    Function.Exact (hom t).toLinearMap ((hom f).toLinearMap - (hom g).toLinearMap) := by
  let r : T ⟶ equalizer f g :=
    projectGrade (T := T) hT ≫ e.hom ≫ (pureEqualizerIso f g hA).hom
  have hr : r ≫ equalizer.ι _ _ = t := by
    unfold r
    rw [Category.assoc, Category.assoc, pureEqualizerIso_ι, ← Category.assoc e.hom, he,
      projectTopWeight_factor]
  have hs : Epi r := by unfold r; infer_instance
  let S := ShortComplex.mk (equalizer.ι f g) (f - g)
    (by rw [Preadditive.comp_sub, equalizer.condition, sub_self])
  have hS := (exact_iff S).mp (S.exact_of_f_is_kernel
    (Preadditive.isLimitKernelForkOfFork (limit.isLimit (parallelPair f g))))
  change Function.Exact (hom (equalizer.ι f g)).toLinearMap (hom (f - g)).toLinearMap at hS
  rw [← hr]
  change Function.Exact ((hom (equalizer.ι f g)).toLinearMap.comp (hom r).toLinearMap)
    ((hom f).toLinearMap - (hom g).toLinearMap)
  rw [LinearMap.exact_iff, LinearMap.range_comp, LinearMap.range_eq_top.mpr
    ((epi_iff_surjective _).mp hs), Submodule.map_top]
  rw [sub_eq_add_neg] at hS ⊢
  exact hS.linearMap_ker_eq

end StackMHS.MHSCat

namespace StackMHS.Weights.SimplicialTower

open MHSCat

variable {K : Type} [Field K] (s : K →+* ℂ) (Y : SimplicialObject (SchFT K))
    (n : ℕ) (hY : ∀ p : ℕ, IsProper (Y _⦋p⦌).π)

/-- The ordinary vertex and arrow groups, with the two pullbacks. -/
abbrev facePull (j : Fin 2) := ofHom (schemePull s n (Y.δ j))

/-- When the vertex cohomology is pure, the highest grade of the total
cohomology is the ungraded equalizer on the first two levels. -/
def properPureMatchingIso (hp : (schemeMHS s n (Y _⦋0⦌)).IsPure n) :
    (grWeight n).obj (of (simplicialMHS s n Y)) ≅
      equalizer (facePull s Y n 0) (facePull s Y n 1) :=
  properMatchingIso s Y n hY ≪≫ pureEqualizerIso _ _ hp

@[reassoc]
theorem properPureMatchingIso_ι (hp : (schemeMHS s n (Y _⦋0⦌)).IsPure n) :
    projectGrade (T := of (simplicialMHS s n Y)) (proper_upper s Y hY n) ≫
        (properPureMatchingIso s Y n hY hp).hom ≫ equalizer.ι _ _ = vertexRestriction s Y n := by
  erw [properPureMatchingIso, Iso.trans_hom, Category.assoc, pureEqualizerIso_ι,
    ← Category.assoc (properMatchingIso s Y n hY).hom, properMatchingIso_ι]
  exact projectTopWeight_factor _ _ hp

include hY in
/-- Restriction on ungraded cohomology has image the full equalizer,
with no hypothesis on singularities of the level of arrows. -/
theorem proper_vertex_exact (hp : (schemeMHS s n (Y _⦋0⦌)).IsPure n) :
    Function.Exact (hom (vertexRestriction s Y n)).toLinearMap
      ((schemePull s n (Y.δ (0 : Fin 2))).toLinearMap -
        (schemePull s n (Y.δ (1 : Fin 2))).toLinearMap) :=
  exact_of_top_equalizer (facePull s Y n 0) (facePull s Y n 1) (vertexRestriction s Y n)
    (proper_upper s Y hY n) hp (properMatchingIso s Y n hY) (properMatchingIso_ι s Y n hY)

end StackMHS.Weights.SimplicialTower
