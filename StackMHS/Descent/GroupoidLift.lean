module

public import StackMHS.Descent.GroupoidMap
public import StackMHS.Descent.RelativeVertices

/-!
# Fully faithful maps of groupoid schemes lift simplices from vertices

On each test scheme, lifting a simplex of the Stacks groupoid nerve is
lifting a functor from a finite ordinal. For a fully faithful functor the
object lifts determine all morphisms, including the composition laws.
This gives the relative zero-coskeleton condition for the associated map
of simplicial schemes, and hence also on the SFT diagrams.
-/

@[expose] public noncomputable section

open CategoryTheory Limits Opposite AlgebraicGeometry
open Stacks.Groupoids Stacks.Groupoids.GroupoidScheme
open scoped Simplicial

universe u

namespace StackMHS.Descent.Groupoid

open RelativeVertices

/-- Any diagram lifts uniquely along a fully faithful functor once the
objects have been lifted. The equalities here are on the nose. -/
theorem lift_functor {C D J : Type*} [Category* C] [Category* D] [Category* J]
    {F : C ⥤ D} (hf : F.FullyFaithful) (y : J ⥤ D)
    (v : J → C) (hv : ∀ i, F.obj (v i) = y.obj i) :
    ∃! x : J ⥤ C, x ⋙ F = y ∧ ∀ i, x.obj i = v i := by
  let x : J ⥤ C :=
    { obj := v
      map := fun {i j} g => hf.preimage (eqToHom (hv i) ≫ y.map g ≫ eqToHom (hv j).symm)
      map_id := fun i => hf.map_injective (by simp)
      map_comp := fun g h => hf.map_injective (by simp) }
  have hx : x ⋙ F = y := by
    refine CategoryTheory.Functor.ext hv ?_
    intro i j g
    exact hf.map_preimage _
  refine ⟨x, ⟨hx, fun i => rfl⟩, ?_⟩
  rintro z ⟨he, ho⟩
  refine CategoryTheory.Functor.ext ho ?_
  intro i j g
  apply hf.map_injective
  rw [F.map_comp, F.map_comp, eqToHom_map, eqToHom_map]
  exact CategoryTheory.Functor.congr_hom (he.trans hx.symm) g

variable {S : Scheme.{u}} {G H : GroupoidScheme S} (f : GroupoidScheme.Hom G H)
    (X : G.GroupoidSimplicialScheme) (Y : H.GroupoidSimplicialScheme)

/-- Vertices of a represented simplex agree with objects of its string. -/
theorem pointEquiv_vertex {n : ℕ} {T : Over S} (x : T ⟶ X.simplicialScheme _⦋n⦌)
    (i : Fin (n + 1)) :
    ((X.pointEquiv n T x).obj i).unop =
      (x ≫ vertex X.simplicialScheme i) ≫ X.objectsIso.hom := by
  unfold vertex
  rw [← X.pointEquiv_zero, X.pointEquiv_map]
  rfl

/-- Relative zero-coskeletality on arbitrary test schemes. -/
theorem lifts_mapDiagram (hf : ∀ T, (f.evaluation T).FullyFaithful) :
    Lifts (mapDiagram f X Y) := by
  intro n T y v hv
  have h := lift_functor (hf T).op (Y.pointEquiv n T y)
    (fun i => op (show G.Evaluation T from v i ≫ X.objectsIso.hom)) (by
      intro i
      apply Opposite.unop_injective
      change (v i ≫ X.objectsIso.hom) ≫ f.mapObjects = _
      rw [pointEquiv_vertex, Category.assoc, ← mapDiagram_objects, ← Category.assoc, hv])
  refine ((X.pointEquiv n T).existsUnique_congr ?_).mpr h
  intro x
  apply and_congr
  · rw [← (Y.pointEquiv n T).injective.eq_iff, mapDiagram_point]
  · apply forall_congr'
    intro i
    rw [← Opposite.unop_injective.eq_iff, pointEquiv_vertex]
    exact (cancel_mono X.objectsIso.hom).symm

/-- A test map into a separated finite-type scheme is the same in both
the ambient slice and the restricted category. -/
def pointsEquiv (T : SFT S) (Z : Over S) [IsSFT Z.hom] :
    (T ⟶ ofOver Z) ≃ (Over.mk T.π ⟶ Z) where
  toFun p := Over.homMk p.hom p.over
  invFun p := ⟨p.left, Over.w p⟩
  left_inv _ := SFT.Hom.ext rfl
  right_inv _ := Over.OverMorphism.ext rfl

theorem lifts_diagramMap {A B : SimplicialObject (Over S)}
    (ha : ∀ i, IsSFT (A.obj i).hom) (hb : ∀ i, IsSFT (B.obj i).hom) {g : A ⟶ B}
    (hg : Lifts g) : Lifts (diagramMap A B ha hb g) := by
  intro n T y v hv
  let E (i) := @pointsEquiv S T (A.obj i) (ha i)
  let F (i) := @pointsEquiv S T (B.obj i) (hb i)
  have h := hg n (Over.mk T.π) (F (op ⦋n⦌) y) (fun i => E (op ⦋0⦌) (v i)) (fun i =>
    Over.OverMorphism.ext (congrArg (fun p => p.hom) (hv i)))
  refine ((E (op ⦋n⦌)).existsUnique_congr ?_).mpr h
  intro x
  apply and_congr
  · exact ((F (op ⦋n⦌)).injective.eq_iff).symm
  · exact forall_congr' fun i => ((E (op ⦋0⦌)).injective.eq_iff).symm

variable [IsSFT G.objects.hom] [IsSFT G.arrows.hom]
    [IsSFT H.objects.hom] [IsSFT H.arrows.hom]

/-- The nerve of a fully faithful morphism of groupoid schemes is
relatively zero-coskeletal. -/
theorem lifts_nerveMap (hf : ∀ T, (f.evaluation T).FullyFaithful) :
    Lifts (nerveMap f) :=
  lifts_diagramMap _ _ (lifts_mapDiagram f _ _ hf)

end StackMHS.Descent.Groupoid
