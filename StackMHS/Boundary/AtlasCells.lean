module

public import StackMHS.Boundary.AtlasCharts
public import StackMHS.Boundary.OrderedFull
public import StackMHS.Hodge.ComponentEqualizer

/-!
# The coequalizer of the Čech rows is the geometric complex with repetitions

Compare both atlas faces before passing to the coequalizers. In the
normalization direction the comparison respects each deletion, including
the morphism to the ambient components in arity zero.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory Opposite
open scoped Simplicial

namespace StackMHS.Boundary.NCAtlas
open Ordered Descent.Groupoid Betti.ComponentEqualizer

namespace ComponentQuotient
variable {X Y U V : Scheme.{0}} {s t : Y ⟶ X} {f g : V ⟶ U}

abbrev quotient (s t : Y ⟶ X) :=
  Function.Coequalizer s.continuous.connectedComponentsMap t.continuous.connectedComponentsMap

abbrev classOf (s t : Y ⟶ X) : ConnectedComponents X → quotient s t :=
  Function.Coequalizer.mk _ _

def onQuotient (a : X ≅ U) (b : Y ≅ V)
    (hs : s ≫ a.hom = b.hom ≫ f) (ht : t ≫ a.hom = b.hom ≫ g) : quotient s t → quotient f g :=
  Function.Coequalizer.desc _ _ (classOf f g ∘ componentEquiv a) (by
    funext x
    obtain ⟨y, rfl⟩ := ConnectedComponents.surjective_coe x
    change classOf f g (.mk ((s ≫ a.hom) y)) = classOf f g (.mk ((t ≫ a.hom) y))
    rw [hs, ht]
    exact Function.Coequalizer.condition f.continuous.connectedComponentsMap
      g.continuous.connectedComponentsMap (ConnectedComponents.mk (b.hom y)))

def quotientEquiv (a : X ≅ U) (b : Y ≅ V)
    (hs : s ≫ a.hom = b.hom ≫ f) (ht : t ≫ a.hom = b.hom ≫ g) : quotient s t ≃ quotient f g where
  toFun := onQuotient a b hs ht
  invFun := onQuotient a.symm b.symm
    (by rw [Iso.symm_hom, Iso.symm_hom, ← cancel_epi b.hom, Iso.hom_inv_id_assoc, ← Category.assoc, ← hs,
      Category.assoc, Iso.hom_inv_id, Category.comp_id])
    (by rw [Iso.symm_hom, Iso.symm_hom, ← cancel_epi b.hom, Iso.hom_inv_id_assoc, ← Category.assoc, ← ht,
      Category.assoc, Iso.hom_inv_id, Category.comp_id])
  left_inv x := by
    obtain ⟨c, rfl⟩ := Function.Coequalizer.mk_surjective _ _ x
    exact congrArg (classOf s t) ((componentEquiv a).symm_apply_apply c)
  right_inv x := by
    obtain ⟨c, rfl⟩ := Function.Coequalizer.mk_surjective _ _ x
    exact congrArg (classOf f g) ((componentEquiv a).apply_symm_apply c)
end ComponentQuotient

variable (A : NCAtlas (Sp ℂ)) [IsSFT A.groupoid.objects.hom] [IsSFT A.groupoid.arrows.hom]

/-- Degree zero before the usual shift by one. -/
def ambientCells : components A.ambient ≃ A.fullBoundary.Cell 0 :=
  ComponentQuotient.quotientEquiv (s := (A.ambient.δ (0 : Fin 2)).hom) (t := (A.ambient.δ (1 : Fin 2)).hom)
    (f := A.groupoid.source.left) (g := A.groupoid.target.left)
    ((SFT.forget _).mapIso (objectsIso A.groupoid))
    ((SFT.forget _).mapIso (arrowsIso A.groupoid))
    (congrArg SFT.Hom.hom (delta_source A.groupoid))
    (congrArg SFT.Hom.hom (delta_target A.groupoid))

/-- Components of a nonempty Čech row, with all branches ordered. -/
def rowCells (j : ℕ) :
    components (A.resolution _⦋j⦌) ≃ A.fullBoundary.Cell (j+1) :=
  ComponentQuotient.quotientEquiv (A.objectsPower (op ⦋j⦌)) (A.arrowsPower (op ⦋j⦌))
    (A.arrowsPower_source _) (A.arrowsPower_target _)

theorem rowCells_mk (j : ℕ) (x : ConnectedComponents ((A.resolution _⦋j⦌) _⦋0⦌).X) :
    A.rowCells j (Betti.ComponentEqualizer.mk _ x) =
      A.fullProjection.app (j+1) (componentEquiv (A.objectsPower (op ⦋j⦌)) x) := rfl

theorem rowCells_face (j : ℕ) (i : Fin (j+2)) (x : components (A.resolution _⦋j + 1⦌)) :
    A.rowCells j (Betti.ComponentEqualizer.map (A.resolution.δ i) x) =
      A.fullBoundary.face i (A.rowCells (j+1) x) := by
  obtain ⟨c, rfl⟩ := mk_surjective _ x
  obtain ⟨z, rfl⟩ := ConnectedComponents.surjective_coe c
  exact congrArg (fun f => A.fullProjection.app (j+1) (ConnectedComponents.mk (f z)))
    (A.objectsPower_map (SimplexCategory.δ i).op)

theorem rowCells_augmentation (x : components (A.resolution _⦋0⦌)) :
    A.ambientCells (Betti.ComponentEqualizer.map (A.toAmbient (op ⦋0⦌)) x) =
      A.fullBoundary.face (0 : Fin 1) (A.rowCells 0 x) := by
  obtain ⟨c, rfl⟩ := mk_surjective _ x
  obtain ⟨z, rfl⟩ := ConnectedComponents.surjective_coe c
  have e : powerMap A.branchMap (0 : Fin 1).succAboveEmb = fibrePowerProj A.branchMap 1 := by
    have h := powerMap_proj A.branchMap (0 : Fin 1).succAboveEmb
    exact (Category.comp_id _).symm.trans h
  have h := (A.objectsPower_proj (op ⦋0⦌)).symm
  rw [← e] at h
  exact congrArg (fun f => A.fullProjection.app 0 (ConnectedComponents.mk (f z))) h

end StackMHS.Boundary.NCAtlas
