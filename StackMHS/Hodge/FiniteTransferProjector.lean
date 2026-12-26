module

public import StackMHS.Hodge.FiniteTransfer
public import StackMHS.Weights.FiniteTransferMHS

/-!
# A canonical Hodge retraction from the vertex scheme

Pull back along d₁ and average along d₀. The two cartesian face
squares in dimension two imply that the result is invariant. This
Reynolds operator factors through stable cohomology and splits the
vertex restriction. Its naturality requires the d₀-square of the
morphism of diagrams to be cartesian.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open StackMHS.Betti StackMHS.Betti.FiniteTransfer
open StackMHS.Weights.SimplicialTower
open scoped Simplicial StackMHS.Betti

namespace StackMHS.Weights.FiniteTransfer

open MHSCat

variable {K : Type} [Field K] (s : K →+* ℂ) {X Y : SimplicialObject (SchFT K)}
    (n : ℕ) (hY : Cartesian Y)

/-- The normalized transfer along a first face as a Hodge morphism. -/
def firstTransfer (p : ℕ) :
    MHSCat.of (schemeMHS s n (Y _⦋p+1⦌)) ⟶
      MHSCat.of (schemeMHS s n (Y _⦋p⦌)) :=
  have := hY.proper p
  have := hY.etale p
  ofHom (morphism s (Y.δ 0) n)

@[reassoc]
theorem firstTransfer_leftInverse :
    facePull s Y n 0 ≫ firstTransfer s n hY 0 = 𝟙 _ := by
  have := hY.proper 0
  have := hY.etale 0
  exact hom_ext (LinearMap.ext
    ((cover (Sp.pt s) (Y.δ (0 : Fin 2))).transferH_pullH
      (surjective_first (Sp.pt s) Y 0)))

@[reassoc]
theorem firstTransfer_face (j : Fin 2) :
    firstTransfer s n hY 0 ≫ facePull s Y n j =
      ofHom (schemePull s n (Y.δ j.succ)) ≫ firstTransfer s n hY 1 := by
  have := hY.proper 0
  have := hY.etale 0
  have := hY.proper 1
  have := hY.etale 1
  exact (morphism_baseChange s _ n (hY.cartesian j)).symm

/-- Projector onto invariant classes in the cohomology of the vertices. -/
abbrev projector := facePull s Y n 1 ≫ firstTransfer s n hY 0

theorem projector_invariant :
    projector s n hY ≫ facePull s Y n 0 = projector s n hY ≫ facePull s Y n 1 := by
  have e : facePull s Y n 1 ≫ ofHom (schemePull s n (Y.δ (0 : Fin 2).succ)) =
      facePull s Y n 1 ≫ ofHom (schemePull s n (Y.δ (1 : Fin 2).succ)) := by
    have k : Y.δ (0 : Fin 2).succ ≫ Y.δ (1 : Fin 2) =
        Y.δ (1 : Fin 2).succ ≫ Y.δ (1 : Fin 2) :=
      (Y.δ_comp_δ (le_refl (1 : Fin 2))).symm
    exact (singularPull_comp s n _ _).symm.trans
      ((congrArg (singularPull s n) k).trans (singularPull_comp s n _ _))
  unfold projector
  erw [Category.assoc, Category.assoc, firstTransfer_face, firstTransfer_face,
    ← Category.assoc, ← Category.assoc, e]

@[reassoc]
theorem projector_fixed {A : MHSCat.{0}} (f : A ⟶ MHSCat.of (schemeMHS s n (Y _⦋0⦌)))
    (h : f ≫ facePull s Y n 0 = f ≫ facePull s Y n 1) :
    f ≫ projector s n hY = f := by
  unfold projector
  erw [← Category.assoc, ← h, Category.assoc, firstTransfer_leftInverse, Category.comp_id]

@[reassoc (attr := simp)]
theorem projector_idempotent :
    projector s n hY ≫ projector s n hY = projector s n hY :=
  projector_fixed s n hY _ (projector_invariant s n hY)

/-- Canonical projection to stable cohomology in mixed Hodge structures. -/
def vertexRetraction :
    MHSCat.of (schemeMHS s n (Y _⦋0⦌)) ⟶ MHSCat.of (simplicialMHS s n Y) :=
  equalizer.lift _ (projector_invariant s n hY) ≫ (matchingIso s n hY).inv

@[reassoc]
theorem vertexRetraction_restrict :
    vertexRetraction s n hY ≫ vertexRestriction s Y n = projector s n hY := by
  rw [vertexRetraction, ← matchingIso_ι s n hY, Category.assoc, Iso.inv_hom_id_assoc,
    equalizer.lift_ι]

@[reassoc (attr := simp)]
theorem restrict_vertexRetraction :
    vertexRestriction s Y n ≫ vertexRetraction s n hY = 𝟙 _ := by
  have := vertex_mono s n hY
  rw [← cancel_mono (vertexRestriction s Y n), Category.assoc, vertexRetraction_restrict,
    projector_fixed s n hY _ (vertex_condition s n hY), Category.id_comp]

section Naturality

variable (hX : Cartesian X) (f : X ⟶ Y)
    (hf : IsPullback (f.app (op ⦋1⦌)) (X.δ 0) (Y.δ 0) (f.app (op ⦋0⦌)))

include hf

@[reassoc]
theorem projector_natural :
    ofHom (schemePull s n (f.app (op ⦋0⦌))) ≫ projector s n hX =
      projector s n hY ≫ ofHom (schemePull s n (f.app (op ⦋0⦌))) := by
  have := hX.proper 0
  have := hX.etale 0
  have := hY.proper 0
  have := hY.etale 0
  have e : ofHom (schemePull s n (f.app (op ⦋1⦌))) ≫ firstTransfer s n hX 0 =
      firstTransfer s n hY 0 ≫ ofHom (schemePull s n (f.app (op ⦋0⦌))) :=
    morphism_baseChange s _ n hf
  unfold projector
  erw [← Category.assoc, face_natural, Category.assoc, e, Category.assoc]

@[reassoc]
theorem vertexRetraction_natural :
    ofHom (schemePull s n (f.app (op ⦋0⦌))) ≫ vertexRetraction s n hX =
      vertexRetraction s n hY ≫ ofHom (simplicialPull s n f) := by
  have := vertex_mono s n hX
  rw [← cancel_mono (vertexRestriction s X n), Category.assoc, Category.assoc,
    vertexRetraction_restrict, vertexRestriction_natural, vertexRetraction_restrict_assoc,
    projector_natural s n hY hX f hf]
  exact Category.assoc ..

end Naturality

end StackMHS.Weights.FiniteTransfer
