module

public import StackMHS.Hodge.EtaleSimplicialOpen
public import StackMHS.Descent.RelativeVertices
public import StackMHS.Betti.Point.Sub
import Mathlib.AlgebraicGeometry.Morphisms.UniversallyOpen

/-!
# Restricting a simplicial scheme to an invariant open

An open of level zero with equal pullbacks along the two faces pulls
back to the same open along every vertex. This selects a simplicial open
subscheme cartesian over every transition. In particular restriction
preserves the cartesian face squares needed for finite étale transfer.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory Opposite
open StackMHS.Descent.RelativeVertices
open scoped Simplicial

namespace StackMHS.Betti.EtaleSimplicial

variable {K : Type} [Field K] (Y : SimplicialObject (SchFT K))
    (V : (Y _⦋0⦌).X.Opens) (hv : source Y ⁻¹ᵁ V = target Y ⁻¹ᵁ V)

/-- The selected open at each level, using the first vertex. -/
def levelOpen (n : ℕ) : (Y _⦋n⦌).X.Opens := (vertex Y (0 : Fin (n + 1))).hom ⁻¹ᵁ V

@[simp] theorem levelOpen_zero : levelOpen Y V 0 = V := by
  have e : SimplexCategory.const ⦋0⦌ ⦋0⦌ 0 = 𝟙 _ := Subsingleton.elim _ _
  rw [levelOpen, vertex, e, op_id, Y.map_id, SFT.id_hom]
  rfl

include hv in
theorem vertex_preimage {n : ℕ} (i : Fin (n + 1)) :
    (vertex Y i).hom ⁻¹ᵁ V = levelOpen Y V n := by
  let g := SimplexCategory.mkOfLe 0 i (Fin.zero_le _)
  have e₀ : vertex Y (1 : Fin 2) = Y.δ 0 := by
    have e : SimplexCategory.const ⦋0⦌ ⦋1⦌ 1 = SimplexCategory.δ (0 : Fin 2) := by
      ext j
      obtain rfl : j = 0 := @Subsingleton.elim (Fin 1) _ _ _
      rfl
    rw [vertex, e]; rfl
  have e₁ : vertex Y (0 : Fin 2) = Y.δ 1 := by
    have e : SimplexCategory.const ⦋0⦌ ⦋1⦌ 0 = SimplexCategory.δ (1 : Fin 2) := by
      ext j
      obtain rfl : j = 0 := @Subsingleton.elim (Fin 1) _ _ _
      rfl
    rw [vertex, e]; rfl
  have h₀ : Y.map g.op ≫ Y.δ (0 : Fin 2) = vertex Y i := by
    rw [← e₀, map_vertex]
    rfl
  have h₁ : Y.map g.op ≫ Y.δ (1 : Fin 2) = vertex Y (0 : Fin (n + 1)) := by
    rw [← e₁, map_vertex]
    rfl
  rw [levelOpen, ← h₀, ← h₁, SFT.comp_hom, SFT.comp_hom,
    Scheme.Hom.comp_preimage, Scheme.Hom.comp_preimage]
  exact congrArg ((Y.map g.op).hom ⁻¹ᵁ ·) hv

include hv in
theorem levelOpen_map {a b : SimplexCategoryᵒᵖ} (g : a ⟶ b) :
    (Y.map g).hom ⁻¹ᵁ levelOpen Y V b.unop.len = levelOpen Y V a.unop.len := by
  unfold levelOpen
  rw [← Scheme.Hom.comp_preimage, ← SFT.comp_hom]
  change (Y.map g.unop.op ≫ vertex Y (0 : Fin (b.unop.len + 1))).hom ⁻¹ᵁ V = _
  rw [map_vertex]
  exact vertex_preimage Y V hv _

/-- The full simplicial subscheme on the chosen invariant open. -/
def restrict : SimplicialObject (SchFT K) where
  obj a := (Y.obj a).openSub (levelOpen Y V a.unop.len)
  map g := (Y.map g).openSub _ _ (levelOpen_map Y V hv g).ge
  map_id a := by simp only [Y.map_id, SFT.openSub_id]
  map_comp f g := by simp only [Y.map_comp, SFT.openSub_comp]

/-- The open immersion in each degree. -/
def inclusion : restrict Y V hv ⟶ Y where
  app a := (Y.obj a).openImm (levelOpen Y V a.unop.len)
  naturality _ _ _ := SFT.Hom.openSub_imm ..

private theorem isPullback_of_openSub {A B : SchFT K} (f : A ⟶ B)
    (U : A.X.Opens) (W : B.X.Opens) (h : f.hom ⁻¹ᵁ W = U) :
    IsPullback (f.openSub U W h.ge) (A.openImm U) (B.openImm W) f := by
  subst U
  exact SFT.isPullback_of_hom (f.isPullback_openSub _)

theorem inclusion_square {a b : SimplexCategoryᵒᵖ} (g : a ⟶ b) :
    IsPullback ((restrict Y V hv).map g) ((inclusion Y V hv).app a)
      ((inclusion Y V hv).app b) (Y.map g) :=
  isPullback_of_openSub _ _ _ (levelOpen_map Y V hv g)

theorem inclusion_face {n : ℕ} (i : Fin (n + 2)) :
    IsPullback ((restrict Y V hv).δ i) ((inclusion Y V hv).app (op ⦋n + 1⦌))
      ((inclusion Y V hv).app (op ⦋n⦌)) (Y.δ i) :=
  inclusion_square Y V hv (SimplexCategory.δ i).op

theorem restrict_cartesian {n : ℕ} (i : Fin (n + 2))
    (pb : IsPullback (Y.δ i.succ) (Y.δ 0) (Y.δ 0) (Y.δ i)) :
    IsPullback ((restrict Y V hv).δ i.succ) ((restrict Y V hv).δ 0)
      ((restrict Y V hv).δ 0) ((restrict Y V hv).δ i) := by
  let R := restrict Y V hv
  refine IsPullback.of_bot ?_ (R.δ_comp_δ (Fin.zero_le i)) (inclusion_face Y V hv i)
  rw [(inclusion_face Y V hv (0 : Fin (n + 3))).w,
    (inclusion_face Y V hv (0 : Fin (n + 2))).w]
  exact (inclusion_face Y V hv i.succ).paste_vert pb

private theorem finite_of_openSub {A B : SchFT K} (f : A ⟶ B)
    (U : A.X.Opens) (W : B.X.Opens) (h : f.hom ⁻¹ᵁ W = U)
    (hf : IsFinite (f.hom ∣_ W)) : IsFinite (f.openSub U W h.ge).hom := by
  subst U
  rw [SFT.Hom.openSub_hom, Scheme.Hom.resLE_eq_morphismRestrict]
  exact hf

theorem restrict_finite (hf : IsFinite (source Y ∣_ V)) :
    IsFinite (source (restrict Y V hv)) := by
  refine finite_of_openSub (Y.δ (0 : Fin 2)) (levelOpen Y V 1) (levelOpen Y V 0)
    (levelOpen_map Y V hv (SimplexCategory.δ (0 : Fin 2)).op) ?_
  rw [levelOpen_zero]
  exact hf

include hv in
theorem levelOpen_dense (hd : Dense (V : Set (Y _⦋0⦌).X))
    (et : ∀ n : ℕ, Etale (Y.δ (0 : Fin (n + 2))).hom) (n : ℕ) :
    Dense (levelOpen Y V n : Set (Y _⦋n⦌).X) := by
  induction n with
  | zero => rwa [levelOpen_zero]
  | succ n ih =>
    have e : (Y.δ (0 : Fin (n + 2))).hom ⁻¹ᵁ levelOpen Y V n = levelOpen Y V (n + 1) :=
      levelOpen_map Y V hv (SimplexCategory.δ (0 : Fin (n + 2))).op
    rw [← e]
    have := et n
    exact ih.preimage (Y.δ (0 : Fin (n + 2))).hom.isOpenMap

end StackMHS.Betti.EtaleSimplicial
