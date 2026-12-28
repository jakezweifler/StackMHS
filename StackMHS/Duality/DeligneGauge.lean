/-
Adapted in part from OpenAI, openai/math, Apache License 2.0.
Revision 25d68c071b4859f800ddbe07a3d51f37830104d2.
Source lean/OAI/NumberTheory/Transcendence/Groups/Hodge/Action.lean, lines 45–50.
Source lean/OAI/NumberTheory/Transcendence/Deep/Leading/Strengthening.lean, lines 139–163.
Use a single integral character on the Deligne splitting and transport the
resulting endomorphisms to complexified rational cohomology.
-/
module

public import StackMHS.Hodge.Scheme
public import StackMHS.Geometry.Gauge.Complex
public import StackMHS.Hodge.Deligne.MixedCross

/-!
# Deligne splitting and gauges

Each additive function on the bidegrees gives an action on the corresponding
Deligne summands by integral powers of 2. Additivity is exactly what is needed
for the cross-product law. Taking the first coordinate or the sum of the two
coordinates detects the Hodge or weight filtration respectively.
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry MonoidalCategory OAI.NumberTheory.Transcendence
open OAI.NumberTheory.Transcendence.Groups OAI.NumberTheory.Transcendence.Cell

namespace StackMHS.Betti

variable {K : Type} [Field K] (s : K →+* ℂ) (a : (ℤ × ℤ) →+ ℤ)
variable {X Y Z : Cell (SchFT K)} {i j k : ℤ}

/-- Scale each Deligne piece of Betti cohomology with complex coefficients. -/
def deligneAction (X : Cell (SchFT K)) (i : ℤ) :
    Module.End ℂ (X.HB (Sp.pt s) ℂ i) :=
  (X.isOpposed s i).internal.lift fun u =>
    (2 : ℂ) ^ a u • (delignePiece (X.W s ℂ i) (X.F s i) (X.barF s i) u).subtype

private theorem deligneAction_apply {u : ℤ × ℤ} {x : X.HB (Sp.pt s) ℂ i}
    (hx : x ∈ delignePiece (X.W s ℂ i) (X.F s i) (X.barF s i) u) :
    deligneAction s a X i x = (2 : ℂ) ^ a u • x :=
  (X.isOpposed s i).internal.lift_apply _ hx

private theorem deligneAction_natural {f : X.HB (Sp.pt s) ℂ i →ₗ[ℂ] Y.HB (Sp.pt s) ℂ j}
    (hf : MapsHodge s s f) (x) :
    deligneAction s a Y j (f x) = f (deligneAction s a X i x) := by
  refine (X.isOpposed s i).internal.induction x ?_ (by simp)
    (fun _ _ hx hy => by simp only [map_add, hx, hy])
  intro u x hx
  rw [deligneAction_apply s a (hf.map_piece u (Submodule.mem_map_of_mem hx)),
    deligneAction_apply s a hx, map_smul]

private theorem deligneAction_cross
    {f : X.HB (Sp.pt s) ℂ i →ₗ[ℂ] Y.HB (Sp.pt s) ℂ j →ₗ[ℂ] Z.HB (Sp.pt s) ℂ k}
    (hf : TripleBilinear (X.W s ℂ i) (X.F s i) (X.barF s i)
      (Y.W s ℂ j) (Y.F s j) (Y.barF s j) (Z.W s ℂ k) (Z.F s k) (Z.barF s k) f)
    (x y) :
    deligneAction s a Z k (f x y) = f (deligneAction s a X i x) (deligneAction s a Y j y) := by
  refine (X.isOpposed s i).internal.induction x ?_ (by simp)
    (fun _ _ hx hy => by simp only [map_add, LinearMap.add_apply, hx, hy])
  intro u x hx
  refine (Y.isOpposed s j).internal.induction y ?_ (by simp)
    (fun _ _ hx hy => by simp only [map_add, hx, hy])
  intro v y hy
  have hxy := hf.map_piece (Z.isOpposed s k).antiG u v (Submodule.apply_mem_map₂ f hx hy)
  rw [deligneAction_apply s a hxy, deligneAction_apply s a hx, deligneAction_apply s a hy,
    map_add, zpow_add₀ (by norm_num : (2 : ℂ) ≠ 0), map_smul f, LinearMap.smul_apply, map_smul,
    mul_smul]

private theorem deligneAction_unit : deligneAction s a (𝟙_ _) 0 (unitB (Sp.pt s) ℂ 1) =
    unitB (Sp.pt s) ℂ 1 := by
  let T := 𝟙_ (Cell (SchFT K))
  have hW := T.W_top_of_amp s ℂ 0 0 0 (fun _ => sub_le_self _ le_rfl) (by decide)
  have hF := T.F_eq_top s 0 le_rfl
  have h : unitB (Sp.pt s) ℂ 1 ∈ delignePiece (T.W s ℂ 0) (T.F s 0) (T.barF s 0) 0 := by
    apply inf_le_delignePiece
    change _ ∈ T.W s ℂ 0 (0 + 0) ⊓ T.F s 0 0 ⊓ T.barF s 0 0
    rw [zero_add, hW, barF, hF, Submodule.comap_top, inf_top_eq, inf_top_eq]
    exact Submodule.mem_top
  rw [deligneAction_apply s a h, map_zero, zpow_zero, one_smul]

/-- The same action in the complexification of rational Betti cohomology. -/
def deligneComplexAction (X : Cell (SchFT K)) (i : ℤ) : Module.End ℂ (X.HC s i) :=
  (X.toBC s i).symm.conj (deligneAction s a X i)

private theorem toBC_scale (x : X.HC s i) :
    X.toBC s i (deligneComplexAction s a X i x) = deligneAction s a X i (X.toBC s i x) :=
  (X.toBC s i).apply_symm_apply _

/-- The endomorphisms on complexified Betti cohomology associated with an
integral character of the Deligne bigrading. -/
def deligneGauge : BaseGauge s where
  act := deligneComplexAction s a
  pull := by
    intro X Y f i x
    apply (X.toBC s i).injective
    rw [toBC_scale, toBC_pullC, toBC_pullC, toBC_scale]
    exact deligneAction_natural s a (mapsHodge_pullB s i f) _
  shift := by
    intro X t j i h x
    apply (X.toBC s j).injective
    rw [toBC_scale, toBC_shiftC, toBC_shiftC, toBC_scale]
    exact deligneAction_natural s a (X.mapsHodge_shiftB s h) _
  cross := by
    intro X Y i j k h x y
    apply ((X ⊗ Y).toBC s k).injective
    rw [toBC_scale, toBC_crossC, toBC_crossC, toBC_scale, toBC_scale]
    exact deligneAction_cross s a (tripleBilinear_crossB s h) _ _
  unit := by
    apply (toBC _ s 0).injective
    rw [toBC_scale, toBC_oneC]
    exact deligneAction_unit s a

/-- The gauge acts by the prescribed scalar on every Deligne summand. -/
theorem deligneGauge_actB (X : Cell (SchFT K)) (i : ℤ) (u : ℤ × ℤ)
    (x : X.HB (Sp.pt s) ℂ i)
    (hx : x ∈ delignePiece (X.W s ℂ i) (X.F s i) (X.barF s i) u) :
    (deligneGauge s a).actB X i x = (2 : ℂ) ^ a u • x := by
  obtain ⟨x, rfl⟩ := (X.toBC s i).surjective x
  rw [BaseGauge.actB_toBC]
  exact (toBC_scale s a x).trans (deligneAction_apply s a hx)

end StackMHS.Betti
