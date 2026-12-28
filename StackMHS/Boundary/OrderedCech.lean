module

public import StackMHS.Boundary.OrderedBaseChange
public import StackMHS.Betti.Point.Limits
public import StackMHS.Descent.CechBaseChange

/-!
# The Čech nerve and positive fibre powers

For an SFT morphism into a subscheme, the underlying schemes of its Čech
nerve are the positive fibre powers over the ambient scheme. The SFT
and scheme limits use different models. Identify them by their universal
properties, then apply the Stacks comparison across a monomorphism.
Both simplex operators and Cartesian changes of chart preserve the legs
and therefore commute with these identifications.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory Limits
open StackMHS.Descent.CechBaseChange

universe u

namespace StackMHS.Boundary.Ordered

/-- In positive arity, the coordinates also determine the base. -/
theorem powerExtSucc {B T X : Scheme.{u}} (ν : B ⟶ X) {n : ℕ}
    {a b : T ⟶ fibrePower ν (n + 1)}
    (hi : ∀ i, a ≫ fibrePowerLeg ν (n + 1) i = b ≫ fibrePowerLeg ν (n + 1) i) :
    a = b := by
  apply powerExt ν _ hi
  rw [← fibrePowerLeg_comp ν (n + 1) 0, ← Category.assoc, hi, Category.assoc]

theorem sft_fibrePowerProj {B X : Scheme.{u}} (ν : B ⟶ X) [IsSFT ν] (n : ℕ) :
    IsSFT (fibrePowerProj ν n) := by
  induction n with
  | zero => exact inferInstanceAs (IsSFT (𝟙 X))
  | succ n ih =>
    rw [fibrePowerProj_succ]
    infer_instance

variable {S X X' : Scheme.{u}} {B D B' D' : SFT S} (p : B ⟶ D) (j : D.X ⟶ X) [Mono j]
    (i : SimplexCategoryᵒᵖ)

/-- Coordinate-preserving identification of the SFT and scheme limits. -/
theorem exists_cechPowerIso :
    ∃ e : ((Arrow.mk p).cechNerve.obj i).X ≅ fibrePower p.hom (i.unop.len + 1),
      ∀ k, e.hom ≫ fibrePowerLeg p.hom (i.unop.len + 1) k = (proj p i k).hom := by
  let n := i.unop.len + 1
  have := sft_fibrePowerProj p.hom n
  let T : SFT S := ⟨fibrePower p.hom n, fibrePowerProj p.hom n ≫ D.π⟩
  let t : T ⟶ D := ⟨fibrePowerProj p.hom n, rfl⟩
  let b (k : Fin n) : T ⟶ B := ⟨fibrePowerLeg p.hom n k, by
    change fibrePowerLeg p.hom n k ≫ B.π = fibrePowerProj p.hom n ≫ D.π
    rw [← p.over, ← Category.assoc, fibrePowerLeg_comp]⟩
  have hb (k) : b k ≫ p = t := SFT.Hom.ext (fibrePowerLeg_comp p.hom n k)
  let g := lift p i t b hb
  obtain ⟨w, h₀, hk⟩ := exists_tuple p.hom (base p i).hom (fun k => (proj p i k).hom)
    (fun k => congrArg SFT.Hom.hom (proj_comp p i k))
  let f : (nerve p).obj i ⟶ T := ⟨w, by
    change w ≫ fibrePowerProj p.hom (i.unop.len + 1) ≫ D.π = _
    rw [← Category.assoc, h₀, SFT.Hom.over]⟩
  have hf : f ≫ g = 𝟙 _ := by
    apply hom_ext p i
    · rw [Category.assoc, lift_base, Category.id_comp]
      exact SFT.Hom.ext h₀
    · intro k
      rw [Category.assoc, lift_proj, Category.id_comp]
      exact SFT.Hom.ext (hk k)
  have hg : g.hom ≫ w = 𝟙 _ := by
    apply powerExtSucc p.hom
    intro k
    rw [Category.assoc, hk, Category.id_comp]
    exact congrArg SFT.Hom.hom (lift_proj p i t b hb k)
  exact ⟨⟨w, g.hom, congrArg SFT.Hom.hom hf, hg⟩, hk⟩

/-- The Čech object in degree i has i+1 ordered factors over the ambient scheme. -/
def cechPowerIso :
    ((Arrow.mk p).cechNerve.obj i).X ≅ fibrePower (p.hom ≫ j) (i.unop.len + 1) :=
  (exists_cechPowerIso p i).choose ≪≫ (fibrePowerMonoIso p.hom j i.unop.len).symm

@[reassoc (attr := simp)] theorem cechPowerIso_leg (k : Fin (i.unop.len + 1)) :
    (cechPowerIso p j i).hom ≫ fibrePowerLeg (p.hom ≫ j) (i.unop.len + 1) k =
      (proj p i k).hom := by
  rw [cechPowerIso, Iso.trans_hom, Iso.symm_hom, Category.assoc,
    ← fibrePowerMonoIso_hom_leg p.hom j, Iso.inv_hom_id_assoc]
  exact (exists_cechPowerIso p i).choose_spec k

@[reassoc (attr := simp)] theorem cechPowerIso_proj :
    (cechPowerIso p j i).hom ≫ fibrePowerProj (p.hom ≫ j) (i.unop.len + 1) =
      (base p i).hom ≫ j := by
  rw [← fibrePowerLeg_comp _ _ 0, ← Category.assoc, cechPowerIso_leg,
    ← Category.assoc, ← SFT.comp_hom, proj_comp]

/-- The identification is compatible with all faces and degeneracies. -/
@[reassoc] theorem cechPowerIso_map {i i' : SimplexCategoryᵒᵖ} (f : i ⟶ i') :
    ((Arrow.mk p).cechNerve.map f).hom ≫ (cechPowerIso p j i').hom =
      (cechPowerIso p j i).hom ≫ powerMap (p.hom ≫ j) f.unop.toOrderHom := by
  apply powerExtSucc (p.hom ≫ j)
  intro k
  rw [Category.assoc, Category.assoc, cechPowerIso_leg, powerMap_leg, cechPowerIso_leg]
  have e : (nerve p).map f ≫ proj p i' k = proj p i (f.unop.toOrderHom k) :=
    WidePullback.lift_π ..
  exact congrArg SFT.Hom.hom e

variable {p j} {p' : B' ⟶ D'} {j' : D'.X ⟶ X'} [Mono j'] {a : X ⟶ X'}

/-- Cartesian transition maps on ambient fibre powers are precisely the
maps of Čech nerves. Only the action on the branch coordinates is needed. -/
@[reassoc] theorem cechPowerIso_baseChange (h : Arrow.mk p ⟶ Arrow.mk p')
    (sq : IsPullback (p.hom ≫ j) h.left.hom a (p'.hom ≫ j')) (i : SimplexCategoryᵒᵖ) :
    ((SimplicialObject.cechNerve.map h).app i).hom ≫ (cechPowerIso p' j' i).hom =
      (cechPowerIso p j i).hom ≫ fibrePowerBaseChangeMap sq (i.unop.len + 1) := by
  change ((Arrow.mapCechNerve h).app i).hom ≫ (cechPowerIso p' j' i).hom =
    (cechPowerIso p j i).hom ≫ fibrePowerBaseChangeMap sq (i.unop.len + 1)
  apply powerExtSucc (p'.hom ≫ j')
  intro k
  rw [Category.assoc, Category.assoc, cechPowerIso_leg p' j' i k,
    fibrePowerBaseChangeMap_comp_leg, cechPowerIso_leg_assoc]
  have e : (Arrow.mapCechNerve h).app i ≫ proj p' i k =
      proj p i k ≫ h.left := WidePullback.lift_π ..
  exact congrArg SFT.Hom.hom e

end StackMHS.Boundary.Ordered
