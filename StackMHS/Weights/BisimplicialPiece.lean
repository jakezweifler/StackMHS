module

public import StackMHS.Weights.SpectralObjectCellSimplicialDifferential
public import StackMHS.Descent.Bisimplicial

/-!
# Successive quotients of a tower of total cells

Totalize an outer simplicial object after evaluating its terms in formal
cells. The projection to the last column gives the kernel of restriction
on cochains. Via expansion of iterated cochains, the connecting map is
the alternating sum of the outer face pullbacks, with no extra sign.
-/

@[expose] public noncomputable section

open CategoryTheory Opposite OAI.NumberTheory.Transcendence
open OAI.NumberTheory.Transcendence.ZArrow
open FreeAddCommGroup (of)
open StackMHS.Descent StackMHS.Descent.SimplicialCell
open scoped Simplicial

namespace StackMHS.Weights.BisimplicialTower

open SimplicialTower Totalization

variable {C : Type*} [Category* C] {D : Type*} [Category* D]
  (F : D ⥤ Cell C) (P : Cᵒᵖ ⥤ Cx) (X : SimplicialObject D) {i j q : ℤ}

section Single

/-- Flattening an outer singleton in degree p gives the shifted inner cell. -/
def singleShiftIso (T : D) (p : ℤ) :
    Totalization.obj F ((Cell.single T).shift p) ≅ (F.obj T).shift p :=
  Cell.diagIso ⟨fun i => i.2, fun j => ⟨(), j⟩, by rintro ⟨⟨⟩, j⟩; rfl, fun _ => rfl⟩
    (fun _ => of (𝟙 _)) (fun _ => of (𝟙 _))
    (by rintro ⟨⟨⟩, j⟩; simp [degree, Totalization.inner, add_comm])
    (by rintro ⟨⟨⟩, j⟩ ⟨⟨⟩, k⟩; simp [block, vertical, Totalization.inner])
    (fun _ => id_comp _) (fun _ => id_comp _)

theorem singleShiftIso_inv_row (T : D) (p : ℤ) (k : (F.obj T).ι) :
    (singleShiftIso F T p).inv.Row k ⟨(), k⟩ (of (𝟙 _)) :=
  by
    unfold singleShiftIso
    exact Cell.diagIso_inv_row (A := Totalization.obj F ((Cell.single T).shift p))
      (B := (F.obj T).shift p) _ _ _ _ _ _ _ ⟨(), k⟩

/-- Reading the shifted column in either order gives the same cohomology class. -/
theorem expand_shift (T : D) {p : ℤ} (h : p + q = i)
    (x : (((Cell.single T).shift p).coh (iter F P)).H i) :
    (F.obj T).HShift P h ((Cell.pull P (singleShiftIso F T p).inv).H i
        ((expandIso F P _).hom.H i x)) =
      (Cell.cohSingleIso (iter F P) T).hom.H q ((Cell.single T).HShift (iter F P) h x) := by
  obtain ⟨x, hx, rfl⟩ := Cx.cl_surj x
  rw [Cx.Hom.H_cl _ hx, Cx.Hom.H_cl _ (hx.map _), Cell.HShift_cl P h ((hx.map _).map _),
    Cell.HShift_cl _ h hx, Cx.Hom.H_cl _ ((Cell.eShift_cycle _ h x).mpr hx)]
  congr 1
  apply Cell.coh_ext
  intro k r
  erw [Cell.eShift_val, (singleShiftIso_inv_row F T p k).val_pull, ZArrow.act_of, op_id, P.map_id]
  change (x.val () (i - (0 + p))).val k r = (x.val () q).val k r
  rw [show i - (0 + p) = q by omega]

theorem single_natural {S T : D} (f : S ⟶ℤ T) :
    Cell.pull (iter F P) (Cell.singleZ f) ≫ (Cell.cohSingleIso (iter F P) S).hom =
      (Cell.cohSingleIso (iter F P) T).hom ≫ Cell.pull P (evaluate F f) := by
  rw [← act_iter]
  apply Cx.Hom.ext
  intro i x
  simp [Cell.val_pull]; rfl

end Single

section Exact

private theorem shortExact_congr {A B E A' B' E' : Cx}
    {f : A ⟶ B} {g : B ⟶ E} {f' : A' ⟶ B'} {g' : B' ⟶ E'}
    (a : A ≅ A') (b : B ≅ B') (c : E ≅ E')
    (u : f ≫ b.hom = a.hom ≫ f') (v : g ≫ c.hom = b.hom ≫ g')
    (s : Cx.ShortExact f g) : Cx.ShortExact f' g' := by
  have h₁ (i : ℤ) (x : A.E i) : b.hom.f i (f.f i x) = f'.f i (a.hom.f i x) :=
    congrArg (fun w => w.f i x) u
  have h₂ (i : ℤ) (x : B.E i) : c.hom.f i (g.f i x) = g'.f i (b.hom.f i x) :=
    congrArg (fun w => w.f i x) v
  constructor
  · intro i x y h
    obtain ⟨x, rfl⟩ := (Cx.iso_bijective a i).2 x
    obtain ⟨y, rfl⟩ := (Cx.iso_bijective a i).2 y
    rw [← h₁, ← h₁] at h
    rw [s.inj i ((Cx.iso_bijective b i).1 h)]
  · intro i y
    obtain ⟨y, rfl⟩ := (Cx.iso_bijective b i).2 y
    rw [← h₂, (map_eq_zero_iff _ (Cx.iso_bijective c i).1), s.exact]
    constructor
    · rintro ⟨x, rfl⟩
      exact ⟨_, (h₁ i x).symm⟩
    · rintro ⟨x, hx⟩
      obtain ⟨x, rfl⟩ := (Cx.iso_bijective a i).2 x
      exact ⟨x, (Cx.iso_bijective b i).1 ((h₁ i x).trans hx)⟩
  · intro i z
    obtain ⟨z, rfl⟩ := (Cx.iso_bijective c i).2 z
    obtain ⟨y, rfl⟩ := s.surj i z
    exact ⟨_, (h₂ i y).symm⟩

/-- Inclusions of totalized skeleta. -/
abbrev inclusion {a b : ℕ} (h : a ≤ b) :=
  Totalization.map F (inc X h)

/-- Projection to one shifted column. -/
abbrev project (p : ℕ) :=
  Totalization.map F (projection X p) ≫ (singleShiftIso F (X _⦋p⦌) p).hom

theorem inclusion_project (p : ℕ) :
    inclusion F X (Nat.le_succ p) ≫ project F X p = 0 := by
  unfold inclusion project
  erw [← Category.assoc, ← Totalization.map_comp, inc_projection]
  have hz {A B : Cell D} : Totalization.map F (0 : A ⟶ B) = 0 := by
    apply Cell.Hom.ext
    intro i j
    simp [block]
  rw [hz, CategoryTheory.Limits.zero_comp]

/-- The two readings of the cochains of a single column. -/
def columnExpand (p : ℕ) :
    (layer X p).coh (iter F P) ≅ ((F.obj (X _⦋p⦌)).shift (p : ℤ)).coh P :=
  expandIso F P (layer X p) ≪≫ (Cell.pullIso P (singleShiftIso F (X _⦋p⦌) p)).symm

theorem expand_project (p : ℕ) :
    Cell.pull (iter F P) (projection X p) ≫ (expandIso F P _).hom =
      (columnExpand F P X p).hom ≫ Cell.pull P (project F X p) := by
  rw [expandIso_natural, columnExpand, Iso.trans_hom, Iso.symm_hom, Cell.pullIso_inv,
    project, Cell.pull_comp, Category.assoc, ← Category.assoc (Cell.pull _ _),
    ← Cell.pull_comp, Iso.hom_inv_id, Cell.pull_id, Category.id_comp]

/-- The column gives the kernel of restriction to the previous skeleton. -/
theorem column_exact (p : ℕ) :
    Cx.ShortExact (Cell.pull P (project F X p))
      (Cell.pull P (inclusion F X (Nat.le_succ p))) :=
  shortExact_congr (columnExpand F P X p) (expandIso F P _) (expandIso F P _)
    (expand_project F P X p) (expandIso_natural F P (inc X (Nat.le_succ p)))
    (SimplicialTower.shortExact (iter F P) X p)

theorem columnExpand_shift (p : ℕ) (h : (p : ℤ) + q = i)
    (x : ((layer X p).coh (iter F P)).H i) :
    (F.obj (X _⦋p⦌)).HShift P h ((columnExpand F P X p).hom.H i x) =
      (Cell.cohSingleIso (iter F P) (X _⦋p⦌)).hom.H q
        ((Cell.single (X _⦋p⦌)).HShift (iter F P) h x) := by
  rw [columnExpand, Iso.trans_hom, Cx.comp_H, AddMonoidHom.comp_apply]
  exact expand_shift F P _ h x

end Exact

theorem column_delta (p : ℕ) (h : (p : ℤ) + q = i) (e : i + 1 = j)
    (x : (((F.obj (X _⦋p⦌)).shift (p : ℤ)).coh P).H i) :
    (F.obj (X _⦋p + 1⦌)).HShift P (show ((p + 1 : ℕ) : ℤ) + q = j by omega)
      ((column_exact F P X (p + 1)).δ e ((Cell.pull P (project F X p)).H i x)) =
      (Cell.pull P (evaluate F (boundary X (p + 1) p))).H q
        ((F.obj (X _⦋p⦌)).HShift P h x) := by
  obtain ⟨x, rfl⟩ := (Cx.iso_qiso (columnExpand F P X p) i).2 x
  have hδ := (SimplicialTower.shortExact (iter F P) X (p + 1)).naturality
    (column_exact F P X (p + 1)) _ _ _ (expand_project F P X (p + 1)).symm
    (expandIso_natural F P (inc X (Nat.le_succ (p + 1)))).symm e
    ((Cell.pull (iter F P) (projection X p)).H i x)
  erw [Cx.square_H_apply (expand_project F P X p).symm, hδ,
    columnExpand_shift, shortExact_δ (iter F P) X p h e, columnExpand_shift,
    Cx.square_H_apply (single_natural F P (boundary X (p + 1) p))]

  rfl

/-- The geometric comparison between the cone of inclusion and the new column. -/
abbrev column (p : ℕ) := Cell.coneDesc _ _ (inclusion_project F X p)

theorem qiso_column (p : ℕ) : (Cell.pull P (column F X p)).Qiso :=
  SimplicialTower.qiso_coneDesc P _ _ (inclusion_project F X p) (column_exact F P X p)

/-- The octahedral connecting morphism agrees with pullback by the
alternating boundary of the outer simplicial object. -/
theorem connecting_column (p : ℕ) (h : (p : ℤ) + q = i) (e : i + 1 = j)
    (x : ((F.obj (X _⦋p⦌)).coh P).H q) :
    CellTower.connecting (inclusion F X (Nat.le_succ p))
      (inclusion F X (Nat.le_succ (p + 1))) P e
      ((Cell.pull P (column F X p)).H i (((F.obj (X _⦋p⦌)).HShift P h).symm x)) =
      (Cell.pull P (column F X (p + 1))).H j
        (((F.obj (X _⦋p + 1⦌)).HShift P
          (show ((p + 1 : ℕ) : ℤ) + q = j by omega)).symm
          ((Cell.pull P (evaluate F (boundary X (p + 1) p))).H q x)) := by
  have hy := column_delta F P X p h e (((F.obj (X _⦋p⦌)).HShift P h).symm x)
  rw [AddEquiv.apply_symm_apply] at hy
  rw [← (AddEquiv.eq_symm_apply _).mpr hy]
  unfold CellTower.connecting
  rw [AddMonoidHom.comp_apply]
  erw [← AddMonoidHom.comp_apply
      ((Cell.pull P (Cell.inCone (inclusion F X (Nat.le_succ p)))).H i),
    ← Cx.comp_H, ← Cell.pull_comp, Cell.inCone_desc]
  exact (SimplicialTower.coneDesc_δ P _ _ (inclusion_project F X (p + 1))
    (column_exact F P X (p + 1)) e _).symm

end StackMHS.Weights.BisimplicialTower
