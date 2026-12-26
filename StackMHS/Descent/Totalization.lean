module

public import StackMHS.Betti.Cell.CohOps

/-!
# Totalizing a finite formal complex of finite formal complexes

For an outer cell A and a functor F valued in cells, replace each vertex i
of A by the complex F(Aᵢ). Degrees add. The differential consists of the
outer differential evaluated on F together with the internal differential
multiplied by (−1) to the outer degree. This is the homological sign
convention of the cochain totalization in `Betti/Cell/Basic.lean`.

The result is again an actual finite cell. In particular, pullbacks can be
interpreted in the geometric coefficient and Hodge theory of finite cells.
-/

@[expose] public noncomputable section

open CategoryTheory Opposite
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.ZArrow

universe u v u' v' w

namespace StackMHS.Descent.Totalization

variable {C : Type u} [Category.{v} C] {D : Type u'} [Category.{v'} D]
variable (F : D ⥤ Cell C)

section Evaluation

variable {X Y Z : D}

/-- Evaluate a formal integral combination of arrows using the additive
structure on the target category of cells. -/
def evaluate : (X ⟶ℤ Y) →+ (F.obj X ⟶ F.obj Y) :=
  FreeAddCommGroup.lift F.map

@[simp] theorem evaluate_of (f : X ⟶ Y) :
    evaluate F (FreeAddCommGroup.of f) = F.map f :=
  FreeAddCommGroup.lift_apply_of _ _

theorem evaluate_comp (f : X ⟶ℤ Y) (g : Y ⟶ℤ Z) :
    evaluate F (comp f g) = evaluate F f ≫ evaluate F g := by
  induction f using FreeAddCommGroup.induction_on <;> try solve
    | simp [*, Preadditive.add_comp]
  induction g using FreeAddCommGroup.induction_on <;> simp_all [Preadditive.comp_add]

theorem evaluate_natural {F G : D ⥤ Cell C} (t : F ⟶ G) (f : X ⟶ℤ Y) :
    evaluate F f ≫ t.app Y = t.app X ≫ evaluate G f := by
  induction f using FreeAddCommGroup.induction_on <;>
    simp [*, Preadditive.comp_add, Preadditive.add_comp]

end Evaluation

variable (A : Cell D)

/-- The inner complex at vertex i. -/
abbrev inner (i : A.ι) := F.obj (A.X i)

/-- A pair of cell indices, where the second depends on the first. -/
abbrev Index := Σ i : A.ι, (inner F A i).ι

/-- The underlying object of a doubly indexed cell. -/
abbrev term (i : Index F A) := (inner F A i.1).X i.2

/-- Total homological degree. -/
abbrev degree (i : Index F A) : ℤ := A.deg i.1 + (inner F A i.1).deg i.2

variable {A B E : Cell D}

/-- The matrix of blocks induced by an outer matrix. -/
def block (f : ∀ i j, A.X i ⟶ℤ B.X j) (i : Index F A) (j : Index F B) :
    term F A i ⟶ℤ term F B j :=
  (evaluate F (f i.1 j.1)).f i.2 j.2

theorem block_mul (f : ∀ i j, A.X i ⟶ℤ B.X j) (g : ∀ i j, B.X i ⟶ℤ E.X j)
    (i : Index F A) (k : Index F E) :
    (∑ j : Index F B, comp (block F f i j) (block F g j k)) =
      (evaluate F (∑ j, comp (f i.1 j) (g j k.1))).f i.2 k.2 := by
  rw [Fintype.sum_sigma, map_sum, Cell.sum_f]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [evaluate_comp, Cell.comp_f]
  rfl

open scoped Classical in
/-- The internal differential repeated on the diagonal of outer indices. -/
def vertical (i j : Index F A) : term F A i ⟶ℤ term F A j :=
  match i, j with
  | ⟨a, b⟩, ⟨c, d⟩ =>
    if e : a = c then (by subst c; exact Cx.sign (A.deg a) • (inner F A a).d b d) else 0

@[simp] theorem vertical_self (a : A.ι) (b d : (inner F A a).ι) :
    vertical F (A := A) ⟨a, b⟩ ⟨a, d⟩ =
      Cx.sign (A.deg a) • (inner F A a).d b d := by
  simp [vertical]

theorem vertical_off {a c : A.ι} (h : a ≠ c) (b : (inner F A a).ι) (d : (inner F A c).ι) :
    vertical F (A := A) ⟨a, b⟩ ⟨c, d⟩ = 0 := by
  simp [vertical, h]

theorem mul_vertical {Y : C} (f : ∀ i : Index F A, Y ⟶ℤ term F A i) (k : Index F A) :
    (∑ j, comp (f j) (vertical F j k)) =
      Cx.sign (A.deg k.1) • ∑ j, comp (f ⟨k.1, j⟩) ((inner F A k.1).d j k.2) := by
  obtain ⟨a, b⟩ := k
  rw [Fintype.sum_sigma, Fintype.sum_eq_single a (fun i hi =>
    Finset.sum_eq_zero fun j _ => by rw [vertical_off F hi, comp_zero])]
  simp only [vertical_self, comp_zsmul, Finset.smul_sum]

theorem vertical_mul {Y : C} (i : Index F A) (f : ∀ j : Index F A, term F A j ⟶ℤ Y) :
    (∑ j, comp (vertical F i j) (f j)) =
      Cx.sign (A.deg i.1) • ∑ j, comp ((inner F A i.1).d i.2 j) (f ⟨i.1, j⟩) := by
  obtain ⟨a, b⟩ := i
  rw [Fintype.sum_sigma, Fintype.sum_eq_single a (fun j hj =>
    Finset.sum_eq_zero fun l _ => by rw [vertical_off F hj.symm, zero_comp])]
  simp only [vertical_self, zsmul_comp, Finset.smul_sum]

theorem vertical_vertical (i k : Index F A) :
    (∑ j, comp (vertical F i j) (vertical F j k)) = 0 := by
  obtain ⟨a,b⟩ := i
  obtain ⟨c,d⟩ := k
  rw [mul_vertical]
  by_cases e : a = c
  · subst c
    simp only [vertical_self, zsmul_comp, ← Finset.smul_sum, Cell.dd, smul_zero]
  · simp only [vertical_off F e, zero_comp, Finset.sum_const_zero, smul_zero]

theorem block_vertical (f : ∀ i j, A.X i ⟶ℤ B.X j) (i : Index F A) (k : Index F B) :
    (∑ j, comp (block F f i j) (vertical F j k)) =
      Cx.sign (B.deg k.1) •
        ∑ j, comp ((inner F A i.1).d i.2 j) (block F f ⟨i.1,j⟩ k) := by
  rw [mul_vertical]
  exact congrArg _ ((evaluate F (f i.1 k.1)).comm i.2 k.2)

theorem cross_zero (i k : Index F A) :
    (∑ j, comp (block F A.d i j) (vertical F j k)) +
      (∑ j, comp (vertical F i j) (block F A.d j k)) = 0 := by
  rw [block_vertical, vertical_mul]
  by_cases he : A.deg i.1 = A.deg k.1 + 1
  · rw [he, Cx.sign_add, Cx.sign_one, mul_neg_one, neg_smul, add_neg_cancel]
  · simp [block, A.d_deg i.1 k.1 he]

theorem block_d_deg (i j : Index F A) (h : degree F A i ≠ degree F A j + 1) :
    block F A.d i j = 0 := by
  by_cases he : A.deg i.1 = A.deg j.1 + 1
  · apply (evaluate F (A.d i.1 j.1)).f_deg
    change (inner F A i.1).deg i.2 ≠ (inner F A j.1).deg j.2
    unfold degree at h
    omega
  · simp [block, A.d_deg i.1 j.1 he]

theorem vertical_d_deg (i j : Index F A) (h : degree F A i ≠ degree F A j + 1) :
    vertical F i j = 0 := by
  obtain ⟨a,b⟩ := i
  obtain ⟨c,d⟩ := j
  by_cases e : a = c
  · subst c
    change A.deg a + (inner F A a).deg b ≠ A.deg a + (inner F A a).deg d + 1 at h
    rw [vertical_self, (inner F A a).d_deg b d (by omega), smul_zero]
  · exact vertical_off F e b d

/-- Flatten the iterated finite formal complex to a single formal cell
in the original category C. -/
@[implicit_reducible] def obj (A : Cell D) : Cell C where
  ι := Index F A
  deg := degree F A
  X := term F A
  d i j := block F A.d i j + vertical F i j
  d_deg i j h := by rw [block_d_deg F i j h, vertical_d_deg F i j h, add_zero]
  dd i k := by
    simp only [add_comp, comp_add, Finset.sum_add_distrib, block_mul, Cell.dd, map_zero,
      Cell.zero_f, vertical_vertical, add_zero, zero_add]
    rw [add_comm]
    exact cross_zero F i k

@[simp] theorem obj_deg (i : Index F A) : (obj F A).deg i = degree F A i := rfl
@[simp] theorem obj_X (i : Index F A) : (obj F A).X i = term F A i := rfl
@[simp] theorem obj_d (i j : Index F A) :
    (obj F A).d i j = block F A.d i j + vertical F i j := rfl

/-- A map of the outer complexes gives the block matrix of the maps
between the inner complexes. -/
def map (f : A ⟶ B) : obj F A ⟶ obj F B where
  f := block F f.f
  f_deg i j h := by
    by_cases he : A.deg i.1 = B.deg j.1
    · apply (evaluate F (f.f i.1 j.1)).f_deg
      change (inner F A i.1).deg i.2 ≠ (inner F B j.1).deg j.2
      simp only [obj_deg, degree] at h
      omega
    · simp [block, f.f_deg _ _ he]
  comm i k := by
    simp only [obj_d, comp_add, add_comp, Finset.sum_add_distrib]
    erw [block_mul, block_mul, f.comm, block_vertical, vertical_mul]
    by_cases he : A.deg i.1 = B.deg k.1
    · rw [he]
    · simp [block, f.f_deg _ _ he]

@[simp] theorem map_f (f : A ⟶ B) (i : Index F A) (j : Index F B) :
    (map F f).f i j = block F f.f i j := rfl

theorem block_id (i j : Index F A) :
    block F (𝟙 A : A ⟶ A).f i j = delta (term F A) i j := by
  obtain ⟨a,b⟩ := i
  obtain ⟨c,d⟩ := j
  by_cases e : a = c
  · subst c
    by_cases h : b = d
    · subst d
      simp [block]
    · have h' : (⟨a,b⟩ : Index F A) ≠ ⟨a,d⟩ := by simpa
      simp [block, h, h']
  · have h' : (⟨a,b⟩ : Index F A) ≠ ⟨c,d⟩ := fun h => e (congrArg Sigma.fst h)
    simp [block, e, h']

@[simp] theorem map_id (A : Cell D) : map F (𝟙 A) = 𝟙 (obj F A) :=
  Cell.Hom.ext (block_id F)

@[simp] theorem map_comp (f : A ⟶ B) (g : B ⟶ E) :
    map F (f ≫ g) = map F f ≫ map F g :=
  Cell.Hom.ext fun i k => (block_mul F f.f g.f i k).symm

/-- Totalization as a functor in the outer cell. -/
def functor : Cell D ⥤ Cell C where
  obj := obj F
  map := map F
  map_id := map_id F
  map_comp := map_comp F

section Natural

variable {F G H : D ⥤ Cell C}

open scoped Classical in
/-- Diagonal block action of a transformation of the inner diagrams. -/
def diag (t : F ⟶ G) (i : Index F A) (j : Index G A) :
    term F A i ⟶ℤ term G A j :=
  match i, j with
  | ⟨a,b⟩, ⟨c,d⟩ =>
    if e : a = c then (by subst c; exact (t.app (A.X a)).f b d) else 0

@[simp] theorem diag_self (t : F ⟶ G) (a : A.ι)
    (b : (inner F A a).ι) (d : (inner G A a).ι) :
    diag (A := A) t ⟨a,b⟩ ⟨a,d⟩ = (t.app (A.X a)).f b d := by
  simp [diag]

theorem diag_off (t : F ⟶ G) {a c : A.ι} (h : a ≠ c)
    (b : (inner F A a).ι) (d : (inner G A c).ι) :
    diag (A := A) t ⟨a,b⟩ ⟨c,d⟩ = 0 := by
  simp [diag, h]

theorem diag_mul (t : F ⟶ G) {Y : C} (i : Index F A)
    (f : ∀ j : Index G A, term G A j ⟶ℤ Y) :
    (∑ j, comp (diag t i j) (f j)) =
      ∑ j, comp ((t.app (A.X i.1)).f i.2 j) (f ⟨i.1,j⟩) := by
  obtain ⟨a,b⟩ := i
  rw [Fintype.sum_sigma, Fintype.sum_eq_single a (fun j hj =>
    Finset.sum_eq_zero fun l _ => by rw [diag_off t hj.symm, zero_comp])]
  simp only [diag_self]

theorem mul_diag (t : F ⟶ G) {Y : C}
    (f : ∀ i : Index F A, Y ⟶ℤ term F A i) (k : Index G A) :
    (∑ j, comp (f j) (diag t j k)) =
      ∑ j, comp (f ⟨k.1,j⟩) ((t.app (A.X k.1)).f j k.2) := by
  obtain ⟨a,b⟩ := k
  rw [Fintype.sum_sigma, Fintype.sum_eq_single a (fun i hi =>
    Finset.sum_eq_zero fun j _ => by rw [diag_off t hi, comp_zero])]
  simp only [diag_self]

theorem diag_block (t : F ⟶ G) (f : ∀ i j, A.X i ⟶ℤ B.X j)
    (i : Index F A) (k : Index G B) :
    (∑ j, comp (diag t i j) (block G f j k)) =
      ∑ j, comp (block F f i j) (diag t j k) := by
  rw [diag_mul, mul_diag]
  exact congrArg (fun u => u.f i.2 k.2) (evaluate_natural t (f i.1 k.1)).symm

theorem diag_vertical (t : F ⟶ G) (i : Index F A) (k : Index G A) :
    (∑ j, comp (diag t i j) (vertical G j k)) =
      ∑ j, comp (vertical F i j) (diag t j k) := by
  rw [mul_vertical, vertical_mul]
  obtain ⟨a,b⟩ := i
  obtain ⟨c,d⟩ := k
  by_cases e : a = c
  · subst c
    simp only [diag_self]
    exact congrArg _ ((t.app (A.X a)).comm b d)
  · simp only [diag_off t e, comp_zero, zero_comp, Finset.sum_const_zero, smul_zero]

/-- Totalization of an inner natural transformation. -/
def mapTrans (A : Cell D) (t : F ⟶ G) : obj F A ⟶ obj G A where
  f := diag t
  f_deg i j h := by
    obtain ⟨a,b⟩ := i
    obtain ⟨c,d⟩ := j
    by_cases e : a = c
    · subst c
      rw [diag_self]
      apply (t.app (A.X a)).f_deg
      exact fun e => h (congrArg (A.deg a + ·) e)
    · exact diag_off t e b d
  comm i k := by
    simp only [obj_d, comp_add, add_comp, Finset.sum_add_distrib]
    exact congrArg₂ (· + ·) (diag_block t A.d i k) (diag_vertical t i k)

@[simp] theorem mapTrans_f (t : F ⟶ G) (i : Index F A) (j : Index G A) :
    (mapTrans A t).f i j = diag t i j := rfl

theorem mapTrans_natural (f : A ⟶ B) (t : F ⟶ G) :
    mapTrans A t ≫ map G f = map F f ≫ mapTrans B t :=
  Cell.Hom.ext (diag_block t f.f)

@[simp] theorem mapTrans_comp (A : Cell D) (t : F ⟶ G) (u : G ⟶ H) :
    mapTrans A (t ≫ u) = mapTrans A t ≫ mapTrans A u := by
  apply Cell.Hom.ext
  rintro ⟨a,b⟩ ⟨c,d⟩
  change diag (t ≫ u) (A := A) ⟨a,b⟩ ⟨c,d⟩ =
    ∑ j, comp (diag t ⟨a,b⟩ j) (diag u j ⟨c,d⟩)
  rw [diag_mul]
  by_cases e : a = c
  · subst c
    simp only [diag_self]
    rfl
  · simp only [diag_off _ e, comp_zero, Finset.sum_const_zero]

@[simp] theorem mapTrans_id (A : Cell D) (F : D ⥤ Cell C) :
    mapTrans A (𝟙 F) = 𝟙 (obj F A) := by
  apply Cell.Hom.ext
  rintro ⟨a,b⟩ ⟨c,d⟩
  by_cases e : a = c
  · subst c
    by_cases h : b = d
    · subst d
      simp
    · have h' : (⟨a,b⟩ : Index F A) ≠ ⟨a,d⟩ := by simpa
      simp [h, h']
  · have h' : (⟨a,b⟩ : Index F A) ≠ ⟨c,d⟩ := fun h => e (congrArg Sigma.fst h)
    simp [diag_off _ e, h']

/-- Totalization as a functor in the inner diagram. -/
def innerFunctor (A : Cell D) : (D ⥤ Cell C) ⥤ Cell C where
  obj F := obj F A
  map := mapTrans A
  map_id := mapTrans_id A
  map_comp := mapTrans_comp A

end Natural

end StackMHS.Descent.Totalization
