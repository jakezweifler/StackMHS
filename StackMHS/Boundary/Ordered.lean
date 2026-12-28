module

public import StacksFrontier.AlgebraicGeometry.Morphisms.EtaleBasics.NormalCrossings.NormalizationCriterion
public import Mathlib.Data.Fin.Embedding

/-!
# Ordered branch schemes

Adapted from the geometric construction in Jake Zweifler's
`Moduli/Geometry/BoundaryComplex.lean` (Git blob
`a4ce62f3b10e9f525964bee9c605ed5f90a42bb7` in jakezweifler/moduli-of-curves).
Use the iterated pullbacks and the scheme-theoretic diagonal of Stacks
Tag 0CBR. In particular the zeroth fibre power is the ambient scheme.
We first allow arbitrary reindexing on the full powers. Injections then
act on the open loci of distinct branches.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

universe u

namespace StackMHS.Boundary.Ordered

variable {B X T : Scheme.{u}} (ν : B ⟶ X) {l m n : ℕ}

/-- A tuple over a test scheme is determined by the base and all its coordinates. -/
theorem powerExt {a b : T ⟶ fibrePower ν n}
    (h₀ : a ≫ fibrePowerProj ν n = b ≫ fibrePowerProj ν n)
    (hi : ∀ i, a ≫ fibrePowerLeg ν n i = b ≫ fibrePowerLeg ν n i) : a = b := by
  induction n with
  | zero =>
    change a ≫ 𝟙 _ = b ≫ 𝟙 _ at h₀
    simpa using h₀
  | succ n ih =>
    apply pullback.hom_ext
    · apply ih
      · rw [Category.assoc, Category.assoc]
        exact h₀
      · intro i
        simpa only [Category.assoc, fibrePowerLeg_castSucc] using hi i.castSucc
    · simpa only [fibrePowerLeg_last] using hi (Fin.last n)

/-- The universal property of a fibre power, including zero factors. -/
theorem exists_tuple (x : T ⟶ X) (b : Fin n → (T ⟶ B)) (hb : ∀ i, b i ≫ ν = x) :
    ∃ a : T ⟶ fibrePower ν n, a ≫ fibrePowerProj ν n = x ∧
      ∀ i, a ≫ fibrePowerLeg ν n i = b i := by
  induction n with
  | zero => exact ⟨x, Category.comp_id _, fun i => i.elim0⟩
  | succ n ih =>
    obtain ⟨a, h, ha⟩ := ih (fun i => b i.castSucc) (fun i => hb _)
    refine ⟨pullback.lift a (b (Fin.last n)) (h.trans (hb _).symm), ?_, ?_⟩
    · rw [fibrePowerProj_succ, pullback.lift_fst_assoc, h]
    · intro i
      induction i using Fin.lastCases with
      | last => rw [fibrePowerLeg_last, pullback.lift_snd]
      | cast i => rw [fibrePowerLeg_castSucc, pullback.lift_fst_assoc, ha]

/-- Select a tuple of coordinates, with repetitions allowed. -/
def powerMap (f : Fin m → Fin n) : fibrePower ν n ⟶ fibrePower ν m :=
  (exists_tuple ν (fibrePowerProj ν n) (fun i => fibrePowerLeg ν n (f i))
    (fun _ => fibrePowerLeg_comp ..)).choose

@[reassoc (attr := simp)]
theorem powerMap_proj (f : Fin m → Fin n) :
    powerMap ν f ≫ fibrePowerProj ν m = fibrePowerProj ν n :=
  (exists_tuple ν (fibrePowerProj ν n) (fun i => fibrePowerLeg ν n (f i))
    (fun _ => fibrePowerLeg_comp ..)).choose_spec.1

@[reassoc (attr := simp)]
theorem powerMap_leg (f : Fin m → Fin n) (i : Fin m) :
    powerMap ν f ≫ fibrePowerLeg ν m i = fibrePowerLeg ν n (f i) :=
  (exists_tuple ν (fibrePowerProj ν n) (fun i => fibrePowerLeg ν n (f i))
    (fun _ => fibrePowerLeg_comp ..)).choose_spec.2 i

@[simp] theorem powerMap_id (n : ℕ) : powerMap ν (id : Fin n → Fin n) = 𝟙 _ := by
  apply powerExt ν <;> simp

@[reassoc] theorem powerMap_comp (f : Fin m → Fin n) (g : Fin l → Fin m) :
    powerMap ν f ≫ powerMap ν g = powerMap ν (f ∘ g) := by
  apply powerExt ν <;> simp

theorem powerMap_pair (f : Fin m → Fin n) (i j : Fin m) :
    powerMap ν f ≫ fibrePowerPair ν m i j = fibrePowerPair ν n (f i) (f j) := by
  apply pullback.hom_ext <;> simp [fibrePowerPair]

variable [IsSeparated ν]

/-- The complement of all partial diagonals. -/
abbrev distinctOpen (n : ℕ) : (fibrePower ν n).Opens :=
  ⟨fibrePowerDistinctLocus ν n, isOpen_fibrePowerDistinctLocus ν n⟩

theorem distinct_le_preimage (ι : Fin m ↪ Fin n) :
    distinctOpen ν n ≤ powerMap ν ι ⁻¹ᵁ distinctOpen ν m := by
  intro x hx i j h
  rw [← Scheme.Hom.comp_apply, powerMap_pair]
  exact hx _ _ (ι.injective.ne h)

/-- Delete and relabel branches by a morphism of schemes. -/
def select (ι : Fin m ↪ Fin n) :
    (distinctOpen ν n).toScheme ⟶ (distinctOpen ν m).toScheme :=
  (powerMap ν ι).resLE _ _ (distinct_le_preimage ν ι)

@[reassoc (attr := simp)]
theorem select_ι (ι : Fin m ↪ Fin n) :
    select ν ι ≫ (distinctOpen ν m).ι = (distinctOpen ν n).ι ≫ powerMap ν ι :=
  Scheme.Hom.resLE_comp_ι ..

@[simp] theorem select_refl (n : ℕ) :
    select ν (Function.Embedding.refl (Fin n)) = 𝟙 _ := by
  rw [← cancel_mono (distinctOpen ν n).ι, select_ι, Category.id_comp]
  change _ ≫ powerMap ν (id : Fin n → Fin n) = _
  rw [powerMap_id, Category.comp_id]

@[reassoc] theorem select_trans (ι : Fin l ↪ Fin m) (κ : Fin m ↪ Fin n) :
    select ν κ ≫ select ν ι = select ν (ι.trans κ) := by
  rw [← cancel_mono (distinctOpen ν l).ι, Category.assoc, select_ι, select_ι_assoc,
    select_ι, powerMap_comp]
  rfl

end StackMHS.Boundary.Ordered
