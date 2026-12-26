module

public import StackMHS.Hodge.Homology

/-!
# Purity in the abelian category of mixed Hodge structures

Every subquotient of a pure object is pure of the same weight. In particular
the homology at a degree inherits purity from the term in that degree alone.
The converse criterion using the graded pieces gives stability under extensions.
No splitting or polarizability hypothesis is used.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

universe u

namespace StackMHS

namespace MHS.IsPure

variable {U V : Type*} [AddCommGroup U] [Module ℚ U] [FiniteDimensional ℚ U]
  [AddCommGroup V] [Module ℚ V] [FiniteDimensional ℚ V]
  {M : MHS U} {N : MHS V} {w : ℤ}

/-- Inverse image along an injection preserves single-weight purity by strictness. -/
theorem of_injective (h : N.IsPure w) (f : Hom M N) (hf : Function.Injective f.toLinearMap) :
    M.IsPure w where
  below i hi := by
    apply Submodule.map_injective_of_injective hf
    rw [f.strictW, h.below i hi, inf_bot_eq, Submodule.map_bot]
  above i hi := by
    apply Submodule.map_injective_of_injective hf
    rw [f.strictW, h.above i hi, inf_top_eq, Submodule.map_top]

/-- The quotient of a pure structure is pure of the same weight. -/
theorem of_surjective (h : M.IsPure w) (f : Hom M N) (hf : Function.Surjective f.toLinearMap) :
    N.IsPure w where
  below i hi := by
    have he := f.strictW i
    rw [h.below i hi, Submodule.map_bot, LinearMap.range_eq_top.mpr hf, top_inf_eq] at he
    exact he.symm
  above i hi := by
    have he := f.strictW i
    rw [h.above i hi, Submodule.map_top, LinearMap.range_eq_top.mpr hf, top_inf_eq] at he
    exact he.symm

theorem sub (h : M.IsPure w) {A : Submodule ℚ U} (hA : M.IsSub A) :
    hA.sub.IsPure w :=
  h.of_injective hA.inclusion A.subtype_injective

theorem quotient (h : M.IsPure w) {A : Submodule ℚ U} (hA : M.IsSub A) :
    hA.quotient.IsPure w :=
  h.of_surjective hA.projection A.mkQ_surjective

end MHS.IsPure

namespace MHSCat

variable {X Y : MHSCat.{u}} {w : ℤ}

theorem isPure_of_isZero (h : IsZero X) (w : ℤ) : X.str.IsPure w := by
  have : Subsingleton X := isZero_iff_subsingleton.mp h
  exact ⟨fun _ _ => Subsingleton.elim _ _, fun _ _ => Subsingleton.elim _ _⟩

theorem isPure_of_mono (f : X ⟶ Y) [Mono f] (h : Y.str.IsPure w) : X.str.IsPure w :=
  h.of_injective (hom f) ((mono_iff_injective f).mp inferInstance)

theorem isPure_of_epi (f : X ⟶ Y) [Epi f] (h : X.str.IsPure w) : Y.str.IsPure w :=
  h.of_surjective (hom f) ((epi_iff_surjective f).mp inferInstance)

theorem isPure_of_iso (e : X ≅ Y) (h : X.str.IsPure w) : Y.str.IsPure w :=
  isPure_of_epi e.hom h

/-- Every arrow between distinct pure weights vanishes, in either direction. -/
theorem hom_eq_zero_of_pure (f : X ⟶ Y) {v : ℤ}
    (hX : X.str.IsPure w) (hY : Y.str.IsPure v) (hne : w ≠ v) : f = 0 :=
  hom_ext ((hom f).eq_zero_of_pure hX hY hne)

theorem isZero_of_distinct_pure {v : ℤ} (hw : X.str.IsPure w)
    (hv : X.str.IsPure v) (hne : w ≠ v) : IsZero X :=
  (IsZero.iff_id_eq_zero _).mpr (hom_eq_zero_of_pure _ hw hv hne)

/-- Only the middle term needs to be pure. -/
theorem isPure_shortComplex_homology (S : ShortComplex MHSCat.{u}) (h : S.X₂.str.IsPure w) :
    S.homology.str.IsPure w :=
  isPure_of_epi S.homologyπ (isPure_of_mono S.iCycles h)

/-- The homology of any complex in a degree with a pure term is pure of that weight. -/
theorem isPure_homology {ι : Type*} {c : ComplexShape ι} (K : HomologicalComplex MHSCat.{u} c)
    (i : ι) (h : (K.X i).str.IsPure w) : (K.homology i).str.IsPure w :=
  isPure_shortComplex_homology (K.sc i) h

theorem isZero_weight_iff (X : MHSCat.{u}) (n : ℤ) :
    IsZero ((weight n).obj X) ↔ X.str.W n = ⊥ :=
  isZero_iff_subsingleton.trans Submodule.subsingleton_iff_eq_bot

/-- The nth graded piece vanishes precisely when there is no jump at n. -/
theorem isZero_grWeight_iff (X : MHSCat.{u}) (n : ℤ) :
    IsZero ((grWeight n).obj X) ↔ X.str.W n = X.str.W (n - 1) := by
  rw [isZero_iff_subsingleton]
  change Subsingleton (Filtered.Graded X.str.W n) ↔ _
  constructor
  · intro h
    apply le_antisymm _ (X.str.monoW (by omega))
    intro x hx
    have hz : (Filtered.previous X.str.W n).mkQ ⟨x, hx⟩ = 0 := Subsingleton.elim _ _
    rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at hz
    exact hz
  · intro h
    apply subsingleton_of_forall_eq 0
    intro x
    obtain ⟨y, rfl⟩ := (Filtered.previous X.str.W n).mkQ_surjective x
    rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    change (y : X) ∈ X.str.W (n - 1)
    rw [← h]
    exact y.property

/-- Vanishing of graded pieces over an interval forces equality of its endpoints. -/
theorem weight_eq_of_grWeight_zero (X : MHSCat.{u}) {a b : ℤ} (hab : a ≤ b)
    (h : ∀ n, a < n → n ≤ b → IsZero ((grWeight n).obj X)) : X.str.W b = X.str.W a := by
  induction b, hab using Int.leInduction with
  | base => rfl
  | succ n hn ih =>
    rw [(isZero_grWeight_iff X _).mp (h (n + 1) (by omega) le_rfl), add_sub_cancel_right]
    exact ih fun i hai hin => h i hai (by omega)

/-- Purity is equivalent to the vanishing of all other weight graded pieces. -/
theorem isPure_iff_grWeight_zero (X : MHSCat.{u}) (w : ℤ) :
    X.str.IsPure w ↔ ∀ n, n ≠ w → IsZero ((grWeight n).obj X) := by
  constructor
  · intro h n hn
    rw [isZero_grWeight_iff]
    rcases lt_or_gt_of_ne hn with hlt | hgt
    · rw [h.below n hlt, h.below (n - 1) (by omega)]
    · rw [h.above n hgt.le, h.above (n - 1) (by omega)]
  · intro h
    obtain ⟨l, hl⟩ := X.str.botW
    obtain ⟨r, hr⟩ := X.str.topW
    constructor
    · intro i hi
      rcases le_total i l with hil | hli
      · exact bot_unique ((X.str.monoW hil).trans hl.le)
      · exact (weight_eq_of_grWeight_zero X hli (fun n _ _ => h n (by omega))).trans hl
    · intro i hi
      rcases le_total r i with hri | hir
      · exact top_unique (hr.ge.trans (X.str.monoW hri))
      · exact (weight_eq_of_grWeight_zero X hir (fun n _ _ => h n (by omega))).symm.trans hr

/-- An exact sequence with pure outer terms has pure middle term of the same weight.
Neither an injection nor a surjection is needed. -/
theorem isPure_of_exact (S : ShortComplex MHSCat.{u}) (hS : S.Exact)
    (h₁ : S.X₁.str.IsPure w) (h₃ : S.X₃.str.IsPure w) : S.X₂.str.IsPure w := by
  rw [isPure_iff_grWeight_zero]
  intro n hn
  exact (hS.map (grWeight n)).isZero_of_both_isZero
    ((isPure_iff_grWeight_zero _ _).mp h₁ n hn) ((isPure_iff_grWeight_zero _ _).mp h₃ n hn)

theorem isPure_shortExact_iff (S : ShortComplex MHSCat.{u}) (hS : S.ShortExact) :
    S.X₂.str.IsPure w ↔ S.X₁.str.IsPure w ∧ S.X₃.str.IsPure w := by
  have := hS.mono_f
  have := hS.epi_g
  exact ⟨fun h => ⟨isPure_of_mono S.f h, isPure_of_epi S.g h⟩,
    fun h => isPure_of_exact S hS.exact h.1 h.2⟩

theorem isIso_weightι_of_pure (h : X.str.IsPure w) : IsIso ((weightι w).app X) := by
  have : Epi ((weightι w).app X) := (epi_iff_surjective _).mpr fun x =>
    ⟨⟨x, by rw [h.above w le_rfl]; exact Submodule.mem_top⟩, rfl⟩
  exact isIso_of_mono_of_epi _

theorem isIso_grWeightπ_of_pure (h : X.str.IsPure w) : IsIso ((grWeightπ w).app X) :=
  (weightSequence_shortExact w X).isIso_g_iff.mpr
    ((isZero_weight_iff X (w - 1)).mpr (h.below _ (by omega)))

/-- The unique possibly nonzero weight graded piece of a pure structure is the object itself. -/
def pureGrWeightIso (h : X.str.IsPure w) : X ≅ (grWeight w).obj X :=
  have := isIso_weightι_of_pure h
  have := isIso_grWeightπ_of_pure h
  (asIso ((weightι w).app X)).symm ≪≫ asIso ((grWeightπ w).app X)

end MHSCat

end StackMHS
