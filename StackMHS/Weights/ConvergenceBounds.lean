module

public import StackMHS.Weights.ConvergenceRows

/-!
# Spectral sequences with mixed rows

Suppose row q on E₁ has weights between q and 2q. The same holds on every
page. After taking grᵂₖ only rows ⌈k/2⌉ through k can remain, hence the
mapped sequence degenerates by page ⌊k/2⌋+2 for k ≥ 0. The bound also
holds for the whole filtration step Wₖ by strictness. These conclusions
do not require purity of the rows.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

universe u

namespace StackMHS.Weights

open MHSCat

/-- The only possible nonzero weight graded pieces lie in the interval [a,b]. -/
def WeightsBetween (X : MHSCat.{u}) (a b : ℤ) : Prop :=
  ∀ i : ℤ, i < a ∨ b < i → IsZero ((grWeight i).obj X)

namespace WeightsBetween

variable {X Y : MHSCat.{u}} {a b : ℤ} (h : WeightsBetween X a b)

theorem of_bounds (hl : X.str.W (a - 1) = ⊥) (hu : X.str.W b = ⊤) : WeightsBetween X a b := by
  intro i hi
  rw [isZero_grWeight_iff]
  rcases hi with hi | hi
  · have hz (j : ℤ) (hj : j < a) : X.str.W j = ⊥ :=
      bot_unique ((X.str.monoW (show j ≤ a - 1 by omega)).trans hl.le)
    rw [hz _ hi, hz _ (by omega)]
  · have ht (j : ℤ) (hj : b ≤ j) : X.str.W j = ⊤ :=
      top_unique (hu.ge.trans (X.str.monoW hj))
    rw [ht _ hi.le, ht _ (by omega)]

include h in
theorem lower (i : ℤ) (hi : i < a) : X.str.W i = ⊥ := by
  obtain ⟨j, hj⟩ := X.str.botW
  rcases le_total i j with hij | hji
  · exact bot_unique ((X.str.monoW hij).trans hj.le)
  exact (weight_eq_of_grWeight_zero X hji (fun k _ hk => h k (.inl (by omega)))).trans hj

include h in
theorem upper (i : ℤ) (hi : b ≤ i) : X.str.W i = ⊤ := by
  obtain ⟨j, hj⟩ := X.str.topW
  rcases le_total j i with hji | hij
  · exact top_unique (hj.ge.trans (X.str.monoW hji))
  exact (weight_eq_of_grWeight_zero X hij (fun k hk _ => h k (.inr (by omega)))).symm.trans hj

include h in
theorem of_iso (e : Y ≅ X) : WeightsBetween Y a b :=
  fun i hi => (h i hi).of_iso ((grWeight i).mapIso e)

theorem of_isZero (h : IsZero X) : WeightsBetween X a b :=
  fun _ _ => Functor.map_isZero _ h

include h in
theorem hom_eq_zero {c d : ℤ} (h' : WeightsBetween Y c d) (hd : d < a) (f : X ⟶ Y) :
    f = 0 := by
  apply eq_zero_of_grWeight_map_eq_zero
  intro i
  by_cases hi : i < a
  · exact (h i (.inl hi)).eq_of_src _ _
  · exact (h' i (.inr (by omega))).eq_of_tgt _ _

end WeightsBetween

/-- A differential vanishes on Wₖ once it vanishes on all grades ≤ k. -/
theorem weight_map_eq_zero_of_grWeight {X Y : MHSCat.{u}} (f : X ⟶ Y) (k : ℤ)
    (hf : ∀ i : ℤ, i ≤ k → (grWeight i).map f = 0) :
    (weight k).map f = 0 := by
  rw [← cancel_mono ((weightι k).app Y), (weightι k).naturality f, Functor.id_map, zero_comp]
  apply eq_zero_of_grWeight_map_eq_zero
  intro i
  by_cases hi : i ≤ k
  · rw [Functor.map_comp, hf i hi, comp_zero]
  · have hu (j : ℤ) (hj : k ≤ j) : ((weight k).obj X).str.W j = ⊤ := by
      change (X.str.W j).comap (X.str.W k).subtype = ⊤
      exact top_unique fun x _ => X.str.monoW hj x.property
    have hz : IsZero ((grWeight i).obj ((weight k).obj X)) := by
      rw [isZero_grWeight_iff, hu _ (by omega), hu _ (by omega)]
    exact hz.eq_of_src _ _

variable {E : CohomologicalSpectralSequenceNat MHSCat.{u} 1}

/-- The mixed weight bounds on the first page for smooth quasi-projective levels. -/
def RowBounds (E : CohomologicalSpectralSequenceNat MHSCat.{u} 1) : Prop :=
  ∀ p q : ℕ, WeightsBetween ((E.page 1).X (p, q)) q (2 * (q : ℤ))

namespace RowBounds

variable (h : RowBounds E)

include h in
theorem page (r : ℤ) (hr : 1 ≤ r) (i : ℕ × ℕ) :
    WeightsBetween ((E.page r hr).X i) i.2 (2 * (i.2 : ℤ)) :=
  fun m hm => isZero_page (mapPages (grWeight m) E) i (h i.1 i.2 m hm) r hr

include h in
/-- A differential between disjoint weight intervals is zero before
applying any weight functor. -/
theorem d_eq_zero (r : ℤ) (hr : 1 ≤ r) (i j : ℕ × ℕ) (hij : 2 * j.2 < i.2) :
    (E.page r hr).d i j = 0 :=
  (h.page r hr i).hom_eq_zero (h.page r hr j) (by omega) _

include h in
theorem grWeight_rows (k : ℤ) : RowsBetween (mapPages (grWeight k) E) ((k + 1) / 2) k := by
  intro p q hq
  exact h p q k (by omega)

include h in
theorem grWeight_degenerates (k : ℕ) :
    DegeneratesAt (mapPages (grWeight k) E) (k / 2 + 2) :=
  (h.grWeight_rows k).degenerates _ (by omega) (by omega)

include h in
/-- The same bound holds simultaneously on all weights up to k. -/
theorem weight_degenerates (k : ℕ) :
    DegeneratesAt (mapPages (weight k) E) (k / 2 + 2) := by
  intro r hr i j
  refine weight_map_eq_zero_of_grWeight ((E.page r).d i j) k fun m hm => ?_
  exact (h.grWeight_rows m).degenerates r (by omega) (by omega) r le_rfl i j

include h in
theorem grWeight_singleRow {k : ℕ} (hk : k ≤ 1) : SingleRow (grWeight k) E k := by
  have e : ((k : ℤ) + 1) / 2 = k := by omega
  simpa only [e] using h.grWeight_rows k

include h in
theorem pureBottom : PureBottom E :=
  fun p => (isPure_iff_grWeight_zero _ _).mpr fun i hi => h p 0 i (by omega)

include h in
theorem positiveHigherRows : PositiveHigherRows E :=
  fun p q hq => (h p q).lower 0 (by omega)

end RowBounds

end StackMHS.Weights
