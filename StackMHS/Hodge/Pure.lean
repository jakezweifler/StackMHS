module

public import StackMHS.Hodge.Factor

/-!
# Pure structures and the weight graded functor

The rational space of the nth graded structure is the same quotient used in
`Hom.grWeight_shortExact`. Its Hodge filtration is obtained by restriction to
the nth weight subspace and passage to the quotient. See Deligne, *Théorie
de Hodge II*, §2.3.
-/

@[expose] public noncomputable section

namespace StackMHS.MHS

variable {U V Z : Type*} [AddCommGroup U] [Module ℚ U] [FiniteDimensional ℚ U]
  [AddCommGroup V] [Module ℚ V] [FiniteDimensional ℚ V]
  [AddCommGroup Z] [Module ℚ Z] [FiniteDimensional ℚ Z]
  {M : MHS U} {N : MHS V} {P : MHS Z}

/-- A pure structure of weight `w` is an MHS with weights concentrated at `w`.
The zero structure is pure of every weight. -/
structure IsPure (M : MHS U) (w : ℤ) : Prop where
  below : ∀ i, i < w → M.W i = ⊥
  above : ∀ i, w ≤ i → M.W i = ⊤

theorem isPure_tateSpace (U : Type*) [AddCommGroup U] [Module ℚ U] [FiniteDimensional ℚ U]
    (m : ℤ) : (tateSpace U m).IsPure (-2 * m) :=
  ⟨fun _ hi => ite_eq_right (not_le.mpr hi), fun _ hi => ite_eq_left hi⟩

theorem isPure_tate (m : ℤ) : (tate m).IsPure (-2 * m) := isPure_tateSpace ℚ m

/-- Strictness rules out a nonzero morphism in either direction. -/
theorem Hom.eq_zero_of_pure (f : Hom M N) {m n : ℤ} (hM : M.IsPure m) (hN : N.IsPure n)
    (h : m ≠ n) : f.toLinearMap = 0 := by
  apply LinearMap.range_eq_bot.mp
  rcases lt_or_gt_of_ne h with hmn | hnm
  · simpa only [hM.above m le_rfl, hN.below m hmn, Submodule.map_top, inf_bot_eq]
      using f.strictW m
  · simpa only [hM.below n hnm, hN.above n le_rfl, Submodule.map_bot, inf_top_eq]
      using (f.strictW n).symm

/-- Inside Wₙ, the preceding weight is the kernel of Wₙ → M → M / Wₙ₋₁. -/
theorem isSub_previous (M : MHS U) (n : ℤ) :
    (M.isSub_W n).sub.IsSub (Filtered.previous M.W n) := by
  have h := ((M.isSub_W (n - 1)).projection.comp (M.isSub_W n).inclusion).isSub_ker
  change (M.isSub_W n).sub.IsSub
    (LinearMap.ker (((M.W (n - 1)).mkQ).comp (M.W n).subtype)) at h
  rw [LinearMap.ker_comp, Submodule.ker_mkQ] at h
  exact h

/-- The actual mixed Hodge structure on the nth associated graded vector space. -/
def grWeight (M : MHS U) (n : ℤ) : MHS (Filtered.Graded M.W n) :=
  (M.isSub_previous n).quotient

theorem isPure_grWeight (M : MHS U) (n : ℤ) : (M.grWeight n).IsPure n := by
  constructor
  · intro i hi
    change ((M.W i).comap (M.W n).subtype).map (Filtered.previous M.W n).mkQ = ⊥
    rw [← le_bot_iff, Submodule.map_le_iff_le_comap, Submodule.comap_bot, Submodule.ker_mkQ]
    exact Submodule.comap_mono (M.monoW (show i ≤ n - 1 by omega))
  · intro i hi
    have h : (M.W i).comap (M.W n).subtype = ⊤ :=
      top_unique fun x _ => M.monoW hi x.property
    change ((M.W i).comap (M.W n).subtype).map (Filtered.previous M.W n).mkQ = ⊤
    rw [h, Submodule.map_top, Submodule.range_mkQ]

namespace Hom

/-- The restriction to weight subobjects is itself a morphism. -/
def weightHom (f : Hom M N) (n : ℤ) : Hom (M.isSub_W n).sub (N.isSub_W n).sub :=
  (f.comp (M.isSub_W n).inclusion).liftSub (N.isSub_W n) (by
    rintro _ ⟨x, rfl⟩
    exact f.mapW n ⟨_, x.property, rfl⟩)

@[simp] theorem weightHom_toLinearMap (f : Hom M N) (n : ℤ) :
    (f.weightHom n).toLinearMap = f.weightMap n := rfl

/-- The associated graded map, as a morphism between pure structures. -/
def grWeightHom (f : Hom M N) (n : ℤ) : Hom (M.grWeight n) (N.grWeight n) :=
  ((N.isSub_previous n).projection.comp (f.weightHom n)).descQuotient
    (M.isSub_previous n) (by
      change Filtered.previous M.W n ≤
        LinearMap.ker (((Filtered.previous N.W n).mkQ).comp (f.weightMap n))
      rw [LinearMap.ker_comp, Submodule.ker_mkQ]
      exact Filtered.previous_le_comap (A := M.W) (B := N.W) (f := f.toLinearMap) f.mapW n)

@[simp] theorem grWeightHom_toLinearMap (f : Hom M N) (n : ℤ) :
    (f.grWeightHom n).toLinearMap = f.grWeightMap n := rfl

@[simp] theorem grWeightHom_id (M : MHS U) (n : ℤ) :
    (id M).grWeightHom n = id (M.grWeight n) := by
  apply Hom.ext
  exact Filtered.gradedMap_id M.W n

@[simp] theorem grWeightHom_comp (g : Hom N P) (f : Hom M N) (n : ℤ) :
    (g.comp f).grWeightHom n = (g.grWeightHom n).comp (f.grWeightHom n) := by
  apply Hom.ext
  exact Filtered.gradedMap_comp (A := M.W) (B := N.W) (C := P.W)
    (f := f.toLinearMap) (g := g.toLinearMap) g.mapW f.mapW n

end Hom

end StackMHS.MHS
