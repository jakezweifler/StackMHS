module

public import StackMHS.Geometry.NCStrata
public import StackMHS.Boundary.OrderedRepeatsLocus
import StacksFrontier.AlgebraicGeometry.Morphisms.EtaleBasics.NormalCrossings.FibrePowerBaseChange
import Mathlib.Data.Fin.Tuple.Basic

/-!
# Smooth fibre powers of the normalization

Over the ambient scheme, the positive fibre powers of the normalization
agree with those over the divisor. The distinct loci correspond under
these isomorphisms, so the positive distinct loci are smooth over a
perfect field.

Repetitions preserve smoothness. On the open where two coordinates
agree, deleting one of them is étale. Indeed re-inserting the other
coordinate is unramified, and the composite is the open inclusion.
Together with the distinct locus these opens cover the fibre power.
-/

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Stacks.Divisors
open StackMHS.Boundary.Ordered

universe u

namespace StackMHS.NCStrata

section General

variable {B X S : Scheme.{u}} (ν : B ⟶ X) [Unramified ν]

/-- Over a finite unramified map the distinct open stays finite over the base. -/
theorem finiteDistinct [IsFinite ν] (n : ℕ) :
    IsFinite ((distinctOpen ν n).ι ≫ fibrePowerProj ν n) := by
  have : IsClosedImmersion (distinctOpen ν n).ι := by
    apply IsClosedImmersion.of_isPreimmersion
    rw [Scheme.Opens.range_ι]
    exact isClosed_fibrePowerDistinctLocus ν n
  have := finite_fibrePowerProj ν n
  infer_instance

/-- On the open where two coordinates agree, deleting one of the two is étale. -/
theorem etale_delete_repeat {n : ℕ} (i j : Fin (n + 1)) (hne : i ≠ j) :
    let U := fibrePowerPair ν (n + 1) i j ⁻¹ᵁ (pullback.diagonal ν).opensRange
    Etale (U.ι ≫ powerMap ν i.succAbove) := by
  intro U
  have he := repeatOpen_leg ν i j
  obtain ⟨k, hk⟩ := Fin.exists_succAbove_eq hne.symm
  let g : Fin (n + 1) → Fin n := i.insertNth (α := fun _ => Fin n) k id
  have hf : (U.ι ≫ powerMap ν i.succAbove) ≫ powerMap ν g = U.ι := by
    apply powerExt ν
    · erw [Category.assoc, Category.assoc, powerMap_proj ν g, powerMap_proj ν i.succAbove]
    · intro l
      simp only [Category.assoc, powerMap_leg]
      induction l using i.succAboveCases
      · simpa only [g, Fin.insertNth_apply_same, hk] using he.symm
      · simp only [g, Fin.insertNth_apply_succAbove, id_eq]
  have : Unramified (powerMap ν g ≫ fibrePowerProj ν (n + 1)) := by
    rw [powerMap_proj]
    exact unramified_fibrePowerProj ν n
  have := unramified_of_comp (powerMap ν g) (fibrePowerProj ν (n + 1))
  have : Etale ((U.ι ≫ powerMap ν i.succAbove) ≫ powerMap ν g) := by
    rw [hf]
    infer_instance
  exact Etale.of_comp_of_unramified _ (powerMap ν g)

/-- For a separated unramified map, smoothness of the positive distinct
loci implies smoothness of all positive fibre powers over the ground scheme. -/
theorem smooth_fibrePowerProj_of_distinct [IsSeparated ν] (π : X ⟶ S)
    (hs : ∀ n : ℕ, 1 ≤ n → Smooth ((distinctOpen ν n).ι ≫ fibrePowerProj ν n ≫ π))
    (n : ℕ) (hn : 1 ≤ n) : Smooth (fibrePowerProj ν n ≫ π) := by
  induction n with
  | zero => omega
  | succ n ih =>
    have hl (x : fibrePower ν (n + 1)) :
        ∃ U : (fibrePower ν (n + 1)).Opens, x ∈ U ∧
          Smooth (U.ι ≫ fibrePowerProj ν (n + 1) ≫ π) := by
      by_cases hx : x ∈ fibrePowerDistinctLocus ν (n + 1)
      · exact ⟨distinctOpen ν (n + 1), hx, hs (n + 1) hn⟩
      unfold fibrePowerDistinctLocus at hx
      simp only [Set.mem_ofPred_eq, not_forall, not_not] at hx
      obtain ⟨i, j, hij, hx⟩ := hx
      let U := fibrePowerPair ν (n + 1) i j ⁻¹ᵁ (pullback.diagonal ν).opensRange
      have hn' : 1 ≤ n := by
        obtain ⟨k, _⟩ := Fin.exists_succAbove_eq hij
        exact Nat.succ_le_iff.mpr k.pos
      have := ih hn'
      have : Etale (U.ι ≫ powerMap ν i.succAbove) := etale_delete_repeat ν i j hij
      refine ⟨U, hx, ?_⟩
      rw [← powerMap_proj_assoc ν i.succAbove, ← Category.assoc]
      infer_instance
    choose U hx hu using hl
    have : IsZariskiLocalAtSource (@Smooth.{u}) :=
      HasRingHomProperty.instIsZariskiLocalAtSource (Q := RingHom.Smooth)
    exact IsZariskiLocalAtSource.of_iSup_eq_top (P := @Smooth) U
      (top_le_iff.mp fun x _ => TopologicalSpace.Opens.mem_iSup.mpr ⟨x, hx x⟩) hu

end General

section Divisor

variable {K : Type u} [Field K] [PerfectField K] (X : SchFT K)
    (D : X.X.IdealSheafData) (hD : IsNormalCrossingsDivisor D)

include hD

/-- Smoothness of ordered distinct branches with positive arity computed over X. -/
theorem smoothAmbientDistinctSucc (n : ℕ) :
    Smooth ((distinctOpen (divisorNormalization D ≫ D.subschemeι) (n + 1)).ι ≫
      fibrePowerProj (divisorNormalization D ≫ D.subschemeι) (n + 1) ≫ X.π) := by
  let e := fibrePowerMonoIso (divisorNormalization D) D.subschemeι n
  have h : distinctOpen (divisorNormalization D ≫ D.subschemeι) (n + 1) =
      e.hom ⁻¹ᵁ normalizationDistinctOpens D (n + 1) :=
    TopologicalSpace.Opens.ext (fibrePowerDistinctLocus_mono _ _ _)
  rw [h]
  have := smooth X D hD (n + 1) (Nat.succ_pos n)
  have hs : Smooth ((e.hom.preimageIso (normalizationDistinctOpens D (n + 1))).hom ≫
      normalizationDistinctToAmbient D (n + 1) ≫ X.π) := by infer_instance
  unfold normalizationDistinctToAmbient at hs
  rw [Category.assoc, Scheme.Hom.preimageIso_hom_ι_assoc, Category.assoc,
    ← Category.assoc (fibrePowerProj _ _), ← Category.assoc e.hom _ X.π,
    fibrePowerMonoIso_hom_proj] at hs
  exact hs

/-- A smooth ambient scheme gives a smooth augmented diagram, including arity zero. -/
theorem smoothAmbientDistinct [Smooth X.π] (n : ℕ) :
    Smooth ((distinctOpen (divisorNormalization D ≫ D.subschemeι) n).ι ≫
      fibrePowerProj (divisorNormalization D ≫ D.subschemeι) n ≫ X.π) := by
  cases n with
  | zero =>
    change Smooth ((distinctOpen (divisorNormalization D ≫ D.subschemeι) 0).ι ≫ 𝟙 X.X ≫ X.π)
    erw [Category.id_comp X.π]
    exact smooth_comp _ X.π
  | succ n => exact smoothAmbientDistinctSucc X D hD n

/-- All levels of the normalization Čech nerve are smooth, including repeated branches. -/
theorem smoothAmbientPower (n : ℕ) :
    Smooth (fibrePowerProj (divisorNormalization D ≫ D.subschemeι) (n + 1) ≫ X.π) := by
  have := (normalization D hD).2.1
  have := unramified_divisorNormalizationToAmbient D
  apply smooth_fibrePowerProj_of_distinct _ _ _ _ (Nat.succ_pos n)
  rintro (_ | m) hm
  · omega
  · exact smoothAmbientDistinctSucc X D hD m

end Divisor

end StackMHS.NCStrata
