/-
Adapted in part from OpenAI, openai/math, Apache License 2.0.
Revision 25d68c071b4859f800ddbe07a3d51f37830104d2.
Source lean/OAI/NumberTheory/Transcendence/Groups/Hodge/Sub.lean, MHS section.
Use rational submodules and base change in place of matrices, torus stability
and rational points. Reuse the unchanged opposition lemmas from Strict.lean.
-/
module

public import StackMHS.Hodge.Exact

/-!
# Rational substructures and quotient structures

Deligne, *Théorie de Hodge II*, 2.3.5 (ii). A rational subspace gives a
substructure when its complexification is homogeneous for the two splittings.
We prove this condition for every kernel, image and weight subspace.
-/

@[expose] public noncomputable section

open scoped TensorProduct
open OAI.NumberTheory.Transcendence.Groups

namespace StackMHS

section Complexification

variable {U V : Type*} [AddCommGroup U] [Module ℚ U] [AddCommGroup V] [Module ℚ V]

theorem baseChange_ker (f : U →ₗ[ℚ] V) :
    (LinearMap.ker f).baseChange ℂ = LinearMap.ker (f.baseChange ℂ) := by
  have he : Function.Exact ((LinearMap.ker f).subtype.baseChange ℂ) (f.baseChange ℂ) :=
    Module.Flat.lTensor_exact ℂ f.exact_subtype_ker_map
  exact he.linearMap_ker_eq.symm

theorem baseChange_comap (P : Submodule ℚ V) (f : U →ₗ[ℚ] V) :
    (P.comap f).baseChange ℂ = (P.baseChange ℂ).comap (f.baseChange ℂ) := by
  rw [← P.ker_mkQ, ← LinearMap.ker_comp, baseChange_ker, LinearMap.baseChange_comp,
    LinearMap.ker_comp, baseChange_ker]

theorem conjSub_comap (P : Submodule ℂ (ℂ ⊗[ℚ] V)) (f : U →ₗ[ℚ] V) :
    conjSub (P.comap (f.baseChange ℂ)) = (conjSub P).comap (f.baseChange ℂ) := by
  ext x
  simp only [mem_conjSub, Submodule.mem_comap, conjC_natural]

theorem conjSub_map (P : Submodule ℂ (ℂ ⊗[ℚ] U)) (f : U →ₗ[ℚ] V) :
    conjSub (P.map (f.baseChange ℂ)) = (conjSub P).map (f.baseChange ℂ) := by
  ext y
  constructor
  · intro h
    obtain ⟨x, hx, he⟩ := Submodule.mem_map.mp (mem_conjSub.mp h)
    refine ⟨conjC U x, by simpa, ?_⟩
    rw [← conjC_natural, he, conjC_conjC]
  · rintro ⟨x, hx, rfl⟩
    exact mem_conjSub.mpr ⟨conjC U x, mem_conjSub.mp hx, (conjC_natural f x).symm⟩

end Complexification

namespace MHS

variable {U V : Type*} [AddCommGroup U] [Module ℚ U] [FiniteDimensional ℚ U]
  [AddCommGroup V] [Module ℚ V] [FiniteDimensional ℚ V]
  {M : MHS U} {N : MHS V}

/-- Both Deligne gradings restrict to the complexification of this rational subspace. -/
def IsSub (M : MHS U) (S : Submodule ℚ U) : Prop :=
  TripleGraded M.Wℂ M.F M.G (S.baseChange ℂ)

theorem isSub_W (M : MHS U) (n : ℤ) : M.IsSub (M.W n) :=
  M.opposed.tripleGraded_W n

theorem Hom.isSub_ker (f : Hom M N) : M.IsSub (LinearMap.ker f.toLinearMap) := by
  rw [IsSub, baseChange_ker]
  exact f.tripleMap.ker_graded M.opposed N.opposed

theorem Hom.isSub_range (f : Hom M N) : N.IsSub (LinearMap.range f.toLinearMap) := by
  rw [IsSub, baseChange_range]
  exact f.tripleMap.range_graded M.opposed

namespace IsSub

variable {S : Submodule ℚ U} (h : M.IsSub S)

/-- The induced rational and complex filtrations on a subspace. -/
def sub (h : M.IsSub S) : MHS S where
  W n := (M.W n).comap S.subtype
  F p := (M.F p).comap (S.subtype.baseChange ℂ)
  opposed := by
    simp only [baseChange_comap, conjSub_comap]
    have hi : Function.Injective (S.subtype.baseChange ℂ) :=
      (Module.FaithfullyFlat.lTensor_injective_iff_injective ℚ ℂ _).mpr S.subtype_injective
    exact M.opposed.comap (f := S.subtype.baseChange ℂ) hi h

/-- The quotient filtrations on the actual vector space quotient. -/
def quotient (h : M.IsSub S) : MHS (U ⧸ S) where
  W n := (M.W n).map S.mkQ
  F p := (M.F p).map (S.mkQ.baseChange ℂ)
  opposed := by
    simp only [baseChange_map, conjSub_map]
    have hs : Function.Surjective (S.mkQ.baseChange ℂ) :=
      (Module.FaithfullyFlat.lTensor_surjective_iff_surjective ℚ ℂ _).mpr S.mkQ_surjective
    apply M.opposed.map (f := S.mkQ.baseChange ℂ) hs
    rw [← baseChange_ker, S.ker_mkQ]
    exact h

/-- The inclusion of a substructure. -/
def inclusion : Hom h.sub M where
  toLinearMap := S.subtype
  mapW _ := Submodule.map_comap_le _ _
  mapF _ := Submodule.map_comap_le _ _

/-- The projection to a quotient structure. -/
def projection : Hom M h.quotient where
  toLinearMap := S.mkQ
  mapW _ := le_rfl
  mapF _ := le_rfl

/-- The canonical subobject sequence is exact on every rational weight step. -/
theorem weight_shortExact (n : ℤ) :
    Function.Injective (h.inclusion.weightMap n) ∧
    Function.Exact (h.inclusion.weightMap n) (h.projection.weightMap n) ∧
    Function.Surjective (h.projection.weightMap n) :=
  h.inclusion.weight_shortExact h.projection S.subtype_injective
    (LinearMap.exact_subtype_mkQ S) S.mkQ_surjective n

end IsSub

/-- The kernel with induced filtrations. -/
abbrev Hom.kernel (f : Hom M N) := f.isSub_ker.sub

/-- The image with induced filtrations. -/
abbrev Hom.image (f : Hom M N) := f.isSub_range.sub

/-- The cokernel with quotient filtrations. -/
abbrev Hom.cokernel (f : Hom M N) := f.isSub_range.quotient

end MHS
end StackMHS
