module

public import StackMHS.Hodge.Subquotient

/-!
# Universal properties of rational subquotients

A factorization through an induced subspace or out of a quotient preserves
the Hodge filtration by the same commuting square after extension of scalars.
This gives the kernel and cokernel universal properties directly for MHS maps.
-/

@[expose] public noncomputable section

namespace StackMHS.MHS.Hom

variable {U V Z : Type*} [AddCommGroup U] [Module ℚ U] [FiniteDimensional ℚ U]
  [AddCommGroup V] [Module ℚ V] [FiniteDimensional ℚ V]
  [AddCommGroup Z] [Module ℚ Z] [FiniteDimensional ℚ Z]
  {M : MHS U} {N : MHS V} {P : MHS Z}

/-- Restrict the target when the underlying rational image is in a substructure. -/
def liftSub (f : Hom M N) {S : Submodule ℚ V} (h : N.IsSub S)
    (hf : LinearMap.range f.toLinearMap ≤ S) : Hom M h.sub where
  toLinearMap := f.toLinearMap.codRestrict S fun x => hf (LinearMap.mem_range_self _ x)
  mapW n := by
    change _ ≤ (N.W n).comap S.subtype
    rw [← Submodule.map_le_iff_le_comap, ← Submodule.map_comp, LinearMap.subtype_comp_codRestrict]
    exact f.mapW n
  mapF p := by
    change _ ≤ (N.F p).comap (S.subtype.baseChange ℂ)
    rw [← Submodule.map_le_iff_le_comap, ← Submodule.map_comp, ← LinearMap.baseChange_comp,
      LinearMap.subtype_comp_codRestrict]
    exact f.mapF p

/-- Descend a morphism vanishing on a rational substructure. -/
def descQuotient (f : Hom M N) {S : Submodule ℚ U} (h : M.IsSub S)
    (hf : S ≤ LinearMap.ker f.toLinearMap) : Hom h.quotient N where
  toLinearMap := S.liftQ f.toLinearMap hf
  mapW n := by
    change ((M.W n).map S.mkQ).map _ ≤ _
    rw [← Submodule.map_comp, Submodule.liftQ_mkQ]
    exact f.mapW n
  mapF p := by
    change ((M.F p).map (S.mkQ.baseChange ℂ)).map _ ≤ _
    rw [← Submodule.map_comp, ← LinearMap.baseChange_comp, Submodule.liftQ_mkQ]
    exact f.mapF p

@[simp] theorem inclusion_liftSub (f : Hom M N) {S : Submodule ℚ V} (h : N.IsSub S)
    (hf : LinearMap.range f.toLinearMap ≤ S) : h.inclusion.comp (f.liftSub h hf) = f := by
  apply Hom.ext
  rfl

@[simp] theorem descQuotient_projection (f : Hom M N) {S : Submodule ℚ U} (h : M.IsSub S)
    (hf : S ≤ LinearMap.ker f.toLinearMap) : (f.descQuotient h hf).comp h.projection = f := by
  apply Hom.ext
  exact S.liftQ_mkQ _ _

/-- A map annihilated by `g` factors uniquely through its kernel in MHS. -/
theorem kernel_existsUnique (f : Hom M N) (g : Hom N P)
    (h : g.toLinearMap.comp f.toLinearMap = 0) :
    ∃! l : Hom M g.kernel, g.isSub_ker.inclusion.comp l = f := by
  refine ⟨f.liftSub g.isSub_ker (LinearMap.range_le_ker_iff.mpr h),
    inclusion_liftSub .., ?_⟩
  intro l hl
  apply Hom.ext
  apply LinearMap.ext
  intro x
  exact Subtype.ext (congrArg (fun k : Hom M N => k x) hl)

/-- A map killing the image of `f` factors uniquely through its cokernel in MHS. -/
theorem cokernel_existsUnique (f : Hom M N) (g : Hom N P)
    (h : g.toLinearMap.comp f.toLinearMap = 0) :
    ∃! l : Hom f.cokernel P, l.comp f.isSub_range.projection = g := by
  refine ⟨g.descQuotient f.isSub_range (LinearMap.range_le_ker_iff.mpr h),
    descQuotient_projection .., ?_⟩
  intro l hl
  apply Hom.ext
  apply LinearMap.ext
  intro y
  obtain ⟨x, rfl⟩ := (LinearMap.range f.toLinearMap).mkQ_surjective y
  exact congrArg (fun k : Hom N P => k x) hl

end StackMHS.MHS.Hom
