module

public import StackMHS.Betti.DenseAnalytic
public import StackMHS.Geometry.Proj.Defs
import StackMHS.Geometry.LogComparison
import StackMHS.Geometry.ModSh.VB
import StackMHS.Geometry.Proj.UnitOpen
import StackMHS.Betti.An.Sheaf

/-!
# Algebraizing clopen subsets of projective complex schemes

The projective comparison for the structure sheaf over ℂ identifies
global sections without any scalar extension. Apply this to the analytic
section equal to 1 on a clopen and 0 elsewhere. The resulting algebraic
idempotent cuts out a Zariski clopen. For a smooth scheme this works in
particular for each analytic path component.
-/

@[expose] public noncomputable section

open TopologicalSpace Topology Set Filter AlgebraicGeometry
open OAI.NumberTheory.Transcendence

namespace StackMHS.Betti

/-- The complex point of the base field defined by its identity embedding. -/
abbrev complexBasePoint : (Sp ℂ).pt ℂ := Sp.pt (RingHom.id ℂ)

variable {X : Scheme.{0}} (π : X ⟶ Sp ℂ) [IsProjective π]

private theorem gaga_sections :
    Function.Bijective (π.anUnit complexBasePoint).sections := by
  have h := QC.GAGA.canonical π complexBasePoint
  unfold complexBasePoint at h
  rw [Sp.toRingHom_pt] at h
  let := Module.compHom X.𝒪.self.Sections π.spSections
  let := Module.compHom (π.ASheaf complexBasePoint).self.Sections
    (π.ASheaf complexBasePoint).holScalar
  have hh := h.sections (π.anUnit complexBasePoint).toMod X.𝒪.vbOfRank_self.fp
    (π.anUnit complexBasePoint).isBC_toMod
  exact hh.bijective Function.bijective_id

private theorem clopen_of_idempotent (u : X.𝒪.Sections) (hu : u * u = u) :
    IsClopen {x : X | IsUnit (u x ())} := by
  have reg (v : X.𝒪.Sections) : IsOpen {x : X | IsUnit (v x ())} := by
    rw [isOpen_iff_mem_nhds]
    exact fun x hx => (v.isGlobal.regAt x).eventually_isUnit hx
  have he : {x : X | IsUnit (u x ())}ᶜ = {x : X | IsUnit ((1 - u : X.𝒪.Sections) x ())} := by
    ext x
    have : IsLocalRing (X.𝒪.stalk x) := inferInstanceAs (IsLocalRing (X.Os x))
    change ¬IsUnit (u x ()) ↔ IsUnit (1 - u x ())
    refine ⟨fun h => (IsLocalRing.isUnit_or_isUnit_one_sub_self _).resolve_left h, ?_⟩
    intro h h'
    have e : u x () * u x () = u x () := congrArg (fun v : X.𝒪.Sections => v x ()) hu
    have hk : u x () * (1 - u x ()) = 0 := by rw [mul_sub, mul_one, e, sub_self]
    exact (h'.mul h).ne_zero hk
  exact ⟨isOpen_compl_iff.mp (he.symm ▸ reg (1 - u)), reg u⟩

/-- Every analytic clopen of a projective scheme over ℂ is algebraic. -/
theorem projective_clopen {D : Set (π.An complexBasePoint)} (hd : IsClopen D) :
    ∃ B : Set X, IsClopen B ∧ (π.anSupport complexBasePoint) ⁻¹' B = D := by
  classical
  let R := π.ASheaf complexBasePoint
  let v : R.Raw := fun x => if x ∈ D then 1 else 0
  have hv : R.sheets.Global v := by
    apply Sheets.global_of_regAt
    intro x
    by_cases hx : x ∈ D
    · exact (R.regAt_one x).congr ((hd.isOpen.eventually_mem hx).mono fun y hy =>
        (ite_eq_left hy).symm)
    · exact (R.regAt_zero x).congr ((hd.isClosed.isOpen_compl.eventually_mem hx).mono
        fun y hy => (ite_eq_right hy).symm)
  let w : R.Sections := R.sheets.mkGlobal v hv
  obtain ⟨u, hu⟩ := (gaga_sections π).surjective w
  have he : u * u = u := by
    apply (gaga_sections π).injective
    rw [map_mul, hu]
    ext x
    change v x * v x = v x
    by_cases hx : x ∈ D <;> simp [v, hx]
  refine ⟨_, clopen_of_idempotent u he, ?_⟩
  ext x
  have h : π.anOs x (u x.val.support ()) = v x :=
    congrArg (fun t : R.Sections => t x ()) hu
  change IsUnit (u x.val.support ()) ↔ x ∈ D
  rw [← isUnit_map_iff (π.anOs x), h]
  by_cases hx : x ∈ D <;> simp [v, hx]

/-- Points of a smooth projective complex scheme whose algebraic supports
lie in the same connected component are joined by an analytic path. -/
theorem projective_joined [Smooth π] (x y : π.An complexBasePoint)
    (h : y.val.support ∈ connectedComponent x.val.support) : Joined x y := by
  have := locallyPathConnected_smooth π complexBasePoint
  obtain ⟨B, hB, hB'⟩ := projective_clopen π (IsClopen.pathComponent x)
  rw [← mem_pathComponent_iff, ← hB']
  exact hB.connectedComponent_subset (show x.val.support ∈ B from
    (show x ∈ (π.anSupport complexBasePoint) ⁻¹' B by rw [hB']; exact mem_pathComponent_self _)) h

end StackMHS.Betti
