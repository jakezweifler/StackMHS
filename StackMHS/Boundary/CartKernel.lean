module

public import StackMHS.Hodge.Cx.Cart
public import StackMHS.Hodge.Cx.Subcomplex

/-!
# The joint kernel of a homotopy Cartesian square

Assume that cochains on the overlap extend to one piece and that every
compatible pair of cochains extends to the union. The homotopy Cartesian
condition then implies acyclicity of the kernel of simultaneous restriction.
This is the binary step of the closed-cover descent argument.
-/

@[expose] public noncomputable section

open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Cx

namespace StackMHS.Boundary.CartKernel

variable {A B C D : Cx} {t : A ⟶ₖ B} {l : A ⟶ₖ C} {r : B ⟶ₖ D} {b : C ⟶ₖ D}
  (sq : IsCart t l r b)

/-- Map to the strict pullback, viewed as the kernel of the difference. -/
def joint : A ⟶ₖ (MV.diff r b).ker.cx :=
  (MV.diff r b).ker.lift (prod.lift t l) (fun i x => by
    rw [Hom.mem_ker]
    change ((MV.diff r b).comp (prod.lift t l)).f i x = 0
    rw [MV.zero sq.comm]
    rfl)

variable (he : ∀ i, Function.Surjective (r.f i))
  (hg : ∀ i (x : B.E i) (y : C.E i), r.f i x = b.f i y →
    ∃ z : A.E i, t.f i z = x ∧ l.f i z = y)

include he in
theorem diff_surjective (i : ℤ) : Function.Surjective ((MV.diff r b).f i) := by
  intro x
  obtain ⟨y, rfl⟩ := he i x
  exact ⟨prod.mk y 0, by simp⟩

include hg in
theorem joint_surjective (i : ℤ) : Function.Surjective ((joint sq).f i) := by
  intro x
  have h := (MV.diff r b).f_val_ker x
  rw [MV.diff_f, sub_eq_zero] at h
  obtain ⟨z, hz, hz'⟩ := hg i _ _ h
  exact ⟨z, (MV.diff r b).ker.val_ext (prod.ext hz hz')⟩

include he in
theorem joint_qiso : (joint sq).Qiso := by
  apply ((MV.diff r b).qiso_toFiber (diff_surjective he)).cancel_left
  exact (MV.isCart_iff sq.comm).mp sq

include he hg in
theorem acyclic : (joint sq).ker.cx.Acyclic :=
  ((joint sq).shortExact_ker (joint_surjective sq hg)).qiso_g_iff.mp (joint_qiso sq he)

include sq he hg in
/-- A cocycle vanishing on both pieces has a primitive with the same vanishing. -/
theorem primitive {i j : ℤ} (e : i + 1 = j) (x : A.E j) (hx : A.Cycle x)
    (ht : t.f j x = 0) (hl : l.f j x = 0) :
    ∃ y : A.E i, A.d e y = x ∧ t.f i y = 0 ∧ l.f i y = 0 := by
  have hz : x ∈ (joint sq).ker j := by
    rw [Hom.mem_ker]
    apply (MV.diff r b).ker.val_ext
    rw [map_zero]
    exact prod.ext ht hl
  let z := (joint sq).ker.sub x hz
  have h : (joint sq).ker.cx.Cycle z := ((joint sq).ker.cycle_sub x hz).mpr hx
  obtain ⟨y, hy⟩ := ((exact_iff.mp (acyclic sq he hg j)) z h).exists_d_eq e
  have h₀ := congrArg (MV.diff r b).ker.val ((joint sq).f_val_ker y)
  refine ⟨(joint sq).ker.val y, congrArg (joint sq).ker.val hy, ?_, ?_⟩
  · exact congrArg prod.fst h₀
  · exact congrArg prod.snd h₀

end StackMHS.Boundary.CartKernel
