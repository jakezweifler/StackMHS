module

public import StackMHS.Duality.GermSliceCompact

/-!
# Finite averaging for the cochains of a slice

The range of restriction will consist of the fixed cochains. Averaging
produces both fixed representatives of fixed classes and fixed primitives
of invariant boundaries, identifying the resulting cohomology with the
fixed subspace of cohomology.
-/

@[expose] public noncomputable section

open OAI.NumberTheory.Transcendence

namespace StackMHS.Betti.GermSum.Slice

variable {A B : Cx.{0}} [B.Scalar ℚ]
    {Γ : Type*} [Group Γ] [Finite Γ] (F : Γ → (B ⟶ₖ B))
    (hmul : ∀ g h, (F g).comp (F h) = F (h*g)) {i : ℤ}

open scoped Classical

def reynolds : B ⟶ₖ B :=
  let _ := Fintype.ofFinite Γ
  (Fintype.card Γ : ℚ)⁻¹ • ∑ g, F g

include hmul in
theorem comp_reynolds (g : Γ) : (F g).comp (reynolds F) = reynolds F := by
  let _ := Fintype.ofFinite Γ
  unfold reynolds
  rw [Cx.Hom.comp_rat_smul, Cx.Hom.comp_sum]
  simp only [hmul]
  exact congrArg ((Fintype.card Γ : ℚ)⁻¹ • ·) (Equiv.sum_comp (Equiv.mulRight g) F)

include hmul in
theorem reynolds_fixed (x : B.E i) (g : Γ) :
    (F g).f i ((reynolds F).f i x) = (reynolds F).f i x :=
  congrArg (fun p => p.f i x) (comp_reynolds F hmul g)

theorem reynolds_id {x : B.E i} (hx : ∀ g, (F g).f i x = x) :
    (reynolds F).f i x = x := by
  let _ := Fintype.ofFinite Γ
  have hn : (Fintype.card Γ : ℚ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  simp only [reynolds, Cx.Hom.smul_f, Cx.Hom.sum_f, AddMonoidHom.smul_apply,
    AddMonoidHom.finsetSum_apply, hx, Finset.sum_const, Finset.card_univ]
  rw [← Nat.cast_smul_eq_nsmul ℚ, inv_smul_smul₀ hn]

theorem reynolds_id_H {x : B.H i} (hx : x ∈ fixedH F i) :
    (reynolds F).H i x = x := by
  let _ := Fintype.ofFinite Γ
  have hn : (Fintype.card Γ : ℚ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  change ∀ g, (F g).H i x = x at hx
  simp only [reynolds, Cx.Hom.smul_H, Cx.Hom.sum_H, AddMonoidHom.smul_apply,
    AddMonoidHom.finsetSum_apply, hx, Finset.sum_const, Finset.card_univ]
  rw [← Nat.cast_smul_eq_nsmul ℚ, inv_smul_smul₀ hn]

variable (f : A ⟶ₖ B) (hinj : ∀ q, Function.Injective (f.f q))
    (hr : ∀ q (x : B.E q), (∀ g, (F g).f q x = x) ↔ ∃ y, f.f q y = x)

omit [Group Γ] [Finite Γ] in
include hr in
theorem fixed_image (x : A.H i) : f.H i x ∈ fixedH F i := by
  obtain ⟨z,hz,rfl⟩ := Cx.cl_surj x
  intro g
  rw [f.H_cl hz, Cx.Hom.H_cl _ (hz.map f), (hr i _).mpr ⟨z,rfl⟩ g]

include hmul hinj hr in
theorem injective_H (i : ℤ) : Function.Injective (f.H i) := by
  rw [f.H_inj_iff]
  intro x _ hd
  obtain ⟨y,hy⟩ := hd.exists_d_eq (sub_add_cancel i 1)
  obtain ⟨z,hz⟩ := (hr _ _).mp (reynolds_fixed F hmul y)
  refine (A.bdry_iff (sub_add_cancel i 1) x).mpr ⟨z,hinj _ ?_⟩
  rw [← f.comm, hz, (reynolds F).comm, hy]
  exact reynolds_id F ((hr _ _).mpr ⟨x,rfl⟩)

include hmul hinj hr in
theorem lift_fixed_H (x : B.H i) (hx : x ∈ fixedH F i) : ∃ y, f.H i y = x := by
  obtain ⟨z,hz,rfl⟩ := Cx.cl_surj x
  obtain ⟨y,hy⟩ := (hr _ _).mp (reynolds_fixed F hmul z)
  have hcy : A.Cycle y := by
    apply hinj (i+1)
    rw [← f.comm, hy, map_zero]
    exact hz.map _
  refine ⟨A.cl y,?_⟩
  rw [f.H_cl hcy, hy, ← (reynolds F).H_cl hz, reynolds_id_H F hx]

/-- Identification induced by the original cochain morphism. -/
def fixedHEquiv [A.Scalar ℚ] (i : ℤ) : A.H i ≃ₗ[ℚ] fixedH F i :=
  LinearEquiv.ofBijective
    ((f.HLinear f.linear_rat i).codRestrict _ (fixed_image F f hr))
    ⟨fun _ _ he => injective_H F hmul f hinj hr i (congrArg Subtype.val he), fun x => by
      obtain ⟨y,hy⟩ := lift_fixed_H F hmul f hinj hr x.val x.property
      exact ⟨y,Subtype.ext hy⟩⟩

end StackMHS.Betti.GermSum.Slice
