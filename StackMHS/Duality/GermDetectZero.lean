module

public import StackMHS.Duality.GermDetectPoint
public import StackMHS.Betti.DenseAnalytic

/-!
# The action of ordinary degree zero on an orbit class

A closed invariant zero-cochain on an open gives a locally constant
function there. Its action on a germ cocycle supported on one orbit
is scalar multiplication by its value at that orbit.
-/

@[expose] public noncomputable section

open Set Function Topology Filter AlgebraicGeometry Stacks.Groupoids
open StackMHS.Descent.Groupoid StackMHS.Betti.OrbitSlice
open OAI.NumberTheory.Transcendence

namespace StackMHS.Betti.GermSum.Detect

open Slice

variable {X R : Type} [TopologicalSpace X] [TopologicalSpace R]

theorem degreeZero_joined (a : (cochains X).E 0) (ha : (cochains X).Cycle a)
    {x y : X} (h : Joined x y) : degreeZero X a x = degreeZero X a y := by
  obtain ⟨b,hb⟩ := (Betti.Zone.qiso_toAll (A := ℚ) (X := X) 0).surjective ((cochains X).cl a)
  obtain ⟨u,hu,rfl⟩ := Cx.cl_surj b
  rw [Cx.Hom.H_cl _ hu] at hb
  have he := (Cx.cl_eq_cl (hu.map _) ha).mp hb
  obtain ⟨z,hz⟩ := he.exists_d_eq (sub_add_cancel 0 1)
  obtain ⟨v,rfl⟩ := Betti.Zone.toAll_surj z
  have hv : v = 0 := (Betti.isGE _ (by decide)).allEq v 0
  rw [hv,map_zero,map_zero,eq_comm,sub_eq_zero] at hz
  rw [← hz,degreeZero_toAll]
  exact (Betti.cycle_zero_iff u).mp hu x y h

theorem support_weight_zero {a : (cochains X).E 0} {x : X}
    (h : ∀ᶠ y in 𝓝 x, degreeZero X a y = 0) : x ∉ support a := by
  rw [support_degreeZero,mem_closure_iff_frequently]
  exact fun hh => (hh.and_eventually h).exists.elim fun _ he => he.1 he.2

variable {s t : C(R,X)} {U : Set X} (o : IsOpen U)
    [LocallyPathConnectedSpace X]
    (a : (Sections.fixed s t).cx.E 0)
    (ha : (Sections.ordinary s t U).Cycle ((Sections.read s t U).f 0 a))

include ha in
omit [LocallyPathConnectedSpace X] in
theorem cycle_open :
    (cochains U).Cycle ((pull (incl U)).f 0 ((Sections.val s t).f 0 a)) := by
  have hd := (Sections.read_zero s t U ((Sections.fixed s t).cx.d rfl a)).mp
    (((Sections.read s t U).comm rfl a).symm.trans ha)
  rw [Cx.Cycle,Cx.Hom.comm,Cx.Hom.comm]
  apply GermSum.ext
  intro x
  rw [eval_pull,hd _ x.2,map_zero,map_zero]

include o ha in
theorem degreeZero_near {x : X} (hx : x ∈ U) :
    ∀ᶠ y in 𝓝 x, degreeZero X ((Sections.val s t).f 0 a) y =
      degreeZero X ((Sections.val s t).f 0 a) x := by
  have := o.locallyPathConnectedSpace
  let v : U := ⟨x,hx⟩
  have e := o.isOpenEmbedding_subtypeVal.isOpenMap _ (IsOpen.pathComponent v)
  filter_upwards [e.mem_nhds (mem_image_of_mem _ (mem_pathComponent_self v))] with y hy
  obtain ⟨w,hw,rfl⟩ := hy
  have q := (degreeZero_joined _ (cycle_open a ha) (x := v) (y := w) hw).symm
  rw [degreeZero_pull,degreeZero_pull] at q
  exact q

omit [LocallyPathConnectedSpace X] in
theorem constant_act (r : ℚ) {i : ℤ} (c : (cochains X).E i) :
    act (r • weight (fun _ => 1)) c = r • c := by
  change ((product X).f (zero_add i)).flip c _ = _
  rw [map_rat_smul]
  exact congrArg (r • ·) (act_one c)

include o ha in
theorem act_scalar (r : ℚ) {i : ℤ} (c : (Sections.compacts s t U).E i)
    (h : ∀ x ∈ support ((Sections.forget _ _ _).f i c),
      degreeZero X ((Sections.val s t).f 0 a) x = r) :
    (Sections.cup s t U).f (zero_add i) ((Sections.read s t U).f 0 a) c = r • c := by
  apply Sections.forget_injective
  rw [Sections.forget_cup,map_rat_smul,← constant_act r]
  let z := (Sections.val s t).f 0 a
  let u := (Sections.forget s t U).f i c
  change act z u = act _ u
  rw [← sub_eq_zero]
  have eq : act z u - act (r • weight (fun _ => 1)) u =
      act (z - r • weight (fun _ => 1)) u := (map_sub (((product X).f (zero_add i)).flip u) _ _).symm
  rw [eq]
  apply GermSum.ext
  intro x
  rw [map_zero]
  apply (notMem_support _ _).mp
  intro hx
  have su := support_act_right _ _ hx
  refine support_weight_zero ?_ (support_act _ _ hx)
  filter_upwards [degreeZero_near o a ha (Sections.support_forget _ _ c su)] with y hy
  rw [map_sub,map_rat_smul,degreeZero_weight,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,mul_one]
  exact sub_eq_zero.mpr (hy.trans (h x su))

include o ha in
theorem read_zero {T : Set X} (hT : U ⊆ closure T)
    (hv : ∀ x ∈ T, x ∈ U → degreeZero X ((Sections.val s t).f 0 a) x = 0) :
    (Sections.read s t U).f 0 a = 0 := by
  apply (Sections.read_zero _ _ _ _).mpr
  intro x hx
  apply (notMem_support _ _).mp
  apply support_weight_zero
  have he := degreeZero_near o a ha hx
  obtain ⟨y,hy,hu,eq⟩ := ((mem_closure_iff_frequently.mp (hT hx)).and_eventually
    ((o.eventually_mem hx).and he)).exists
  exact he.mono fun z hz => hz.trans (eq.symm.trans (hv _ hy hu))

end StackMHS.Betti.GermSum.Detect
