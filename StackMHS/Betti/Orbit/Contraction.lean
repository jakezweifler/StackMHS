/-
Adapted from earlier local work in jakezweifler/moduli-of-curves.
Moduli/Nonvanishing/Betti/Descent/Contraction.lean,
Git blob 02cfb9982b6245121bc2667b3dbd0975eb8717bd.
-/
module

public import Mathlib.Topology.Homotopy.Contractible
public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.Topology.IsLocalHomeomorph

/-! # Contracting neighborhoods in an analytic orbit space -/

@[expose] public noncomputable section

open Function Topology Filter Set Metric
open scoped unitInterval

namespace StackMHS.OrbitComparison

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]

/-- An equivariant contraction descends along an open quotient. -/
theorem contract_quotient {q : X → Y} (hq : IsOpenQuotientMap q) (a : X)
    (H : I × X → X) (hc : Continuous H)
    (hz : ∀ x, H (0,x) = a) (ho : ∀ x, H (1,x) = x)
    (he : ∀ t x y, q x = q y → q (H (t,x)) = q (H (t,y))) :
    ContractibleSpace Y := by
  let s := surjInv hq.surjective
  let K : I × Y → Y := fun z => q (H (z.1,s z.2))
  have hk : Continuous K := by
    apply (IsOpenQuotientMap.id.prodMap hq).continuous_comp_iff.mp
    apply (hq.continuous.comp hc).congr
    intro z
    exact he z.1 z.2 (s (q z.2)) (surjInv_eq _ _).symm
  apply (contractible_iff_id_nullhomotopic Y).mpr
  refine ⟨q a,ContinuousMap.Homotopic.symm ⟨⟨⟨K,hk⟩,?_,?_⟩⟩⟩
  · intro y
    exact congrArg q (hz (s y))
  · intro y
    exact (congrArg q (ho (s y))).trans (surjInv_eq _ y)

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem scale_ball {v : E} {r : ℝ} (hv : v ∈ ball (0:E) r) (t : I) :
    (t : ℝ) • v ∈ ball (0:E) r := by
  rw [mem_ball, dist_zero_right] at hv ⊢
  rw [norm_smul, Real.norm_eq_abs,abs_of_nonneg t.property.1]
  exact (mul_le_of_le_one_left (norm_nonneg v) t.property.2).trans_lt hv

variable {Γ : Type} [Group Γ] [Finite Γ] (ρ : Γ →* (X ≃ₜ X))

/-- Use the intersection of finitely many translates of a ball. We need
no invariant choice of norm. The map q may miss points outside this chart. -/
theorem contract_image (p : X → Y) (hc : Continuous p) (ho : IsOpenMap p)
    (rel : ∀ y z, p y = p z ↔ ∃ g, ρ g y = z)
    (x : X) (fix : ∀ g, ρ g x = x)
    (e : OpenPartialHomeomorph X E) (he : x ∈ e.source) (hz : e x = 0)
    (eqv : ∀ g, ∃ L : E →L[ℝ] E, ∀ y, e (ρ g y) = L (e y)) :
    ∃ V : Set Y, V ∈ 𝓝 (p x) ∧ V ⊆ range p ∧ ContractibleSpace V := by
  have ht : (0:E) ∈ e.target := hz ▸ e.map_source he
  have hsmall : ∀ᶠ z in 𝓝 (0:E), z ∈ e.target ∧ ∀ g, ρ g (e.symm z) ∈ e.source := by
    refine (e.open_target.eventually_mem ht).and (eventually_all.mpr fun g => ?_)
    have h : ρ g (e.symm 0) ∈ e.source := by rw [← hz,e.left_inv he,fix]; exact he
    exact ((ρ g).continuous.continuousAt.comp (e.continuousAt_symm ht)).eventually
      (e.open_source.eventually_mem h)
  obtain ⟨r,hr,hs⟩ := Metric.mem_nhds_iff.mp hsmall
  let W := e.source ∩ e ⁻¹' ball (0:E) r
  have op : IsOpen W := e.isOpen_inter_preimage isOpen_ball
  let U := ⋂ g, ρ g ⁻¹' W
  have ou : IsOpen U := isOpen_iInter_of_finite fun g => op.preimage (ρ g).continuous
  have xu : x ∈ U := mem_iInter.mpr fun g => by
    change ρ g x ∈ W
    rw [fix]
    exact ⟨he,by change e x ∈ ball (0:E) r; rw [hz]; exact mem_ball_self hr⟩
  have sub : U ⊆ W := by
    intro y hy
    have h : ρ 1 y ∈ W := mem_iInter.mp hy 1
    rw [map_one] at h
    exact h
  let a : U := ⟨x,xu⟩
  let w (t : I) (y : U) := (t : ℝ) • e y.val
  have hw (t : I) (y : U) : w t y ∈ ball (0:E) r :=
    scale_ball (sub y.property).2 t
  have hw' (t : I) (y : U) : w t y ∈ e.target ∧
      ∀ g, ρ g (e.symm (w t y)) ∈ e.source := hs (hw t y)
  have act (t : I) (y : U) (g : Γ) :
      e (ρ g (e.symm (w t y))) = (t : ℝ) • e (ρ g y.val) := by
    obtain ⟨L,hL⟩ := eqv g
    rw [hL,hL,e.right_inv (hw' t y).1]
    exact L.map_smul _ _
  have hu (t : I) (y : U) : e.symm (w t y) ∈ U := by
    refine mem_iInter.mpr fun g => ⟨(hw' t y).2 g,?_⟩
    change e (ρ g (e.symm (w t y))) ∈ ball (0:E) r
    rw [act]
    exact scale_ball (show ρ g y.val ∈ W from mem_iInter.mp y.property g).2 t
  let H : I × U → U := fun z => ⟨_,hu z.1 z.2⟩
  have hcont : Continuous H := by
    have hy : Continuous (fun z : I × U => e z.2.val) :=
      e.continuousOn.comp_continuous (continuous_subtypeVal.comp continuous_snd)
        (fun z => (sub z.2.property).1)
    exact (e.symm.continuousOn.comp_continuous
      ((continuous_subtypeVal.comp continuous_fst).smul hy)
      (fun z => (hw' z.1 z.2).1)).subtype_mk _
  let q : U → (p '' U) := fun y => ⟨p y,mem_image_of_mem _ y.property⟩
  have hq : IsOpenQuotientMap q :=
    ⟨by rintro ⟨_,y,hy,rfl⟩; exact ⟨⟨y,hy⟩,rfl⟩,
      (hc.comp continuous_subtypeVal).subtype_mk _,
      (ho.comp ou.isOpenMap_subtypeVal).codRestrict _⟩
  refine ⟨p '' U,(ho U ou).mem_nhds (mem_image_of_mem _ xu),image_subset_range _ _,
    contract_quotient hq a H hcont ?_ ?_ ?_⟩
  · intro y
    apply Subtype.ext
    change e.symm ((↑(0:I) : ℝ) • e y.val) = x
    rw [show (↑(0:I) : ℝ) = 0 from rfl,zero_smul,← hz,e.left_inv he]
  · intro y
    apply Subtype.ext
    change e.symm ((↑(1:I) : ℝ) • e y.val) = y.val
    rw [show (↑(1:I) : ℝ) = 1 from rfl,one_smul,e.left_inv (sub y.property).1]
  · intro t y z h
    obtain ⟨g,hg⟩ := (rel y.val z.val).mp (congrArg Subtype.val h)
    refine Subtype.ext ((rel _ _).mpr ⟨g,e.injOn ((hw' t y).2 g) (sub (H (t,z)).property).1 ?_⟩)
    change e (ρ g (e.symm (w t y))) = e (e.symm (w t z))
    rw [act,hg,e.right_inv (hw' t z).1]

end StackMHS.OrbitComparison
