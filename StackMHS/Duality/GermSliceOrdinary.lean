module

public import StackMHS.Duality.GermSliceAverage
public import StackMHS.Duality.GermSliceSimplices

/-!
# Invariant ordinary germs restricted to a local chart

Any invariant germ cochain on the chart admits a strictly invariant
singular representative by finite averaging. Extend it as a singular
cochain and take its germs on the entire object space. Such extensions
agree throughout the saturation by étaleness of both projections.
-/

@[expose] public noncomputable section

open Set Topology AlgebraicGeometry Stacks.Groupoids
open StackMHS.Descent.Groupoid StackMHS.Betti.OrbitSlice
open OAI.NumberTheory.Transcendence

namespace StackMHS.Betti.GermSum.Slice

section Action

variable {Γ : Type*} [Group Γ] {Y : Type} [TopologicalSpace Y] (ρ : Γ →* (Y ≃ₜ Y))

abbrev ordinaryAction (g : Γ) := pull (homeoMap (ρ g))
abbrev compactAction (g : Γ) := compactPull (ρ g)
abbrev singularAction (g : Γ) := Betti.pull ℚ (homeoMap (ρ g))

theorem ordinaryAction_mul (g h : Γ) :
    (ordinaryAction ρ g).comp (ordinaryAction ρ h) = ordinaryAction ρ (h*g) := by
  rw [ordinaryAction, ordinaryAction, ordinaryAction, ← pull_comp, map_mul]
  rfl

theorem compactAction_mul (g h : Γ) :
    (compactAction ρ g).comp (compactAction ρ h) = compactAction ρ (h*g) := by
  refine Cx.Hom.ext fun i x => (compactSupport Y).val_ext ?_
  exact congrArg (fun f => f.f i ((val Y).f i x)) (ordinaryAction_mul ρ g h)

theorem singularAction_mul (g h : Γ) :
    (singularAction ρ g).comp (singularAction ρ h) = singularAction ρ (h*g) := by
  rw [singularAction, singularAction, singularAction, ← Betti.pull_comp, map_mul]
  rfl

variable [Finite Γ]

theorem strict_representative {i : ℤ} (x : (cochains Y).E i)
    (hx : ∀ g, (ordinaryAction ρ g).f i x = x) :
    ∃ z : (Betti.cochain ℚ Y).E i, (Betti.Zone.toAll ℚ Y).f i z = x ∧
      ∀ g, (singularAction ρ g).f i z = z := by
  obtain ⟨z,rfl⟩ := Betti.Zone.toAll_surj x
  refine ⟨_,?_,reynolds_fixed _ (singularAction_mul ρ) z⟩
  have he : (Betti.Zone.toAll ℚ Y).comp (reynolds (singularAction ρ)) =
      (reynolds (ordinaryAction ρ)).comp (Betti.Zone.toAll ℚ Y) := by
    unfold reynolds
    rw [Cx.Hom.comp_rat_smul, Cx.Hom.smul_comp, Cx.Hom.comp_sum, Cx.Hom.sum_comp]
    rfl
  exact (congrArg (fun p => p.f i z) he).trans (reynolds_id _ hx)

end Action

variable {S : Scheme.{0}} {G : GroupoidScheme S}
    [IsSFT G.objects.hom] [IsSFT G.arrows.hom] {b : S.pt ℂ}
    {x : space G b} (A : SchemeChart G b x)
    {V : Set (space G b)} (hV : V ⊆ A.domain) (hst : Stable A V) {i : ℤ}

/-- Pullback to the chart of an invariant ambient cochain is fixed. -/
theorem pull_fixed {c : (cochains (space G b)).E i}
    (hc : c ∈ Sections.fixed (src G b) (tgt G b) i) (g : Isotropy G b x) :
    (ordinaryAction (action A hV hst) g).f i ((pull (incl V)).f i c) =
      (pull (incl V)).f i c := by
  rw [Sections.mem_fixed] at hc
  rw [ordinaryAction, ← pull_comp_apply, ← tgt_arrow, pull_comp_apply, ← hc,
    ← pull_comp_apply, src_arrow]

variable (G b V)

/-- Restriction of ordinary germs from the saturation to the chart. -/
def ordinaryMap :
    Sections.ordinary (src G b) (tgt G b) (saturation G b V) ⟶ₖ cochains V :=
  (Sections.supported _ _ _).desc
    ((pull (incl V)).comp (Sections.val (src G b) (tgt G b))) (by
      intro i y hy
      apply GermSum.ext
      intro z
      rw [Cx.Hom.comp_f, AddMonoidHom.comp_apply, eval_pull, map_zero]
      rw [(notMem_support _ _).mp (fun hz =>
        (Sections.mem_supported _ _ _ _).mp hy hz (mem_image_of_mem _ z.property)), map_zero])

theorem ordinaryMap_read (y : (Sections.fixed (src G b) (tgt G b)).cx.E i) :
    (ordinaryMap G b V).f i
      ((Sections.read _ _ (saturation G b V)).f i y) =
        (pull (incl V)).f i ((Sections.val _ _).f i y) := rfl

variable {G b V} [Etale (source G).hom]

theorem support_arrow {R Y : Type} [TopologicalSpace R] [TopologicalSpace Y]
    (s t : C(R,Y)) (hs : IsLocalHomeomorph s) {c : (cochains Y).E i}
    (hc : c ∈ Sections.fixed s t i) (r : R) (hu : s r ∈ support c) :
    t r ∈ support c := by
  have hm : r ∈ support ((pull s).f i c) := by
    rw [support_pull_eq s hs]
    exact hu
  rw [(Sections.mem_fixed _ _ _).mp hc] at hm
  exact support_pull t c hm

theorem support_orbit {c : (cochains (space G b)).E i}
    (hc : c ∈ Sections.fixed (src G b) (tgt G b) i) (u v : space G b)
    (he : orbit G b u = orbit G b v) (hu : u ∈ support c) : v ∈ support c := by
  obtain ⟨a,hsa,hta⟩ := (orbit_eq_iff G b).mp he
  rw [← hta]
  rw [← hsa] at hu
  exact support_arrow (src G b) (tgt G b) (isLocalHomeomorph_source G b) hc a hu

theorem ordinaryMap_injective (ho : IsOpen V) (i : ℤ) :
    Function.Injective ((ordinaryMap G b V).f i) := by
  rw [injective_iff_map_eq_zero]
  intro y
  obtain ⟨z,rfl⟩ := Sections.read_surjective _ _ _ i y
  rw [ordinaryMap_read, Sections.read_zero]
  intro h u hu
  obtain ⟨v,hv,e⟩ := hu
  apply (notMem_support _ _).mp
  intro hu'
  have hv' := support_orbit ((Sections.fixed _ _).val_mem z) u v e.symm hu'
  have hm : (⟨v,hv⟩ : V) ∈ support ((pull (incl V)).f i ((Sections.val _ _).f i z)) := by
    rw [support_pull_eq _ ho.isOpenEmbedding_subtypeVal.isLocalHomeomorph]
    exact hv'
  rw [h, support_zero] at hm
  exact hm

variable [UniversallyClosed (endpoints G).hom]

theorem extend_fixed (z : (cochains V).E i)
    (hz : ∀ g, (ordinaryAction (action A hV hst) g).f i z = z) :
    ∃ y : (Sections.fixed (src G b) (tgt G b)).cx.E i,
      (pull (incl V)).f i ((Sections.val _ _).f i y) = z := by
  obtain ⟨c,rfl,hc⟩ := strict_representative _ z hz
  obtain ⟨d,hd,hd'⟩ := extend_strict A hV hst c hc
  refine ⟨(Sections.fixed _ _).sub ((Betti.Zone.toAll ℚ _).f i d)
    ((Sections.mem_fixed _ _ _).mpr ?_),?_⟩
  · exact congrArg ((Betti.Zone.toAll ℚ _).f i) hd
  · exact congrArg ((Betti.Zone.toAll ℚ _).f i) hd'

theorem ordinaryMap_range (i : ℤ) (z : (cochains V).E i) :
    (∀ g, (ordinaryAction (action A hV hst) g).f i z = z) ↔
      ∃ y, (ordinaryMap G b V).f i y = z := by
  constructor
  · intro hz
    obtain ⟨y,hy⟩ := extend_fixed A hV hst z hz
    exact ⟨(Sections.read _ _ _).f i y,hy⟩
  · rintro ⟨y,rfl⟩
    obtain ⟨u,rfl⟩ := Sections.read_surjective _ _ _ i y
    exact pull_fixed A hV hst ((Sections.fixed _ _).val_mem u)

/-- Ordinary cohomology of the saturation is the invariant part of
ordinary cohomology on the chart. -/
def ordinaryEquiv (ho : IsOpen V) (i : ℤ) :
    (Sections.ordinary (src G b) (tgt G b) (saturation G b V)).H i ≃ₗ[ℚ]
      fixedOrdinary (action A hV hst) i :=
  fixedHEquiv _ (ordinaryAction_mul _) _ (ordinaryMap_injective ho)
    (ordinaryMap_range A hV hst) i

end StackMHS.Betti.GermSum.Slice
