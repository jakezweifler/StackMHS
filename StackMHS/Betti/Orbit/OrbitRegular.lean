/-
Adapted from earlier local work in jakezweifler/moduli-of-curves.
Moduli/Nonvanishing/Betti/Descent/OrbitRegular.lean,
Git blob 5ca8c1394501c7ede3cf3102709824d62ce4eb82.
-/
module

public import StackMHS.Betti.Orbit.Linearization
public import StackMHS.Betti.Orbit.Contraction
public import StackMHS.Duality.GermSliceAnalytic
public import StackMHS.Betti.Singular.Spaces

/-!
# Local contractibility of the coarse orbit space

At a point of a smooth étale groupoid with proper diagonal, take an
arbitrarily small finite-action chart, linearize at its center and
descend the radial contraction to an open neighborhood of the orbit.
-/

@[expose] public noncomputable section

open AlgebraicGeometry Stacks.Groupoids Set Topology Filter
open StackMHS.Descent.Groupoid StackMHS.Betti.OrbitSlice
open StackMHS.Betti.GermSum StackMHS.Betti.GermSum.Slice
open OAI.NumberTheory.Transcendence
open OAI.NumberTheory.Transcendence.Betti (Zone)
open TopologicalSpace

namespace StackMHS.OrbitComparison

set_option maxHeartbeats 800000
set_option maxRecDepth 3000
set_option backward.isDefEq.respectTransparency false

open OAI.NumberTheory.Transcendence.Analytic

/-- Linearization and contraction in any smooth analytic chart. -/
theorem analytic_quotient_neighborhood {X Y : Type}
    [TopologicalSpace X] [Plots X] [TopologicalSpace Y]
    {Γ : Type} [Group Γ] [Finite Γ] (ρ : Γ →* (X ≃ₜ X))
    (p : X → Y) (hc : Continuous p) (ho : IsOpenMap p)
    (rel : ∀ y z, p y = p z ↔ ∃ g, ρ g y = z)
    (x : X) (fix : ∀ g, ρ g x = x) (hol : ∀ g, HolIsoAt (ρ g) x)
    {n : ℕ} {u : X → Cn n} (hu : HolIsoAt u x) :
    ∃ V : Set Y, V ∈ 𝓝 (p x) ∧ V ⊆ range p ∧ ContractibleSpace V := by
  let _ := Fintype.ofFinite Γ
  obtain ⟨e,he,rfl⟩ := hu.exists_chart
  obtain ⟨f,hf,eF⟩ := (averaged_iso ρ x fix hol e he).exists_chart
  apply contract_image ρ p hc ho rel x fix f.toOpenPartialHomeomorph hf
  · change f x = 0
    rw [eF]
    exact averaged_center ρ x fix e
  · intro g
    refine ⟨(tangent ρ x e g).restrictScalars ℝ, fun y => ?_⟩
    change f (ρ g y) = tangent ρ x e g (f y)
    rw [eF]
    exact averaged_action ρ x fix hol e he g y

variable {S : Scheme.{0}} (G : Stacks.Groupoids.GroupoidScheme S)
    [IsSFT G.objects.hom] [IsSFT G.arrows.hom] (b : S.pt ℂ)
    [Etale (source G).hom] [UniversallyClosed (endpoints G).hom]
    [Smooth G.objects.hom]

theorem orbit_regular [MetrizableSpace (Orbit G b)] : Betti.BettiRegular (Orbit G b) := by
  apply Betti.BettiRegular.of_basis
  intro q W hW
  obtain ⟨x,rfl⟩ := (isQuotientMap_orbit G b).surjective q
  obtain ⟨A,hA⟩ := exists_schemeChart G b x
    ((isQuotientMap_orbit G b).continuous.continuousAt.preimage_mem_nhds hW)
  let y : A.domain := ⟨x,A.mem⟩
  have hh (g : Isotropy G b x) : HolIsoAt (A.action g) y := by
    have st : Stable A A.domain := fun k z _ => (A.action k z).property
    exact holIsoAt_action A (Subset.refl _) st A.isOpen g y
  obtain ⟨e,he⟩ := (G.objects.hom.smoothAt _).exists_anChart (x := x)
  have hi : HolIsoAt (e ∘ incl A.domain) y :=
    (e.holIsoAt he).comp (f := incl A.domain) (holIsoAt_incl A.isOpen y)
  obtain ⟨V,hV,sub,hc⟩ := analytic_quotient_neighborhood A.action
    (localOrbit G b x A) (continuous_localOrbit G b x A) (isOpenMap_localOrbit G b x A)
    (localOrbit_eq_iff G b x A) y A.fixed hh hi
  refine ⟨V,hV,sub.trans ?_,hc⟩
  rintro _ ⟨z,rfl⟩
  exact hA z.property

end StackMHS.OrbitComparison
