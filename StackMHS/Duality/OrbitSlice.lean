module

public import StackMHS.Duality.OrbitSliceComposition
public import StackMHS.Duality.OrbitSliceCover
public import Mathlib.Topology.Maps.Strict.Basic
public import Mathlib.Topology.Algebra.ConstMulAction
public import Mathlib.GroupTheory.GroupAction.Defs

/-!
# Analytic local quotient charts for separated étale groupoids

For every complex point of the object scheme, the full restriction to
some arbitrarily small open neighborhood is the action groupoid of the
actual finite automorphism group at that point. The quotient is an open
neighborhood in the orbit space. Only the joint endpoint map is required
to be proper, so this applies to nonproper charts.

The neighborhood is invariant under the local bisections. Saturation for
the *original* groupoid is generally larger.
-/

@[expose] public noncomputable section

open AlgebraicGeometry Stacks.Groupoids CategoryTheory Set Topology
open StackMHS.Descent.Groupoid

namespace StackMHS.Betti.OrbitSlice

/-- The ordinary orbit relation of the action by local bisections. -/
def Chart.actionSetoid {X R Γ : Type*} [TopologicalSpace X] [TopologicalSpace R] [Group Γ]
    {s t : R → X} {x : X} {j : Γ → R} {m : Pairs s t → R} (A : Chart s t x j m) :
    Setoid A.domain :=
  letI := MulAction.compHom A.domain A.action
  MulAction.orbitRel Γ A.domain

variable {S : Scheme.{0}} (G : GroupoidScheme S)
  [IsSFT G.objects.hom] [IsSFT G.arrows.hom] (b : S.pt ℂ)
  (x : (objects G).pt b)

/-- A chart in the actual analytic groupoid, with its actual composition
law and all the automorphisms of x. -/
abbrev SchemeChart := Chart ((source G).pt (s := b)) ((target G).pt (s := b)) x
  (isotropyArrow G b x) (multiply G b)

section

variable [Etale (source G).hom] [UniversallyClosed (endpoints G).hom]

scoped instance finiteIsotropy : Finite (Isotropy G b x) :=
  finite_labels (isLocalHomeomorph_source G b) (isProperMap_endpoints G b)
    (isotropyArrow_injective G b x) (range_isotropyArrow G b x)

/-- Every neighborhood of the point contains a finite action chart. -/
theorem exists_schemeChart {O : Set ((objects G).pt b)} (hO : O ∈ 𝓝 x) :
    ∃ A : SchemeChart G b x, A.domain ⊆ O :=
  exists_chart (isLocalHomeomorph_source G b) (isLocalHomeomorph_target G b)
    (isProperMap_endpoints G b) (isotropyArrow_injective G b x)
    (range_isotropyArrow G b x) (continuous_multiply G b) (source_multiply G b)
    (target_multiply G b) (multiply_isotropyArrow G b x) hO

/-- The restricted source is a finite covering for the transfer construction. -/
theorem finite_source (A : SchemeChart G b x) :
    FiniteCover (A.src ((source G).continuous_pt b)) :=
  A.finiteCover (isLocalHomeomorph_source G b) ((target G).continuous_pt b)

theorem proper_source (A : SchemeChart G b x) :
    IsProperMap (A.src ((source G).continuous_pt b)) :=
  A.proper_src _

end

variable (A : SchemeChart G b x)

/-- The number of arrows in each restricted source fibre is the order
of the automorphism group at the center. -/
theorem degree_source (y : A.domain) :
    Nat.card {r : A.arrows // A.src ((source G).continuous_pt b) r = y} =
      Nat.card (Isotropy G b x) :=
  A.card_fiber _ y

/-- The restriction of the original orbit projection to the chart. -/
def localOrbit : A.domain → Orbit G b := fun y => orbit G b y.val

theorem continuous_localOrbit : Continuous (localOrbit G b x A) :=
  (isQuotientMap_orbit G b).continuous.comp continuous_subtypeVal

theorem isOpenMap_localOrbit [Etale (source G).hom] : IsOpenMap (localOrbit G b x A) :=
  (isOpenQuotientMap_orbit G b).isOpenMap.comp A.isOpen.isOpenMap_subtypeVal

theorem localOrbit_mem_nhds [Etale (source G).hom] :
    range (localOrbit G b x A) ∈ 𝓝 (orbit G b x) :=
  (isOpenMap_localOrbit G b x A).isOpen_range.mem_nhds ⟨⟨x, A.mem⟩, rfl⟩

/-- All arrows between points of the chart are included, so the finite
action induces exactly the original orbit relation on this open. -/
theorem localOrbit_eq_iff (y z : A.domain) :
    localOrbit G b x A y = localOrbit G b x A z ↔
      ∃ g : Isotropy G b x, A.action g y = z := by
  rw [localOrbit, localOrbit, orbit_eq_iff]
  constructor
  · rintro ⟨r, hs, ht⟩
    obtain ⟨g, ⟨u, rfl⟩, _⟩ := A.enumerate r (hs.symm ▸ y.property) (ht.symm ▸ z.property)
    have e : u = y := Subtype.ext ((A.source g u).symm.trans hs)
    subst u
    exact ⟨g, Subtype.ext ((A.target g y).symm.trans ht)⟩
  · rintro ⟨g, rfl⟩
    exact ⟨A.branch g y, A.source g y, A.target g y⟩

/-- The quotient by this finite action is homeomorphic to an open
neighborhood of the orbit of x. -/
def orbitHomeo [Etale (source G).hom] :
    Quotient A.actionSetoid ≃ₜ range (localOrbit G b x A) :=
  (Homeomorph.Quotient.congrRight (r := A.actionSetoid)
    (r' := Setoid.ker (localOrbit G b x A))
    (fun y z => (localOrbit_eq_iff G b x A z y).symm.trans eq_comm)).trans
    (Homeomorph.quotientKerEquivRange
      ((isOpenMap_localOrbit G b x A).isStrictMap (continuous_localOrbit G b x A)))

@[simp] theorem orbitHomeo_mk [Etale (source G).hom] (y : A.domain) :
    (orbitHomeo G b x A (Quotient.mk _ y)).val = orbit G b y.val := rfl

end StackMHS.Betti.OrbitSlice
