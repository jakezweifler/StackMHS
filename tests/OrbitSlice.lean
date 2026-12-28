module

import StackMHS.Duality.OrbitSlice

open CategoryTheory AlgebraicGeometry Stacks.Groupoids Topology
open StackMHS.Betti StackMHS.Betti.OrbitSlice StackMHS.Descent.Groupoid
open scoped StackMHS.Betti.OrbitSlice

noncomputable section

variable (G : GroupoidScheme (Sp ℂ)) [IsSFT G.objects.hom] [IsSFT G.arrows.hom]
  [Etale (source G).hom] [UniversallyClosed (endpoints G).hom]

local notation "b" => Sp.pt (RingHom.id ℂ)

variable (x : (objects G).pt b)

example : Finite (Isotropy G b x) := inferInstance

example {O : Set ((objects G).pt b)} (hO : O ∈ 𝓝 x) :
    ∃ A : SchemeChart G b x, A.domain ⊆ O ∧
      FiniteCover (A.src ((source G).continuous_pt b)) ∧
      ∀ y : A.domain, Nat.card {r : A.arrows // A.src ((source G).continuous_pt b) r = y} =
        Nat.card (Isotropy G b x) := by
  obtain ⟨A, hA⟩ := exists_schemeChart G b x hO
  exact ⟨A, hA, finite_source G b x A, degree_source G b x A⟩

example (A : SchemeChart G b x) :
    Quotient A.actionSetoid ≃ₜ Set.range (localOrbit G b x A) :=
  orbitHomeo G b x A

example (A : SchemeChart G b x) (g h : Isotropy G b x) (y : A.domain) :
    multiply G b ⟨(A.branch g (A.action h y), A.branch h y),
      (A.source g _).trans (A.target h y).symm⟩ = A.branch (g*h) y :=
  A.comp g h y

#check exists_chart
#check exists_schemeChart
#check degree_source
#check finite_source
#check localOrbit_eq_iff
#check orbitHomeo
#print axioms finite_isotropy
#print axioms exists_bisections
#print axioms Bisections.exists_product_open
#print axioms Bisections.chart_of_products
#print axioms exists_chart
#print axioms Chart.arrowHomeo
#print axioms Chart.finiteCover
#print axioms Chart.card_fiber
#print axioms continuous_multiply
#print axioms range_isotropyArrow
#print axioms multiply_isotropyArrow
#print axioms finiteIsotropy
#print axioms exists_schemeChart
#print axioms degree_source
#print axioms proper_source
#print axioms finite_source
#print axioms localOrbit_mem_nhds
#print axioms localOrbit_eq_iff
#print axioms orbitHomeo
#print axioms orbitHomeo_mk
