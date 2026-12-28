import StackMHS.Duality.GermDetect

open CategoryTheory AlgebraicGeometry Stacks.Groupoids Set
open StackMHS.Descent StackMHS.Descent.Groupoid
open StackMHS.Betti.GermSum StackMHS.Betti.GermSum.Slice
open StackMHS.Betti.GermSum.Detect
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Analytic

#check @local_contribution
#check @common_neighborhood
#check @orbit_point
#check @point_test
#check @injective_top

#print axioms local_contribution
#print axioms sum_contributions
#print axioms common_neighborhood
#print axioms pull_common
#print axioms chart_point
#print axioms orbit_point
#print axioms degreeZero_joined
#print axioms degreeZero_near
#print axioms act_scalar
#print axioms read_zero
#print axioms orbitFiber_nonempty
#print axioms support_test
#print axioms point_test
#print axioms injective_test
#print axioms injective_top

local notation "b" => Sp.pt (RingHom.id ℂ)

variable {G : GroupoidScheme (Sp ℂ)} [IsSFT G.objects.hom] [IsSFT G.arrows.hom]
    [Etale (source G).hom] [IsProper (endpoints G).hom] [Smooth (objects G).π]
    [CompactSpace (Orbit G b)] {d : ℕ} (hd : ∀ x, (objects G).π.rdim x = d)
    {U : Set (space G b)} (o : IsOpen U) (s : Sections.Saturated (src G b) (tgt G b) U)
    {Y B W P : SchFT ℂ} {i : B ⟶ Y} {j : W ⟶ Y} (A : SFT.PDPair i j d)
    (p : P ⟶ Y) (q : P ⟶ objects G) [Etale p.hom] [Surjective p.hom] [Etale q.hom]
    (e : p.an b ⁻¹' range (j.an b) = q.an b ⁻¹' U)
    (hfin : ∀ x ∈ U, (orbitFiber (p.an b) (q.an b) x).Finite)
    (hne : ∀ x ∈ U, (orbitFiber (p.an b) (q.an b) x).Nonempty)
    (sp : Sections.compacts (src G b) (tgt G b) U ⟶ₖ (vanishing (range (i.an b))).cx)
    (hsp : ∀ n c, (pull (p.an b)).f n ((vanishing (range (i.an b))).ι.f n (sp.f n c)) =
      (pull (q.an b)).f n ((Sections.forget _ _ _).f n c))
    [Module.Finite ℚ ((Sections.compacts (src G b) (tgt G b) U).H (2*d))]

set_option maxHeartbeats 600000 in
include hd o s A e hfin hne hsp in
/-- In the everywhere étale case one may use the entire open as the test locus. -/
example (hker : ∀ a z, sp.H (2*d) z = 0 →
    sp.H (2*d) ((Sections.cup _ _ _).H (zero_add _) a z) = 0) :
    Function.Injective (sp.H (2*d)) := by
  have := A.openImm
  exact injective_top (G := G) («b» := b) (U := U) (A.compactPair b) (fun _ => j.hom.holIsoAt_an j.over _) hd o s
    (p.an b) (q.an b) (fun _ => p.hom.holIsoAt_an p.over _)
    (SchemeDescent.an_surjective b p) e U subset_closure
    (fun x _ hx => hfin x hx) (fun x _ hx => hne x hx)
    (fun _ _ _ _ _ => q.hom.holIsoAt_an q.over _) sp hsp hker
