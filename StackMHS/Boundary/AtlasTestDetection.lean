module

public import StackMHS.Duality.GermSchemePairing
public import StackMHS.Duality.GermDetect
public import StackMHS.Boundary.AtlasGermDuality
public import StackMHS.Descent.Scheme

/-!
# Detecting top relative cohomology on a proper scheme

Use a generically étale map presented on an étale cover of a proper
scheme. Point classes detect its pullback on top supported cohomology.
Compatibility with the relative product supplies the required stability
of the kernel under degree-zero classes.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory Function Set
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Betti
open OAI.NumberTheory.Transcendence.Analytic
open StackMHS.Descent.Groupoid StackMHS.Betti StackMHS.Betti.GermSum
open scoped TensorProduct

namespace StackMHS.Boundary.NCAtlas

local notation "s" => RingHom.id ℂ
local notation "b" => Sp.pt s

variable (A : NCAtlas (Sp ℂ)) [IsSFT A.groupoid.objects.hom] [IsSFT A.groupoid.arrows.hom]
    [Smooth A.groupoid.objects.hom] [IsProper (endpoints A.groupoid).hom]
    [CompactSpace (Orbit A.groupoid b)] {d : ℕ} (hd : ∀ x, A.groupoid.objects.hom.rdim x = d)
    {V Y D W : SchFT ℂ} {f : D ⟶ Y} {j : W ⟶ Y} (P : SFT.PDPair f j d)
    (p : V ⟶ Y) [Etale p.hom] [AlgebraicGeometry.Surjective p.hom]
    (q : V ⟶ objects A.groupoid)
    (e : ∀ v, p.an b v ∈ range (j.an b) ↔ q.an b v ∈ A.germOpen)
    (T : Set ((objects A.groupoid).pt b)) (hT : Dense T)
    (hfin : ∀ x ∈ T, (Detect.orbitFiber (p.an b) (q.an b) x).Finite)
    (hne : ∀ x ∈ T, (Detect.orbitFiber (p.an b) (q.an b) x).Nonempty)
    (hq : ∀ x ∈ T, ∀ v, orbit A.groupoid b (q.an b v) = orbit A.groupoid b x →
      HolIsoAt (q.an b) v)
    (r : ∀ m, MHS.Hom (A.stackRelative m).str (relativeMHS s m f))
    (u : ∀ i, MHS.Hom (A.ordinary i).str (schemeMHS s i W))
    (sp : Sections.compacts (Slice.src A.groupoid b) (Slice.tgt A.groupoid b) A.germOpen ⟶ₖ
      (vanishing (range (f.an b))).cx)
    (hsp : ∀ n c, (pull (p.an b)).f n ((vanishing _).ι.f n (sp.f n c)) =
      (pull (q.an b)).f n ((Sections.forget _ _ _).f n c))
    (hr : ∀ n z, r n (A.objSupportedEquiv n z) =
      (Zone.relEquiv (f.an b)).symm ((toRelative (f.an b)).H n (sp.H n z)))
    (comm : ∀ {i m n : ℤ} (g : i+m=n) x y,
      r n (A.germCup g x y) = supportCup (f.an b) (j.an b) g (u i x) (r m y))

include hd P e hT hfin hne hq hsp hr comm in
theorem test_top_injective : Injective (r (2*d)).toLinearMap := by
  have := P.openImm
  have := P.closed
  have := Module.Finite.equiv (A.objSupportedEquiv (2*d)).symm
  have R := P.compactPair b
  have hv := (toRelative_qiso (f.an b) (P.closed_an b) R.regular R.regular_bd (2*d)).1
  have H := Detect.injective_top R (fun w => j.hom.holIsoAt_an j.over w) hd
    A.isOpen_germOpen A.saturated_germOpen (p.an b) (q.an b)
    (fun v => p.hom.holIsoAt_an p.over v) (Descent.SchemeDescent.an_surjective b p)
    (Set.ext e) T (fun x _ => hT x)
    (fun x hx _ => hfin x hx) (fun x hx _ => hne x hx) (fun x hx _ => hq x hx) sp hsp
  have hs : Injective (sp.H (2*d)) := by
    apply H
    intro a z hz
    apply hv
    apply (Zone.relEquiv (f.an b)).symm.injective
    rw [map_zero, map_zero, ← hr, ← objEquiv_cup, comm, hr, hz, map_zero, map_zero, map_zero]
  intro x y h
  obtain ⟨x,rfl⟩ := (A.objSupportedEquiv (2*d)).surjective x
  obtain ⟨y,rfl⟩ := (A.objSupportedEquiv (2*d)).surjective y
  rw [hr,hr] at h
  exact congrArg _ (hs (hv ((Zone.relEquiv (f.an b)).symm.injective h)))

include hd P e hT hfin hne hq hsp hr comm in
theorem test_pairing {i m : ℤ} (g : i + m = 2 * (d : ℤ)) :
    ∃ t : MHS.Hom ((A.ordinary i).str.tensor (A.stackRelative m).str) (MHS.tate (-(d : ℤ))),
      ∀ x y, t (x ⊗ₜ[ℚ] y) = A.germPairing hd g x y :=
  exists_test_pairing (H := A.ordinary i) (K := A.stackRelative m) P g (r (2*d)).toLinearMap
    (A.test_top_injective hd P p q e T hT hfin hne hq r u sp hsp hr comm)
    (A.germIntegral hd) (u i) (r m) (A.germCup g) (comm g)

end StackMHS.Boundary.NCAtlas
