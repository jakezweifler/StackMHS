module

public import StackMHS.Hodge.Scheme
public import StackMHS.Descent.GroupoidMap
public import StackMHS.Descent.Equalizer

/-!
# Rational cohomology of the nerve of a scheme groupoid

Use the simplicial scheme constructed by AxiomMath/Stacks, restricted to
separated finite-type schemes by the Segal pullback argument. Equip its
stable cohomology with the geometric MHS. The object and arrow schemes
need not be smooth. In degree zero, classes are precisely the classes on
the object scheme with equal pullbacks along source and target.

This constructs cohomology of a presentation. Identifying two different
presentations of a given stack requires a descent comparison.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory Opposite OAI.NumberTheory.Transcendence
open OAI.NumberTheory.Transcendence.Betti
open Stacks.Groupoids
open StackMHS.Betti StackMHS.Descent.Groupoid StackMHS.Descent.SimplicialBetti
open scoped Simplicial

namespace StackMHS.GroupoidBetti

variable {K : Type} [Field K] (s : K →+* ℂ) (i : ℤ)
    (G : GroupoidScheme (Sp K)) [IsSFT G.objects.hom] [IsSFT G.arrows.hom]

/-- Betti cohomology of the groupoid nerve with its rational MHS. -/
abbrev structureOnNerve : MHS (HB (Sp.pt s) ℚ (Descent.Groupoid.nerve G) i) :=
  simplicialSchemeMHS s i (Descent.Groupoid.nerve G)

def cohomology : MHSCat.{0} := MHSCat.of (structureOnNerve s i G)

theorem weights :
    (structureOnNerve s i G).W (-1) = ⊥ ∧ (structureOnNerve s i G).W (2 * i) = ⊤ :=
  simplicialScheme_weights s i _

theorem degreeZero : structureOnNerve s 0 G = MHS.tateSpace _ 0 :=
  simplicial_zero_eq s _

def pullIso {X Y : SchFT K} (f : X ≅ Y) :
    cohom ℚ (Y.pt (Sp.pt s)) i ≃ₗ[ℚ] cohom ℚ (X.pt (Sp.pt s)) i :=
  LinearEquiv.ofLinearMap (pullH ℚ (f.hom.an (Sp.pt s)) i) (pullH ℚ (f.inv.an (Sp.pt s)) i)
    (by rw [← pullH_comp, ← SFT.comp_an, f.hom_inv_id, SFT.id_an, pullH_id])
    (by rw [← pullH_comp, ← SFT.comp_an, f.inv_hom_id, SFT.id_an, pullH_id])

/-- Invariant degree-zero classes on the scheme of objects. -/
def invariants : Submodule ℚ (cohom ℚ ((objects G).pt (Sp.pt s)) 0) :=
  LinearMap.ker (pullH ℚ ((source G).an (Sp.pt s)) 0 - pullH ℚ ((target G).an (Sp.pt s)) 0)

theorem mem_invariants (a : cohom ℚ ((objects G).pt (Sp.pt s)) 0) :
    a ∈ invariants s G ↔ pullH ℚ ((source G).an (Sp.pt s)) 0 a =
      pullH ℚ ((target G).an (Sp.pt s)) 0 a := by
  rw [invariants, LinearMap.mem_ker, LinearMap.sub_apply, sub_eq_zero]

theorem face_invariants :
    (invariants s G).map (pullIso s 0 (objectsIso G)).toLinearMap =
      faceEqualizer (SFT.anFunctor (Sp.pt s)) ℚ (Descent.Groupoid.nerve G) := by
  ext y
  obtain ⟨a, rfl⟩ := (pullIso s 0 (objectsIso G)).surjective y
  rw [Submodule.mem_map_equiv, LinearEquiv.symm_apply_apply, mem_invariants]
  erw [mem_faceEqualizer (SFT.anFunctor (Sp.pt s)) ℚ (Descent.Groupoid.nerve G)]
  rw [← (pullIso s 0 (arrowsIso G)).injective.eq_iff]
  change pullH ℚ ((arrowsIso G).hom.an (Sp.pt s)) 0
      (pullH ℚ ((source G).an (Sp.pt s)) 0 a) =
    pullH ℚ ((arrowsIso G).hom.an (Sp.pt s)) 0
      (pullH ℚ ((target G).an (Sp.pt s)) 0 a) ↔
    pullH ℚ (((Descent.Groupoid.nerve G).δ 0).an (Sp.pt s)) 0
      (pullH ℚ ((objectsIso G).hom.an (Sp.pt s)) 0 a) =
    pullH ℚ (((Descent.Groupoid.nerve G).δ 1).an (Sp.pt s)) 0
      (pullH ℚ ((objectsIso G).hom.an (Sp.pt s)) 0 a)
  simp only [← pullH_comp_apply, ← SFT.comp_an, delta_source, delta_target]

/-- Follow an equivalence into a subspace by a change of ambient space. -/
def liftEquiv {A B T : Type} [AddCommGroup A] [AddCommGroup B] [AddCommGroup T]
    [Module ℚ A] [Module ℚ B] [Module ℚ T] (f : A ≃ₗ[ℚ] B)
    (p : Submodule ℚ A) (q : Submodule ℚ B) (h : p.map f.toLinearMap = q)
    (a : T ≃ₗ[ℚ] q) : T ≃ₗ[ℚ] p :=
  a.trans (f.ofSubmodules p q h).symm

/-- Restriction is an equivalence onto the invariant subspace. -/
def zeroEquiv : HB (Sp.pt s) ℚ (Descent.Groupoid.nerve G) 0 ≃ₗ[ℚ] invariants s G :=
  liftEquiv (pullIso s 0 (objectsIso G)) (invariants s G)
    (faceEqualizer (SFT.anFunctor (Sp.pt s)) ℚ (Descent.Groupoid.nerve G))
    (face_invariants s G) (equalizerEquiv (SFT.anFunctor (Sp.pt s)) ℚ (Descent.Groupoid.nerve G))

instance finiteInvariants : FiniteDimensional ℚ (invariants s G) :=
  Module.Finite.equiv (zeroEquiv s G)

theorem zeroEquiv_structure :
    (structureOnNerve s 0 G).transport (zeroEquiv s G) = MHS.tateSpace _ 0 := by
  rw [degreeZero]
  exact MHS.transport_eq_of_hom _ _ (MHS.tateMap 0 (zeroEquiv s G).toLinearMap) rfl

/-- The calculation in mixed Hodge structures. -/
def zeroIso : cohomology s 0 G ≅ MHSCat.of (MHS.tateSpace (invariants s G) 0) :=
  MHS.transportIso (structureOnNerve s 0 G) (zeroEquiv s G) ≪≫
    eqToIso (congrArg MHSCat.of (zeroEquiv_structure s G))

section Functoriality

variable {G} {H L : GroupoidScheme (Sp K)}
    [IsSFT H.objects.hom] [IsSFT H.arrows.hom] [IsSFT L.objects.hom] [IsSFT L.arrows.hom]

/-- Pullback on cohomology of presentations. -/
def pull (f : GroupoidScheme.Hom G H) : cohomology s i H ⟶ cohomology s i G :=
  (simplicialCohomology s i).map (nerveMap f).op

theorem pull_linear (f : GroupoidScheme.Hom G H) :
    (MHSCat.hom (pull s i f)).toLinearMap = pullB (Sp.pt s) ℚ i (nerveMap f) := rfl

theorem pull_id (u : GroupoidScheme.Hom G G)
    (ho : u.mapObjects = 𝟙 G.objects) (ha : u.mapArrows = 𝟙 G.arrows) :
    pull s i u = 𝟙 _ := by
  unfold pull
  rw [nerveMap_id u ho ha]
  exact (simplicialCohomology s i).map_id _

theorem pull_comp (f : GroupoidScheme.Hom G H) (g : GroupoidScheme.Hom H L)
    (u : GroupoidScheme.Hom G L) (ho : u.mapObjects = f.mapObjects ≫ g.mapObjects)
    (ha : u.mapArrows = f.mapArrows ≫ g.mapArrows) :
    pull s i u = pull s i g ≫ pull s i f := by
  unfold pull
  rw [nerveMap_comp f g u ho ha]
  exact (simplicialCohomology s i).map_comp (nerveMap g).op (nerveMap f).op

end Functoriality
end StackMHS.GroupoidBetti
