module

public import StackMHS.Betti.FiniteTransferNerve
public import StackMHS.Weights.FiniteTransferMHS
public import StackMHS.Weights.ProjectiveNerve

/-!
# Cohomology of a groupoid with proper étale source

The entire mixed Hodge structure on the actual Stacks groupoid nerve
is the equalizer of the source and target pullbacks. The comparison
is restriction to the objects and is natural for morphisms of groupoids.
In particular, purity of the object scheme in a given degree implies
purity of the nerve in that degree.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open Stacks.Groupoids StackMHS.Betti StackMHS.Descent.Groupoid
open StackMHS.Weights.SimplicialTower StackMHS.Weights.FiniteTransfer
open scoped Simplicial StackMHS.Betti

namespace StackMHS.GroupoidBetti

variable {K : Type} [Field K] (s : K →+* ℂ)
    (G : GroupoidScheme (Sp K)) [IsSFT G.objects.hom] [IsSFT G.arrows.hom] (n : ℕ)

/-- Match the actual face pullbacks with those along source and target. -/
def compareSingularFaces :
    parallelPair (facePull s (Descent.Groupoid.nerve G) n 0)
      (facePull s (Descent.Groupoid.nerve G) n 1) ≅
        parallelPair ((schemeCohomology s n).map (source G).op)
          ((schemeCohomology s n).map (target G).op) :=
  let e := Iso.refl (schemeCohomology s n)
  parallelPairIso _ _ _ _ (compareObj e (objectsIso G)) (compareObj e (arrowsIso G))
    (compareObj_natural e _ _ _ _ (delta_source G))
    (compareObj_natural e _ _ _ _ (delta_target G))

variable [IsProper (source G).hom] [Etale (source G).hom]

/-- Invariants of a groupoid with proper étale source compute its
ungraded cohomology in mixed Hodge structures. -/
def finiteEtaleIso : cohomology s n G ≅ invariantObject s G n :=
  matchingIso s n (cartesian_nerve G) ≪≫ HasLimit.isoOfNatIso (compareSingularFaces s G n)

@[reassoc]
theorem finiteEtaleIso_ι :
    (finiteEtaleIso s G n).hom ≫ equalizer.ι _ _ = objectRestriction s G n := by
  have h := HasLimit.isoOfNatIso_hom_π (compareSingularFaces s G n) WalkingParallelPair.zero
  unfold finiteEtaleIso
  erw [Iso.trans_hom, Category.assoc]
  refine (congrArg ((matchingIso s n (cartesian_nerve G)).hom ≫ ·) h).trans ?_
  change _ ≫ equalizer.ι _ _ ≫ 𝟙 _ ≫ (schemeCohomology s n).map (objectsIso G).inv.op = _
  rw [Category.id_comp]
  exact matchingIso_ι_assoc s n (cartesian_nerve G) ((schemeCohomology s n).map (objectsIso G).inv.op)

theorem finiteEtale_mono : Mono (objectRestriction s G n) := by
  rw [← finiteEtaleIso_ι]
  infer_instance

/-- Any pure degree at the vertices remains pure in the nerve. -/
theorem finiteEtale_pure {w : ℤ}
    (hp : ((schemeCohomology s n).obj (op (objects G))).str.IsPure w) :
    (structureOnNerve s n G).IsPure w := by
  have := finiteEtale_mono s G n
  exact MHSCat.isPure_of_mono (objectRestriction s G n) hp

theorem finiteEtale_smooth_projective [Smooth (objects G).π] [IsProjective (objects G).π] :
    (structureOnNerve s n G).IsPure n :=
  finiteEtale_pure s G n (scheme_pure s n (objects G))

section Naturality

variable {G} {H : GroupoidScheme (Sp K)} [IsSFT H.objects.hom] [IsSFT H.arrows.hom]
    [IsProper (source H).hom] [Etale (source H).hom] (f : GroupoidScheme.Hom G H)

/-- Pullback on invariants by a morphism of groupoids. -/
def finiteEtalePull : invariantObject s H n ⟶ invariantObject s G n :=
  (finiteEtaleIso s H n).inv ≫ pull s n f ≫ (finiteEtaleIso s G n).hom

@[reassoc]
theorem finiteEtalePull_ι : finiteEtalePull s n f ≫ equalizer.ι _ _ =
    equalizer.ι _ _ ≫ (schemeCohomology s n).map (mapOver f.mapObjects).op := by
  rw [finiteEtalePull, Category.assoc, Category.assoc, finiteEtaleIso_ι,
    objectRestriction_natural, ← finiteEtaleIso_ι, Category.assoc, Iso.inv_hom_id_assoc]

@[reassoc]
theorem finiteEtaleIso_natural :
    pull s n f ≫ (finiteEtaleIso s G n).hom =
      (finiteEtaleIso s H n).hom ≫ finiteEtalePull s n f := by
  rw [finiteEtalePull, Iso.hom_inv_id_assoc]

end Naturality

end StackMHS.GroupoidBetti
