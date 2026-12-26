module

public import StackMHS.Weights.ProjectiveSimplicialPure
public import StackMHS.Geometry.GroupoidLevels
public import StackMHS.Hodge.GroupoidTop

/-!
# The highest grade on a proper scheme groupoid

Suppose the objects are proper and the source is proper. Weights in degree n
are bounded above by n, and the nth grade is the source–target
equalizer on nth grades. For pure object cohomology, in particular
for smooth projective objects, this is the equalizer on the ungraded
groups. No smoothness is needed on the arrows. These statements apply
to finite étale source maps. They concern the nerve of the presentation.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open Stacks.Groupoids StackMHS.Betti StackMHS.Descent.Groupoid
open StackMHS.Weights.SimplicialTower
open scoped Simplicial StackMHS.Betti

namespace StackMHS.Descent.Groupoid

variable {S : Scheme.{0}} (G : GroupoidScheme S) [IsSFT G.objects.hom] [IsSFT G.arrows.hom]

theorem level_proper [IsProper (objects G).π] [IsProper (source G).hom] (n : ℕ) :
    IsProper ((nerve G) _⦋n⦌).π :=
  level_property G (@IsProper) (by intros; infer_instance) inferInstance inferInstance n

end StackMHS.Descent.Groupoid

namespace StackMHS.GroupoidBetti

open MHSCat

variable {K : Type} [Field K] (s : K →+* ℂ)
    (G : GroupoidScheme (Sp K)) [IsSFT G.objects.hom] [IsSFT G.arrows.hom] (n : ℕ)

/-- Restriction from the nerve to the scheme of objects. -/
abbrev objectRestriction : cohomology s n G ⟶ (schemeCohomology s n).obj (op (objects G)) :=
  vertexRestriction s (Descent.Groupoid.nerve G) n ≫ (schemeCohomology s n).map (objectsIso G).inv.op

theorem grWeight_objectRestriction (w : ℤ) :
    (grWeight w).map (objectRestriction s G n) =
      gradedEdge s (Descent.Groupoid.nerve G) n w ≫
        (compareObj (Functor.isoWhiskerRight (singleNatIso s n) (grWeight w))
          (objectsIso G)).hom := by
  unfold objectRestriction
  erw [Functor.map_comp, grWeight_vertexRestriction, Category.assoc]

section Naturality

variable {G} {H : GroupoidScheme (Sp K)} [IsSFT H.objects.hom] [IsSFT H.arrows.hom]
    (f : GroupoidScheme.Hom G H)

@[reassoc]
theorem objectRestriction_natural :
    pull s n f ≫ objectRestriction s G n =
      objectRestriction s H n ≫ (schemeCohomology s n).map (mapOver f.mapObjects).op := by
  have e : (objectsIso G).inv ≫ (nerveMap f).app (op ⦋0⦌) =
      mapOver f.mapObjects ≫ (objectsIso H).inv := by
    rw [← cancel_mono (objectsIso H).hom, Category.assoc, nerveMap_objects,
      Iso.inv_hom_id_assoc, Category.assoc, Iso.inv_hom_id, Category.comp_id]
  have k : (schemeCohomology s n).map ((nerveMap f).app (op ⦋0⦌)).op ≫
      (schemeCohomology s n).map (objectsIso G).inv.op =
        (schemeCohomology s n).map (objectsIso H).inv.op ≫ (schemeCohomology s n).map (mapOver f.mapObjects).op :=
    (singularPull_comp s n _ _).symm.trans ((congrArg (singularPull s n) e).trans
      (singularPull_comp s n _ _))
  unfold objectRestriction
  erw [← Category.assoc, show pull s n f = ofHom (simplicialPull s n (nerveMap f)) from rfl,
    vertexRestriction_natural, Category.assoc, k, Category.assoc]

end Naturality

variable [IsProper (objects G).π] [IsProper (source G).hom]

theorem proper_upper (i : ℤ) : (structureOnNerve s i G).W i = ⊤ :=
  Weights.SimplicialTower.proper_upper s (Descent.Groupoid.nerve G) (level_proper G) i

/-- The equalizer on singular grades of objects and arrows. -/
def properTopIso : (grWeight n).obj (cohomology s n G) ≅ invariantGrade s G n n :=
  properTopGrWeightIso s (Descent.Groupoid.nerve G) (level_proper G) n ≪≫
    HasLimit.isoOfNatIso (compareFaces s G n n)

@[reassoc]
theorem properTopIso_ι :
    (properTopIso s G n).hom ≫ equalizer.ι (sourcePull s G n n) (targetPull s G n n) =
      (grWeight n).map (objectRestriction s G n) := by
  have h := HasLimit.isoOfNatIso_hom_π (compareFaces s G n n) WalkingParallelPair.zero
  unfold properTopIso
  erw [Iso.trans_hom, Category.assoc, grWeight_objectRestriction]
  refine (congrArg ((properTopGrWeightIso s (Descent.Groupoid.nerve G) (level_proper G) n).hom ≫ ·)
    h).trans ?_
  exact properTopGrWeightIso_hom_ι_assoc s (Descent.Groupoid.nerve G) (level_proper G) n _

theorem objectRestriction_top_mono : Mono ((grWeight n).map (objectRestriction s G n)) := by
  rw [← properTopIso_ι]
  infer_instance

/-- Invariants in all degrees as an equalizer of actual pullbacks. -/
abbrev invariantObject := equalizer ((schemeCohomology s n).map (source G).op)
  ((schemeCohomology s n).map (target G).op)

variable (hp : ((schemeCohomology s n).obj (op (objects G))).str.IsPure n)

/-- Only the object cohomology needs to be pure. -/
def properPureIso : (grWeight n).obj (cohomology s n G) ≅ invariantObject s G n :=
  properTopIso s G n ≪≫ pureEqualizerIso _ _ hp

@[reassoc]
theorem properPureIso_ι :
    projectGrade (T := cohomology s n G) (proper_upper s G n) ≫ (properPureIso s G n hp).hom ≫
      equalizer.ι _ _ = objectRestriction s G n := by
  erw [properPureIso, Iso.trans_hom, Category.assoc, pureEqualizerIso_ι,
    ← Category.assoc (properTopIso s G n).hom, properTopIso_ι]
  exact projectTopWeight_factor _ _ hp

include hp in
theorem objectRestriction_ker :
    LinearMap.ker (hom (objectRestriction s G n)).toLinearMap =
      (structureOnNerve s n G).W (n - 1 : ℤ) :=
  MHS.Hom.ker_eq_weight_of_top_injective _ _ (proper_upper s G n)
    (hp.below _ (by omega)) ((MHSCat.mono_iff_injective _).mp (objectRestriction_top_mono s G n))

include hp in
theorem objectRestriction_exact :
    Function.Exact (hom (objectRestriction s G n)).toLinearMap
      ((hom ((schemeCohomology s n).map (source G).op)).toLinearMap -
        (hom ((schemeCohomology s n).map (target G).op)).toLinearMap) :=
  exact_of_top_equalizer ((schemeCohomology s n).map (source G).op)
    ((schemeCohomology s n).map (target G).op) (objectRestriction s G n)
    (proper_upper s G n) hp (properTopIso s G n) (properTopIso_ι s G n)

end StackMHS.GroupoidBetti
