module

public import StackMHS.Boundary.AtlasGermNaturalityCochains
public import StackMHS.Hodge.Scheme

/-!
# Pullback on the Hodge structures of a test pair

The inverse of Čech descent is applied after the simplicial Hodge map.
This gives the actual underlying rational pullback defined with germs,
including the cup product in relative singular cohomology.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry Stacks.Groupoids Set
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Betti
open StackMHS.Betti StackMHS.Betti.GermSum StackMHS.Betti.GermSum.Naturality
open StackMHS.Descent.Groupoid
open scoped Simplicial

namespace StackMHS.Boundary.NCAtlas.GermTest

local notation "s" => RingHom.id ℂ
local notation "b" => Sp.pt s

variable {V Y B W : SchFT ℂ} (p : V ⟶ Y) [Etale p.hom] [Surjective p.hom]
    (A : NCAtlas (Sp ℂ)) [IsSFT A.groupoid.objects.hom] [IsSFT A.groupoid.arrows.hom]
    (a : GroupoidScheme.Hom (Cech.G p) A.groupoid)
    (i : B ⟶ Y) (j : W ⟶ Y) (h : SFT.TruePair i j)
    (f : Cech.R (cover p j) ⟶ A.interiorNerve) (u : pair p i ⟶ A.pair)
    (hf : f ≫ A.interiorImmersion = sub p j ≫ nerveMap a)
    (hu : u.right = nerveMap a)

attribute [local instance] cover_etale cover_surjective

def ordinaryH (n : ℤ) : MHS.Hom (A.ordinary n).str (schemeMHS s n W) :=
  MHSCat.hom (Cech.ordinaryMHS s (cover p j) f n)

def relativeH (n : ℤ) : MHS.Hom (A.stackRelative n).str (relativeMHS s n i) :=
  MHSCat.hom ((A.relativeIso n).inv ≫
    Cech.relativeMHSMap s p (cover p i) (pullback.fst p i) i pullback.condition.symm u n)

variable [UniversallyClosed (endpoints A.groupoid).hom] [CompactSpace (Orbit A.groupoid b)]

theorem ordinaryH_apply (n : ℤ) (x : A.germOrdinary.H n) :
    ordinaryH p A j f n (A.germOrdinaryEquiv n x) =
      Zone.allEquiv.symm ((ordinary p A j f).H n x) := by
  have e := Cech.ordinaryMHS_apply s (cover p j) f n
    ((openRestriction b A.interiorImmersion).H n x)
  unfold ordinary
  erw [Cx.Hom.comp_H, AddMonoidHom.comp_apply]
  exact e

theorem relativeH_apply (n : ℤ) (x : A.germSupported.H n) :
    relativeH p A i u n (A.germSupportedEquiv n x) =
      (Zone.relEquiv (i.an b)).symm ((toRelative _).H n ((supported p A i u).H n x)) := by
  let z := (toRelativeRows b A.pair A.germ_openPart).H n x
  let y := toPair s A.pair n z
  let r := Cech.relativeMHSMap s p (cover p i) (pullback.fst p i) i pullback.condition.symm u n
  have e : MHSCat.hom (A.relativeIso n).inv (MHSCat.hom (A.relativeIso n).hom y) = y :=
    DFunLike.congr_fun (congrArg (fun v => (MHSCat.hom v).toLinearMap) (A.relativeIso n).hom_inv_id) y
  change MHSCat.hom r (MHSCat.hom (A.relativeIso n).inv (MHSCat.hom (A.relativeIso n).hom y)) = _
  erw [e, supported, Cx.Hom.comp_H _ (toRelativeRows b A.pair A.germ_openPart),
    AddMonoidHom.comp_apply]
  exact Cech.relativeMHSMap_apply s p (cover p i) (pullback.fst p i) i
    pullback.condition.symm u n z

include h hf hu in
theorem cup_pull {l m n : ℤ} (e : l+m=n) (x : A.ordinary l) (y : A.stackRelative m) :
    relativeH p A i u n (A.germCup e x y) =
      supportCup (i.an b) (j.an b) e (ordinaryH p A j f l x) (relativeH p A i u m y) := by
  obtain ⟨x,rfl⟩ := (A.germOrdinaryEquiv l).surjective x
  obtain ⟨y,rfl⟩ := (A.germSupportedEquiv m).surjective y
  rw [A.germCup_apply, relativeH_apply, ordinaryH_apply, relativeH_apply]
  exact (supportCup_germs (h.supportPair b) A.germProduct (ordinary p A j f)
    (supported p A i u) (cup p A a i j f u hf hu) e x y).symm

end StackMHS.Boundary.NCAtlas.GermTest
