module

public import StackMHS.Boundary.AtlasGermNaturalityMHS

/-!
# Scheme tests of the relative stack product

A strict Čech lift of a test scheme defines pullbacks of both mixed
Hodge structures. We compare the relative map on the actual object
space, which is the form useful for detecting classes by their germs.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry Stacks.Groupoids Set
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Betti
open StackMHS.Betti StackMHS.Betti.GermSum StackMHS.Betti.GermSum.Naturality
open StackMHS.Betti.GermSum.Slice StackMHS.Descent.Groupoid
open scoped Simplicial

namespace StackMHS.Boundary.NCAtlas

local notation "s" => RingHom.id ℂ
local notation "b" => Sp.pt s

namespace GermTest

section

variable (G : GroupoidScheme (Sp ℂ)) [IsSFT G.objects.hom] [IsSFT G.arrows.hom]
    {V : Set (space G b)} {U : Set (level b (nerve G) 0)}
    (h : objHomeo G b ⁻¹' V = U)

def changeLevel : (objSupp G b V).cx ⟶ₖ Sections.compacts (drop b (nerve G) 0) (tip b (nerve G)) U := by
  subst U
  exact toLevelSupported G b V

theorem changeLevel_f (n : ℤ) (z : (objSupp G b V).cx.E n) :
    (Sections.forget _ _ _).f n ((changeLevel G h).f n z) =
      (objPull G b).f n ((Sections.forget _ _ V).f n z) := by
  subst U
  rfl

theorem changeLevel_H (n : ℤ) (z : (objSupp G b V).cx.H n) :
    (changeLevel G h).H n z = levelSupportedEquiv G b h n z := by
  subst U
  rfl

end

variable {V Y B : SchFT ℂ} (p : V ⟶ Y) [Etale p.hom] [Surjective p.hom]
    (A : NCAtlas (Sp ℂ)) [IsSFT A.groupoid.objects.hom] [IsSFT A.groupoid.arrows.hom]
    (a : GroupoidScheme.Hom (Cech.G p) A.groupoid)
    (i : B ⟶ Y) (u : pair p i ⟶ A.pair) (hu : u.right = nerveMap a)

def onObjects :
    Sections.compacts (src A.groupoid b) (tgt A.groupoid b) A.germOpen ⟶ₖ
      (vanishing (range (i.an b))).cx :=
  (supported p A i u).comp (changeLevel A.groupoid A.preimage_germOpen)

include hu in
theorem onObjects_pull (n : ℤ) (c : (objSupp A.groupoid b A.germOpen).cx.E n) :
    (pull (p.an b)).f n ((vanishing _).ι.f n ((onObjects p A i u).f n c)) =
      (pull ((mapOver a.mapObjects).an b)).f n ((Sections.forget _ _ _).f n c) := by
  apply (homeo_pull_bijective (objHomeo (Cech.G p) b) n).1
  have h₁ : (p.an b).comp (homeoMap (objHomeo (Cech.G p) b)) =
      Naturality.vertex b (Cech.augmented p) := (Cech.vertex_an b p).symm
  have h₂ : ((mapOver a.mapObjects).an b).comp (homeoMap (objHomeo (Cech.G p) b)) =
      (homeoMap (objHomeo A.groupoid b)).comp (atLevel b (nerveMap a) 0) :=
    (SFT.an_comm b (nerveMap_objects a)).symm
  let x := (changeLevel A.groupoid A.preimage_germOpen).f n c
  have h := supported_vertex p A a i u hu n x
  have e := changeLevel_f A.groupoid A.preimage_germOpen n c
  let d := (vanishing _).val ((supported p A i u).f n x)
  let g := (Sections.forget (src A.groupoid b) (tgt A.groupoid b) A.germOpen).f n c
  refine Eq.trans (pull_comp_apply (p.an b) (homeoMap (objHomeo (Cech.G p) b)) d).symm ?_
  refine Eq.trans (congrArg (fun k => (GermSum.pull k).f n d) h₁) ?_
  refine h.trans ?_
  refine Eq.trans (congrArg ((pull (atLevel b (nerveMap a) 0)).f n) e) ?_
  refine Eq.trans (pull_comp_apply (homeoMap (objHomeo A.groupoid b))
    (atLevel b (nerveMap a) 0) g).symm ?_
  exact (congrArg (fun k => (GermSum.pull k).f n g) h₂.symm).trans (pull_comp_apply _ _ _)

variable [UniversallyClosed (endpoints A.groupoid).hom] [CompactSpace (Orbit A.groupoid b)]

theorem onObjects_apply (n : ℤ) (z : (objSupp A.groupoid b A.germOpen).cx.H n) :
    relativeH p A i u n (A.objSupportedEquiv n z) =
      (Zone.relEquiv (i.an b)).symm ((toRelative _).H n ((onObjects p A i u).H n z)) := by
  have e := relativeH_apply p A i u n (levelSupportedEquiv A.groupoid b A.preimage_germOpen n z)
  rw [onObjects, Cx.Hom.comp_H _ (changeLevel A.groupoid A.preimage_germOpen),
    AddMonoidHom.comp_apply, changeLevel_H]
  exact e

end GermTest

open GermTest

variable (A : NCAtlas (Sp ℂ)) [IsSFT A.groupoid.objects.hom] [IsSFT A.groupoid.arrows.hom]
    [UniversallyClosed (endpoints A.groupoid).hom] [CompactSpace (Orbit A.groupoid b)]
    {V Y B W : SchFT ℂ} (p : V ⟶ Y) [Etale p.hom] [Surjective p.hom]
    (a : GroupoidScheme.Hom (Cech.G p) A.groupoid)
    (i : B ⟶ Y) (j : W ⟶ Y) [IsReduced B.X]

/-- The actual ordinary and relative comparisons respect the scheme
cup product, with an explicit representative of relative pullback on
the space of objects of the atlas. -/
theorem exists_germPull (h : SFT.TruePair i j)
    (hpt : ∀ v, p.an b v ∈ range (j.an b) ↔ (mapOver a.mapObjects).an b v ∈ A.germOpen) :
    ∃ (r : ∀ n, MHS.Hom (A.stackRelative n).str (relativeMHS s n i))
      (o : ∀ n, MHS.Hom (A.ordinary n).str (schemeMHS s n W))
      (sp : Sections.compacts (src A.groupoid b) (tgt A.groupoid b) A.germOpen ⟶ₖ
        (vanishing (range (i.an b))).cx),
      (∀ n c, (pull (p.an b)).f n ((vanishing _).ι.f n (sp.f n c)) =
        (pull ((mapOver a.mapObjects).an b)).f n ((Sections.forget _ _ _).f n c)) ∧
      (∀ n z, r n (A.objSupportedEquiv n z) =
        (Zone.relEquiv (i.an b)).symm ((toRelative _).H n (sp.H n z))) ∧
      ∀ {l m n} (e : l+m=n) x y, r n (A.germCup e x y) =
        supportCup (i.an b) (j.an b) e (o l x) (r m y) := by
  obtain ⟨f,hf⟩ := lift_open p A a j hpt
  obtain ⟨u,hu⟩ := lift_closed p A a i j h hpt
  exact ⟨relativeH p A i u, ordinaryH p A j f, onObjects p A i u,
    onObjects_pull p A a i u hu, onObjects_apply p A i u, cup_pull p A a i j h f u hf hu⟩

end StackMHS.Boundary.NCAtlas
