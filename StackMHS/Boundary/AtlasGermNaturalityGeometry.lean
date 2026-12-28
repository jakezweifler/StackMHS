module

public import StackMHS.Boundary.AtlasGermTransport
public import StackMHS.Duality.GermNaturalityLift

/-!
# Čech resolutions of test pairs over a normal crossings atlas

Let a scheme map to the stack by a homomorphism from an étale Čech
groupoid to the atlas groupoid. The preimage of the interior is checked
on complex points. For any true pair with reduced boundary realizing this
open we construct the corresponding maps of Čech nerves into both parts
of the atlas. The test map itself need not be étale.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry Stacks.Groupoids Set
open OAI.NumberTheory.Transcendence
open StackMHS.Betti.GermSum StackMHS.Betti.GermSum.Naturality StackMHS.Descent.Groupoid
open scoped Simplicial

namespace StackMHS.Boundary.NCAtlas.GermTest

local notation "b" => Sp.pt (RingHom.id ℂ)

variable {V Y B W T : SchFT ℂ} (p : V ⟶ Y)

abbrev cover (i : T ⟶ Y) := pullback.snd p i

theorem cover_etale [Etale p.hom] (i : T ⟶ Y) : Etale (cover p i).hom :=
  MorphismProperty.of_isPullback (P := @Etale) (SFT.pullback_hom p i) inferInstance

theorem cover_surjective [Surjective p.hom] (i : T ⟶ Y) : Surjective (cover p i).hom :=
  MorphismProperty.of_isPullback (P := @Surjective) (SFT.pullback_hom p i) inferInstance

abbrev sub (i : T ⟶ Y) : Cech.R (cover p i) ⟶ Cech.R p :=
  nerveMap (Cech.map (cover p i) p (pullback.fst p i) i pullback.condition.symm)

abbrev pair (i : T ⟶ Y) := Cech.P p (cover p i) (pullback.fst p i) i pullback.condition.symm

theorem cover_comm (i : T ⟶ Y) :
    (Naturality.vertex b (Cech.augmented p)).comp (atLevel b (sub p i) 0) =
      (i.an b).comp (Naturality.vertex b (Cech.augmented (cover p i))) :=
  SFT.an_comm b (congrArg (fun g => g.app (op ⦋0⦌))
    (Cech.comm_augmentation (cover p i) p (pullback.fst p i) i pullback.condition.symm))

variable (A : NCAtlas (Sp ℂ)) [IsSFT A.groupoid.objects.hom] [IsSFT A.groupoid.arrows.hom]
    (a : GroupoidScheme.Hom (Cech.G p) A.groupoid)

theorem objects_sub (i : T ⟶ Y) (x : level b (Cech.R (cover p i)) 0) :
    objHomeo A.groupoid b (atLevel b (sub p i ≫ nerveMap a) 0 x) =
      (mapOver a.mapObjects).an b ((pullback.fst p i).an b
        (objHomeo (Cech.G (cover p i)) b x)) := by
  have e : (sub p i ≫ nerveMap a).app (op ⦋0⦌) ≫ (objectsIso A.groupoid).hom =
      ((objectsIso (Cech.G (cover p i))).hom ≫ pullback.fst p i) ≫ mapOver a.mapObjects := by
    rw [NatTrans.comp_app, Category.assoc, nerveMap_objects, ← Category.assoc]
    exact congrArg (· ≫ mapOver a.mapObjects)
      (nerveMap_objects (Cech.map (cover p i) p (pullback.fst p i) i pullback.condition.symm))
  have h := SFT.an_comm b e
  erw [SFT.comp_an] at h
  exact DFunLike.congr_fun h x

variable (i : B ⟶ Y) (j : W ⟶ Y) (h : SFT.TruePair i j)
    (hpt : ∀ v, p.an b v ∈ range (j.an b) ↔ (mapOver a.mapObjects).an b v ∈ A.germOpen)

include hpt in
theorem lift_open :
    ∃ f : Cech.R (cover p j) ⟶ A.interiorNerve,
      f ≫ A.interiorImmersion = sub p j ≫ nerveMap a := by
  have : IsOpenImmersion (A.interiorImmersion.app (op ⦋0⦌)).hom :=
    (A.interior_truePair 0).openImm
  have := SFT.mono_of_hom (A.interiorImmersion.app (op ⦋0⦌))
  apply factor_cartesian _ _ A.interior_cartesian
  apply factor_open
  intro x
  change atLevel b (sub p j ≫ nerveMap a) 0 x ∈ openPart b A.interiorImmersion
  rw [← A.preimage_germOpen, Set.mem_preimage, objects_sub]
  apply (hpt _).mp
  exact ⟨(cover p j).an b (objHomeo (Cech.G (cover p j)) b x),
    DFunLike.congr_fun (SFT.an_comm b (pullback.condition (f := p) (g := j))).symm _⟩

include h hpt in
theorem lift_closed [Etale p.hom] [IsReduced B.X] :
    ∃ u : pair p i ⟶ A.pair, u.right = nerveMap a := by
  have : IsClosedImmersion (A.immersion.app (op ⦋0⦌)).hom := (A.interior_truePair 0).closed
  have : IsReduced (pullback p i).X := by
    have := cover_etale p i
    exact Smooth.isReduced (cover p i).hom
  have : IsReduced ((Cech.R (cover p i)) _⦋0⦌).X := by
    have : IsReduced (objects (Cech.G (cover p i))).X :=
      inferInstanceAs (IsReduced (pullback p i).X)
    exact Smooth.isReduced (objectsIso (Cech.G (cover p i))).hom.hom
  suffices ∃ f : Cech.R (cover p i) ⟶ A.closed, f ≫ A.immersion = sub p i ≫ nerveMap a by
    obtain ⟨f,hf⟩ := this
    exact ⟨Arrow.homMk' f (nerveMap a) hf, rfl⟩
  apply factor_cartesian _ _ A.closed_cartesian
  apply factor_closed
  intro x
  have e : range (atLevel b A.immersion 0) = (openPart b A.interiorImmersion)ᶜ := by
    rw [A.germ_openPart, compl_compl]
    rfl
  change atLevel b (sub p i ≫ nerveMap a) 0 x ∈ range (atLevel b A.immersion 0)
  rw [e, ← A.preimage_germOpen, Set.mem_compl_iff, Set.mem_preimage, objects_sub,
    ← hpt, h.range_an, Set.mem_compl_iff, not_not]
  exact ⟨(cover p i).an b (objHomeo (Cech.G (cover p i)) b x),
    DFunLike.congr_fun (SFT.an_comm b (pullback.condition (f := p) (g := i))).symm _⟩

end StackMHS.Boundary.NCAtlas.GermTest
