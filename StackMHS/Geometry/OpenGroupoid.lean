module

public import StackMHS.Betti.FiniteTransferNerve
public import StackMHS.Descent.GroupoidMap
public import StackMHS.Betti.Point.Sub
public import StacksFrontier.AlgebraicGeometry.Groupoids.InvariantOpenSubgroupoid
import Mathlib.AlgebraicGeometry.PullbackCarrier
import Mathlib.AlgebraicGeometry.Morphisms.UniversallyOpen

/-!
# Restriction of a scheme nerve to a dense invariant open

A source-Cartesian homomorphism is Cartesian on each zeroth face of the
nerve. Thus for an étale source, restriction to a dense invariant open
is a dense open immersion in every degree, including the degeneracies.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory Limits Opposite Stacks.Groupoids
open scoped Simplicial

namespace StackMHS.Descent.Groupoid

section Cartesian

variable {S : Scheme.{0}} {H G : GroupoidScheme S}
  [IsSFT H.objects.hom] [IsSFT H.arrows.hom] [IsSFT G.objects.hom] [IsSFT G.arrows.hom]
  (f : GroupoidScheme.Hom H G)
  (hf : IsPullback (mapOver f.mapArrows) (source H) (source G) (mapOver f.mapObjects))

include hf in
/-- Adjoining the first arrow commutes with base change on the objects. -/
theorem isPullback_nerveMap_tail (n : ℕ) :
    IsPullback ((nerveMap f).app (op ⦋n + 1⦌)) ((nerve H).map (Segal.tail n).op)
      ((nerve G).map (Segal.tail n).op) ((nerveMap f).app (op ⦋n⦌)) := by
  have e : IsPullback ((nerveMap f).app (op ⦋1⦌)) ((nerve H).map Segal.last.op)
      ((nerve G).map Segal.last.op) ((nerveMap f).app (op ⦋0⦌)) := by
    refine hf.of_iso' (arrowsIso H) (arrowsIso G) (objectsIso H) (objectsIso G)
      (nerveMap_arrows f).symm ?_ ?_ (nerveMap_objects f).symm
    · rw [last_eq_source, Category.assoc, Category.assoc, Iso.inv_hom_id, Category.comp_id]
    · rw [last_eq_source, Category.assoc, Category.assoc, Iso.inv_hom_id, Category.comp_id]
  refine IsPullback.of_right ?_ ((nerveMap f).naturality (Segal.tail n).op).symm (segal G n)
  rw [← (nerveMap f).naturality (Segal.edge n).op,
    ← (nerveMap f).naturality (Segal.start n).op]
  exact (segal H n).paste_horiz e

private theorem denseOpen_of_pullback {P X Y Z : Scheme.{0}}
    {a : P ⟶ X} {b : P ⟶ Y} {g : X ⟶ Z} {j : Y ⟶ Z}
    (sq : IsPullback a b g j) (ho : IsOpenMap g) (hj : IsOpenImmersion j)
    (hd : DenseRange j) : IsOpenImmersion a ∧ DenseRange a := by
  refine ⟨MorphismProperty.of_isPullback (P := @IsOpenImmersion) sq.flip hj,
    Dense.mono ?_ (Dense.preimage (show Dense (Set.range j) from hd) ho)⟩
  rintro x ⟨y, hy⟩
  obtain ⟨p, hp, _⟩ := Scheme.exists_preimage_of_isPullback sq x y hy.symm
  exact ⟨p, hp⟩

include hf in
theorem nerveMap_denseOpen [Etale (source G).hom] (ho : IsOpenImmersion f.mapObjects.left)
    (hd : DenseRange f.mapObjects.left) (n : ℕ) :
    IsOpenImmersion ((nerveMap f).app (op ⦋n⦌)).hom ∧
      DenseRange ((nerveMap f).app (op ⦋n⦌)).hom := by
  induction n with
  | zero =>
    have sq : IsPullback ((nerveMap f).app (op ⦋0⦌)) (objectsIso H).hom
        (objectsIso G).hom (mapOver f.mapObjects) :=
      IsPullback.of_vert_isIso ⟨nerveMap_objects f⟩
    exact denseOpen_of_pullback (SFT.isPullback_hom sq)
      (objectsIso G).hom.hom.isOpenMap ho hd
  | succ n ih =>
    have he : Etale ((nerve G).map (Segal.tail n).op).hom := by
      have : MorphismProperty.IsStableUnderComposition (@Etale.{0}) :=
        ⟨fun a b _ _ => Etale.etale_comp a b⟩
      exact first_face_property G (@Etale) (by intros; infer_instance) inferInstance n
    exact denseOpen_of_pullback (SFT.isPullback_hom (isPullback_nerveMap_tail f hf n))
      (Scheme.Hom.isOpenMap _) ih.1 ih.2

end Cartesian

variable {K : Type} [Field K] (G : GroupoidScheme (Sp K))
    [IsSFT G.objects.hom] [IsSFT G.arrows.hom]
    (V : G.objects.left.Opens) (hv : IsInvariantOpen G V)

scoped instance invariantObjectsSFT :
    IsSFT (restrictInvariantOpen G V hv).objects.hom :=
  ((objects G).openSub V).sft

scoped instance invariantArrowsSFT :
    IsSFT (restrictInvariantOpen G V hv).arrows.hom :=
  ((arrows G).openSub (invariantArrows G V)).sft

theorem invariantSource_eq :
    (source (restrictInvariantOpen G V hv)).hom = (source G).hom ∣_ V := by
  apply (cancel_mono V.ι).mp
  exact (congrArg Over.Hom.left (invariantSource_ι G V)).trans
    (isPullback_morphismRestrict (source G).hom V).w.symm

theorem invariantSource_square :
    IsPullback (mapOver (restrictInvariantOpenHom G V hv).mapArrows)
      (source (restrictInvariantOpen G V hv)) (source G)
      (mapOver (restrictInvariantOpenHom G V hv).mapObjects) := by
  apply SFT.isPullback_of_hom
  rw [invariantSource_eq]
  exact (isPullback_morphismRestrict (source G).hom V).flip

/-- Invariance ensures that no arrows with source in the open have been discarded. -/
theorem invariantNerve_denseOpen [Etale (source G).hom] (hd : Dense (V : Set G.objects.left))
    (n : ℕ) :
    IsOpenImmersion ((nerveMap (restrictInvariantOpenHom G V hv)).app (op ⦋n⦌)).hom ∧
      DenseRange ((nerveMap (restrictInvariantOpenHom G V hv)).app (op ⦋n⦌)).hom := by
  apply nerveMap_denseOpen _ (invariantSource_square G V hv) (inferInstanceAs (IsOpenImmersion V.ι))
  change Dense (Set.range V.ι)
  rwa [Scheme.Opens.range_ι]

end StackMHS.Descent.Groupoid
