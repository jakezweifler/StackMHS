module

public import StackMHS.Geometry.ProperOrbitChange
public import StackMHS.Geometry.EtaleAtlasShrink
public import StackMHS.Descent.GroupoidRestriction
public import StackMHS.Duality.OrbitOverlapAffine
public import StackMHS.Geometry.PD.Smooth

/-!
# Affine refinement for scheme tests

Choose a finite family of affine opens covering the given object
scheme. The full restriction to their disjoint union still has étale
source. The new arrow scheme is affine by finiteness of the joint map.
The resulting map is a surjective étale refinement on objects.
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Stacks.Groupoids

namespace StackMHS.Descent.Groupoid

variable {G H : GroupoidScheme (Sp ℂ)}
    [IsSFT G.objects.hom] [IsSFT G.arrows.hom]
    [IsSFT H.objects.hom] [IsSFT H.arrows.hom]

theorem etale_source_of_refinement (a : GroupoidScheme.Hom H G)
    (hf : ∀ T, (a.evaluation T).FullyFaithful)
    [Etale a.mapObjects.left] [Etale (source G).hom] : Etale (source H).hom := by
  have : MorphismProperty.IsStableUnderComposition (@Etale.{0}) :=
    ⟨fun f g _ _ => Etale.etale_comp f g⟩
  let f := mapOver a.mapObjects
  have h : Etale f.hom := inferInstanceAs (Etale a.mapObjects.left)
  have : Etale (SFT.prodMap f f).hom := SFT.prodMap_property (@Etale) f f h h
  have h' : Etale a.mapArrows.left :=
    MorphismProperty.of_isPullback (P := @Etale) (isPullback_endpoints a hf) this
  have : Etale ((source H).hom ≫ f.hom) := by
    change Etale (H.source.left ≫ a.mapObjects.left)
    rw [← Over.comp_left, ← a.map_source, Over.comp_left]
    have : Etale G.source.left := inferInstanceAs (Etale (source G).hom)
    exact Etale.etale_comp _ _
  exact Etale.of_comp _ f.hom

theorem affine_arrows (H : GroupoidScheme (Sp ℂ))
    [IsSFT H.objects.hom] [IsSFT H.arrows.hom]
    [Etale (source H).hom] [IsProper (endpoints H).hom] [IsAffine (objects H).X] :
    IsAffine (arrows H).X :=
  have := Betti.GermSum.Slice.isFinite_endpoints H
  have := SFT.prod_isAffine (objects H) (objects H)
  isAffine_of_isAffineHom (endpoints H).hom

open AtlasShrink in
theorem exists_affine_etale_scheme (X : SchFT ℂ) :
    ∃ (Z : SchFT ℂ) (a : Z ⟶ X), IsAffine Z.X ∧ Etale a.hom ∧ Surjective a.hom := by
  have := QuasiCompact.compactSpace_of_compactSpace X.π
  obtain ⟨I,hI⟩ := exists_etale_cover (W := X.X) id (fun _ h => by simpa using h) Function.surjective_id
  have he := etale I
  have hs : IsSFT (inclusion I ≫ X.π) := {}
  let Z : SchFT ℂ := ⟨_,inclusion I ≫ X.π⟩
  exact ⟨Z,⟨inclusion I,rfl⟩,inferInstanceAs (IsAffine (pieces I)),he,⟨hI⟩⟩

theorem exists_affine_refinement (G : GroupoidScheme (Sp ℂ))
    [IsSFT G.objects.hom] [IsSFT G.arrows.hom] [Etale (source G).hom]
    [IsProper (endpoints G).hom] :
    ∃ (H : GroupoidScheme (Sp ℂ)) (_ : IsSFT H.objects.hom) (_ : IsSFT H.arrows.hom)
      (a : GroupoidScheme.Hom H G),
      (∀ T, Nonempty (a.evaluation T).FullyFaithful) ∧
      Etale a.mapObjects.left ∧ Surjective a.mapObjects.left ∧
      Etale (source H).hom ∧ IsProper (endpoints H).hom ∧
      IsAffine (objects H).X ∧ IsAffine (arrows H).X := by
  obtain ⟨Z,a,ha,he,hs⟩ := exists_affine_etale_scheme (objects G)
  let V := Over.mk Z.π
  let p : V ⟶ G.objects := Over.homMk a.hom a.over
  have : IsSFT V.hom := inferInstanceAs (IsSFT Z.π)
  have : Surjective p.left := hs
  let L := AlgebraicGeometry.GroupoidScheme.restrict G p
  have he' : Etale L.hom.mapObjects.left := by
    have : IsIso (eqToHom L.objects_eq).left :=
      inferInstanceAs (IsIso ((Over.forget (Sp ℂ)).map (eqToHom L.objects_eq)))
    rw [L.mapObjects_eq, Over.comp_left]
    have : Etale p.left := he
    infer_instance
  have hsur := restriction_surjective L
  have hsrc := etale_source_of_refinement L.hom (restrictionFullyFaithful L)
  have hp := (proper_endpoints_iff L.hom (restrictionFullyFaithful L)).mpr inferInstance
  have hAff : IsAffine (objects L.groupoid).X := by
    change IsAffine L.groupoid.objects.left
    rw [L.objects_eq]
    exact ha
  exact ⟨L.groupoid, inferInstance, inferInstance, L.hom, L.evaluation_fullyFaithful, he',
    hsur, hsrc, hp, hAff, affine_arrows L.groupoid⟩

end StackMHS.Descent.Groupoid
