module

public import StackMHS.Duality.OrbitOverlap
public import StackMHS.Betti.Point.ProdProperty
public import Mathlib.AlgebraicGeometry.ZariskisMainTheorem
public import StacksFrontier.AlgebraicGeometry.Descent.Germs.EtaleQuasiFinite

/-!
# Affine neighborhoods of transporters

For a proper étale groupoid the joint endpoint map is finite by
Zariski's main theorem. Pulling it back to a product of affine charts
on the object scheme therefore produces an affine chart on the arrow
scheme. Its complex points include every arrow between the chosen
analytic opens.
-/

@[expose] public noncomputable section

open Set CategoryTheory CategoryTheory.Limits AlgebraicGeometry Stacks.Groupoids
open StackMHS.Descent.Groupoid

namespace StackMHS.Betti.GermSum.Slice

variable {S : Scheme.{0}} (G : GroupoidScheme S) [IsSFT G.objects.hom] [IsSFT G.arrows.hom]
    [Etale (source G).hom] [IsProper (endpoints G).hom]

theorem isFinite_endpoints : IsFinite (endpoints G).hom := by
  let p := (SFT.fst (objects G) (objects G)).hom
  have : LocallyQuasiFinite ((endpoints G).hom ≫ p) := by
    dsimp only [p]
    rw [← SFT.comp_hom, endpoints, SFT.pair_fst]
    exact (locallyQuasiFinite_of_etale _).2
  have := LocallyQuasiFinite.of_comp (endpoints G).hom p
  exact IsFinite.of_isProper_of_locallyQuasiFinite _

variable (b : S.pt ℂ) [IsAffine S] {L J : SFT S}
    [IsAffine L.X] [IsAffine J.X] (i : L ⟶ objects G) (j : J ⟶ objects G)
    [IsOpenImmersion i.hom] [IsOpenImmersion j.hom]

theorem exists_affine_overlap_range :
    ∃ (Z : SFT S) (r : Z ⟶ arrows G), IsAffine Z.X ∧ IsOpenImmersion r.hom ∧
      Set.range (r.an b) = overlap G b (Set.range (i.an b)) (Set.range (j.an b)) := by
  let p := endpoints G
  let a := SFT.prodMap i j
  let Z := pullback p a
  let r := pullback.fst p a
  let q := pullback.snd p a
  have h := SFT.pullback_hom p a
  have : IsAffine (L.prod J).X := SFT.prod_isAffine L J
  have : IsFinite q.hom := MorphismProperty.of_isPullback (P := @IsFinite) h (isFinite_endpoints G)
  have ho : IsOpenImmersion r.hom :=
    MorphismProperty.of_isPullback (P := @IsOpenImmersion) h.flip
      (inferInstanceAs (IsOpenImmersion (SFT.prodMap i j).hom))
  refine ⟨Z, r, isAffine_of_isAffineHom q.hom, ho, ?_⟩
  ext t
  constructor
  · rintro ⟨z, rfl⟩
    have e : p.pt (r.pt z) = a.pt (q.pt z) := Subtype.ext (h.pt_comm z.val)
    change (SFT.pair (source G) (target G)).pt (r.pt z) = (SFT.prodMap i j).pt (q.pt z) at e
    rw [SFT.pair_pt, SFT.prodMap_pt] at e
    have hs := congrArg (SFT.fst (objects G) (objects G)).pt e
    have ht := congrArg (SFT.snd (objects G) (objects G)).pt e
    rw [SFT.fst_pairPt, SFT.fst_pairPt] at hs
    rw [SFT.snd_pairPt, SFT.snd_pairPt] at ht
    exact ⟨⟨_, hs.symm⟩, ⟨_, ht.symm⟩⟩
  · rintro ⟨⟨x, hx⟩, ⟨y, hy⟩⟩
    change i.pt x = (source G).pt t at hx
    change j.pt y = (target G).pt t at hy
    have e : p.pt t = a.pt (SFT.pairPt x y) := by
      simp only [p, endpoints, SFT.pair_pt, a, SFT.prodMap_pt, SFT.fst_pairPt,
        SFT.snd_pairPt, hx, hy]
    let z := h.ptLift t.val (SFT.pairPt x y).val (congrArg Subtype.val e)
    have hz : r.hom.pt z = t.val := h.ptLift_fst _ _ _
    exact ⟨⟨z, by rw [← r.pt_over, hz, t.property]⟩, Subtype.ext hz⟩

theorem exists_affine_overlap {V W : Set (space G b)} (hv : V ⊆ Set.range (i.an b))
    (hw : W ⊆ Set.range (j.an b)) :
    ∃ (Z : SFT S) (r : Z ⟶ arrows G), IsAffine Z.X ∧ IsOpenImmersion r.hom ∧
      overlap G b V W ⊆ Set.range (r.an b) := by
  obtain ⟨Z, r, ha, ho, hr⟩ := exists_affine_overlap_range G b i j
  refine ⟨Z, r, ha, ho, ?_⟩
  rw [hr]
  exact fun _ h => ⟨hv h.1, hw h.2⟩

end StackMHS.Betti.GermSum.Slice
