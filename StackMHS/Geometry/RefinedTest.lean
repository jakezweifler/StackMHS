module

public import StackMHS.Geometry.AffineGroupoid
public import StackMHS.Duality.GermNaturalityCech

/-!
# Scheme tests and refinement of the target atlas

The testing family consists of an étale presentation of a smooth
proper scheme mapping to the groupoid. On a dense open of the cover
the object map is étale with dense image. This last property survives
composition with a surjective étale change of charts.
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Stacks.Groupoids
open StackMHS.Betti.GermSum.Naturality

namespace StackMHS.Descent.Groupoid

local notation "b" => Sp.pt (RingHom.id ℂ)

variable {G H : GroupoidScheme (Sp ℂ)} {d : ℕ}

def HasSchemeTest (G : GroupoidScheme (Sp ℂ)) (d : ℕ) : Prop :=
  ∃ (Y V : SchFT ℂ) (p : V ⟶ Y) (T : V.X.Opens) (a : GroupoidScheme.Hom (Cech.G p) G),
    IsProper Y.π ∧ Smooth Y.π ∧ (∀ y, Y.π.rdim y = d) ∧
    Etale p.hom ∧ Surjective p.hom ∧ Dense (T : Set V.X) ∧
    Etale (T.ι ≫ a.mapObjects.left) ∧ Dense (a.mapObjects.left '' (T : Set V.X))

theorem HasSchemeTest.push (a : GroupoidScheme.Hom H G) [Etale a.mapObjects.left]
    [Surjective a.mapObjects.left] (h : HasSchemeTest H d) : HasSchemeTest G d := by
  obtain ⟨Y,V,p,T,u,hY,hS,hD,hp,hs,hT,he,hd⟩ := h
  refine ⟨Y,V,p,T,AlgebraicGeometry.GroupoidScheme.Hom.comp u a,hY,hS,hD,hp,hs,hT,?_,?_⟩
  · change Etale (T.ι ≫ u.mapObjects.left ≫ a.mapObjects.left)
    erw [← Category.assoc]
    exact Etale.etale_comp _ _
  · intro x
    obtain ⟨y,rfl⟩ := a.mapObjects.left.surjective x
    change a.mapObjects.left y ∈ closure ((a.mapObjects.left ∘ u.mapObjects.left) '' (T : Set V.X))
    erw [Set.image_comp]
    exact image_closure_subset_closure_image a.mapObjects.left.continuous ⟨y,hd y,rfl⟩

theorem schemeTest_of_affine (G : GroupoidScheme (Sp ℂ)) [IsSFT G.objects.hom]
    [IsSFT G.arrows.hom] [Etale (source G).hom] [IsProper (endpoints G).hom]
    [Smooth (objects G).π] [CompactSpace (Orbit G b)] (hd : ∀ x, (objects G).π.rdim x = d)
    (h : ∀ (H : GroupoidScheme (Sp ℂ)) [IsSFT H.objects.hom] [IsSFT H.arrows.hom]
      [Etale (source H).hom] [IsProper (endpoints H).hom] [Smooth (objects H).π]
      [CompactSpace (Orbit H b)] [IsAffine (objects H).X] [IsAffine (arrows H).X],
      (∀ x, (objects H).π.rdim x = d) → HasSchemeTest H d) : HasSchemeTest G d := by
  obtain ⟨H,hU,hR,a,hf,he,hs,hsrc,hp,ho,hr⟩ := exists_affine_refinement G
  have : CompactSpace (Orbit H b) :=
    (orbitHomeomorph a (fun T => (hf T).some) b).symm.compactSpace
  have : Etale (mapOver a.mapObjects).hom := he
  have : Smooth (objects H).π := (mapOver a.mapObjects).smooth_π
  exact (h H (fun x => ((mapOver a.mapObjects).rdim_π x).trans (hd _))).push a

end StackMHS.Descent.Groupoid
