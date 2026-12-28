module

public import StackMHS.Duality.GermRelative
public import StackMHS.Duality.GermRestriction

/-!
# Vanishing cochains on simplicial pairs

For every diagram of arrows the pullback on ambient cochains preserves
vanishing along the corresponding images. This realizes vanishing before
totalization and before imposing invariance.
-/

@[expose] public noncomputable section

open CategoryTheory Opposite AlgebraicGeometry
open OAI.NumberTheory.Transcendence
open StackMHS.Descent StackMHS.Descent.SimplicialCell
open scoped Simplicial

namespace StackMHS.Betti.GermSum.Relative

variable {S : Scheme.{0}} (s : S.pt ℂ)

abbrev locus (A : Arrow (SFT S)) := Set.range (A.hom.an s)

theorem mapsTo {A B : Arrow (SFT S)} (f : A ⟶ B) :
    Set.MapsTo (f.right.an s) (locus s A) (locus s B) := by
  rintro _ ⟨d, rfl⟩
  exact ⟨f.left.an s d, DFunLike.congr_fun (SFT.an_comm s f.w) d⟩

abbrev pullMap {A B : Arrow (SFT S)} (f : A ⟶ B) :
    (vanishing (locus s B)).cx ⟶ₖ (vanishing (locus s A)).cx :=
  (pull (f.right.an s)).restrict (pull_vanishing _ (mapsTo s f))

def diagram : (Arrow (SFT S))ᵒᵖ ⥤ Cx.{0} where
  obj A := (vanishing (locus s A.unop)).cx
  map f := pullMap s f.unop
  map_id A := by
    refine Cx.Hom.ext fun i z => (vanishing (locus s A.unop)).val_ext ?_
    let x := (vanishing (locus s A.unop)).val z
    change (pull (SFT.Hom.an (𝟙 A.unop.right) s)).f i x = x
    rw [SFT.id_an, pull_id]
    rfl
  map_comp {A B C} f g := by
    refine Cx.Hom.ext fun i z => (vanishing (locus s C.unop)).val_ext ?_
    let x := (vanishing (locus s A.unop)).val z
    change (pull (SFT.Hom.an (g.unop.right ≫ f.unop.right) s)).f i x =
      (pull (g.unop.right.an s)).f i ((pull (f.unop.right.an s)).f i x)
    rw [SFT.comp_an, pull_comp]
    rfl

instance stable_vanishing {Y : Type} [TopologicalSpace Y] (D : Set Y) :
    (vanishing D).Stable ℚ :=
  (Cx.Hom.linear_rat (alongSubset D)).semi.stable_ker

instance : Cx.ScalarF ℚ (diagram s) where
  scalar A := (inferInstance : (vanishing (locus s A.unop)).cx.Scalar ℚ)
  linear f := Cx.Hom.linear_rat (pullMap s f.unop)

variable (X : Arrow (SimplicialObject (SFT S)))

def levels : SimplicialObject (Arrow (SFT S)) where
  obj p := Arrow.mk (X.hom.app p)
  map f := Arrow.homMk' (X.left.map f) (X.right.map f) (X.hom.naturality f)
  map_id p := Arrow.hom_ext _ _ (X.left.map_id p) (X.right.map_id p)
  map_comp f g := Arrow.hom_ext _ _ (X.left.map_comp f g) (X.right.map_comp f g)

abbrev augment : SimplicialObject.Augmented (Arrow (SFT S)) where
  left := levels X
  right := Arrow.mk (𝟙 (SFT.base S))
  hom :=
    { app := fun _ => Arrow.homMk' ((SFT.isTerminal S).from _) ((SFT.isTerminal S).from _)
        ((SFT.isTerminal S).hom_ext _ _)
      naturality := fun _ _ _ => Arrow.hom_ext _ _ ((SFT.isTerminal S).hom_ext _ _)
        ((SFT.isTerminal S).hom_ext _ _) }

abbrev invariant := (invariantRows (diagram s) (augment X)).cx

instance stable : (invariantRows (diagram s) (augment X)).Stable ℚ :=
  (Cx.Hom.linear_rat (horizontal (diagram s) (augment X) 0)).semi.stable_ker

theorem column_ge (p : ℕ) : (column (diagram s) (augment X) p).IsGE 0 := by
  intro q hq
  let A := levels X _⦋p⦌
  have : Subsingleton ((cochains (A.right.pt s)).E q) :=
    OAI.NumberTheory.Transcendence.Betti.Zone.isGE q hq
  exact (vanishing (locus s A)).val_injective.subsingleton

end StackMHS.Betti.GermSum.Relative
