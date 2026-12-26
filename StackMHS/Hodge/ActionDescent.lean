module

public import StackMHS.Geometry.ActionNerve
public import StackMHS.Hodge.SimplicialFinite
public import StackMHS.Betti.DisjointUnion

/-!
# Rational descent along the map to the action nerve

The normal form of a homogeneous simplex gives a section in each
degree. On a summand of the source, normalization is a deck
transformation. Thus any invariant cohomology class descends, as
can be checked on the summands of the finite disjoint union. Descent
for the truncation tower promotes this to all cohomological degrees.
-/

@[expose] public noncomputable section

open CategoryTheory Opposite AlgebraicGeometry OAI.NumberTheory.Transcendence
open StackMHS.Betti StackMHS.FiniteDescent
open scoped Simplicial

namespace StackMHS.ActionNerve

variable {G : Type} [Group G] [Finite G] {K : Type} [Field K] (s : K →+* ℂ)
    (i : ℤ) {X : SchFT K} (a : G →* End X)

def orbit : OrbitMap G (SimplicialObject (SchFT K)) where
  total := homogeneous G X
  base := nerve a
  act := deckAction a
  p := quotient a
  over := deck_quotient a

section

variable {C : Type*} [Category* C] (F : Cᵒᵖ ⥤ MHSCat.{0}) {T Y Z : C}

private theorem inj (q : T ⟶ Y) (b : Y ⟶ T) (e : b ≫ q = 𝟙 _) :
    Function.Injective (MHSCat.hom (F.map q.op)) := by
  apply Function.LeftInverse.injective (g := MHSCat.hom (F.map b.op))
  intro x
  change MHSCat.hom (F.map q.op ≫ F.map b.op) x = x
  rw [← F.map_comp, ← op_comp, e, op_id, F.map_id]
  rfl

private theorem summand (q : T ⟶ Y) (b : Y ⟶ T) (ι : Z ⟶ T) (d : T ⟶ T)
    (e : ι ≫ q ≫ b = ι ≫ d) (x : F.obj (op T)) (h : MHSCat.hom (F.map d.op) x = x) :
    MHSCat.hom (F.map ι.op) (MHSCat.hom (F.map q.op) (MHSCat.hom (F.map b.op) x)) =
      MHSCat.hom (F.map ι.op) x := by
  change MHSCat.hom (F.map b.op ≫ F.map q.op ≫ F.map ι.op) x = _
  rw [← Category.assoc, ← F.map_comp, ← F.map_comp, ← op_comp, ← op_comp, e,
    op_comp, F.map_comp]
  exact congrArg (MHSCat.hom (F.map ι.op)) h

end

theorem degree_descends (p : ℕ) : (orbit a).Descends (level s p i) where
  inj := inj (schemeCohomology s i) _ _ (section_quotient a ⦋p⦌)
  lift x hx := by
    let F := schemeCohomology s i
    refine ⟨MHSCat.hom (F.map (sectionLevel X G ⦋p⦌).op) x, ?_⟩
    apply SFTSum.cohomology_ext (fun _ : Labels G ⦋p⦌ => X) (Sp.pt s) ℚ
    intro v
    apply summand F _ _ _ _ (normalize_deck a v) x
    have hg := hx (v 0)⁻¹
    change MHSCat.hom (F.map (deckLevel a (v 0)⁻¹⁻¹ ⦋p⦌).op) x = x at hg
    rwa [inv_inv] at hg

theorem descends : (orbit a).Descends (simplicialFunctor s i) :=
  stable_descends s i (orbit a) (fun p j => degree_descends s j a p)

end StackMHS.ActionNerve
