module

public import StackMHS.Geometry.ActionSegal
public import StackMHS.Geometry.Presentation

/-!
# The action nerve is the actual Stacks nerve

The isomorphisms between finite disjoint unions and composable strings
intertwine all simplex operators. Changing the initial vertex gives the
normalization rule for the action on the marked point.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open scoped Simplicial

namespace StackMHS.FiniteAction

open ActionNerve Descent.Groupoid

variable {S : Scheme.{0}} {G : Type} [Group G] [Finite G]
    {X : SFT S} (a : G →* End X)

@[reassoc] theorem incl_levelIso {n : SimplexCategory} (v : Normalized G n) :
    over (includeCopy X v) ≫ (levelIso a n.len).hom = simplex a v.val :=
  incl_cofanMap (fun w : Normalized G n => simplex a w.val) v

theorem natural {m n : SimplexCategory} (f : m ⟶ n) :
    over (normalMap a f) ≫ (levelIso a m.len).hom =
      (levelIso a n.len).hom ≫ (diagram a).simplicialScheme.map f.op := by
  apply over_ext
  intro v
  have h := congrArg over (include_normalMap a f v)
  rw [over_comp, over_comp] at h
  rw [← Category.assoc, h, Category.assoc, incl_levelIso, incl_levelIso_assoc,
    simplex_reindex, simplex_normalize]

/-- The finite action presentation in the category of SFT scheme groupoids. -/
def presentation : Presentation S := Presentation.of (groupoid a)

def levelInSFT (n : SimplexCategoryᵒᵖ) :
    (ActionNerve.nerve a).obj n ≅ (Descent.Groupoid.nerve (groupoid a)).obj n := by
  have : IsSFT (base (copies X (Normalized G n.unop))).hom := SFT.sft _
  have : IsSFT (strings a n.unop.len).hom := levelSFT (diagram a) n.unop.len
  exact isoOver (levelIso a n.unop.len)

/-- The normalized simplicial scheme is canonically the Stacks nerve. -/
def nerveIso : ActionNerve.nerve a ≅ Descent.Groupoid.nerve (groupoid a) :=
  NatIso.ofComponents (levelInSFT a) (by
    intro m n f
    apply SFT.Hom.ext
    exact congrArg Over.Hom.left (natural a f.unop))

end StackMHS.FiniteAction
