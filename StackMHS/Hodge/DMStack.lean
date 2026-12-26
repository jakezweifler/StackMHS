module

public import StackMHS.Geometry.FiniteTypeAtlas
public import StackMHS.Hodge.StackFunctor

/-!
# Ordinary mixed Hodge structures for separated finite-type DM stacks

We work on a fixed big fppf site. The category has actual stacks as
objects and 2-isomorphism classes of maps as arrows. Every separated
finite-type DM stack in the indicated universes defines an object by
`DMStack.ofStack`. Neither an atlas nor a cohomological descent hypothesis
is an input. We compute the groups by the stable Betti cohomology of
a nerve. Comparison with other definitions of stack cohomology is open.
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.Stack Opposite

universe w

namespace StackMHS

variable {B : BigFppfSite.{0}} {S : Scheme.{0}} {hS : B.Contains S}

abbrev SFTStack.algebraicStack (X : SFTStack.{w} B S hS) : AlgebraicStacks.{0,w} B S hS :=
  ⟨X.stack, X.algebraic⟩

/-- The three geometric conditions, using Stacks' relative conventions. -/
def separatedFTDM (B : BigFppfSite.{0}) (S : Scheme.{0}) (hS : B.Contains S) :
    ObjectProperty (SFTStack.{w} B S hS) := fun X =>
  AlgebraicStacks.IsFiniteType B S hS (structureMorphism B S hS X.algebraicStack) ∧
  IsDeligneMumfordStack.{0,w} B S hS X.stack.val ∧
  IsSeparatedOver B S hS X.algebraicStack

/-- Separated finite-type Deligne–Mumford stacks admitting an SFT model.
Over an affine base the last condition is automatic by `ofStack`. -/
abbrev DMStack (B : BigFppfSite.{0}) (S : Scheme.{0}) (hS : B.Contains S) :=
  (separatedFTDM.{w} B S hS).FullSubcategory

namespace DMStack

/-- Enter the full subcategory using only the original Stacks definitions. -/
def ofStack [IsAffine S] (X : AlgebraicStacks.{0,w} B S hS)
    (hX : AlgebraicStacks.IsFiniteType B S hS (structureMorphism B S hS X))
    (hDM : IsDeligneMumfordStack.{0,w} B S hS X.val.val) (hsep : IsSeparatedOver B S hS X) :
    DMStack.{w} B S hS :=
  ⟨FiniteTypeAtlas.ofDM X hX hDM hsep, hX, hDM, hsep⟩

variable {X Y Z : DMStack.{w} B S hS}

/-- The arrow represented by a given 1-morphism. -/
def ofMap (f : X.obj.stack ⟶ Y.obj.stack) : X ⟶ Y :=
  ObjectProperty.homMk (SFTStack.ofMap f)

theorem ofMap_eq_iff {f g : X.obj.stack ⟶ Y.obj.stack} :
    ofMap (X := X) (Y := Y) f = ofMap g ↔ Nonempty (f ≅ g) :=
  ⟨fun h => SFTStack.ofMap_eq_iff.mp (congrArg InducedCategory.Hom.hom h),
    fun h => ObjectProperty.hom_ext _ (SFTStack.ofMap_eq_iff.mpr h)⟩

/-- Equivalence of the underlying fibered categories suffices. -/
def isoOfMaps (f : X.obj.stack ⟶ Y.obj.stack) (g : Y.obj.stack ⟶ X.obj.stack)
    (a : f ≫ g ≅ 𝟙 X.obj.stack) (b : g ≫ f ≅ 𝟙 Y.obj.stack) : X ≅ Y where
  hom := ofMap f
  inv := ofMap g
  hom_inv_id := (ofMap_eq_iff (X := X) (Y := X)).mpr ⟨a⟩
  inv_hom_id := (ofMap_eq_iff (X := Y) (Y := Y)).mpr ⟨b⟩

variable {K : Type} [Field K] {h : B.Contains (Sp K)}
    (s : K →+* ℂ) (i : ℤ)
    {U V T : DMStack.{w} B (Sp K) h}

/-- The contravariant ordinary mixed Hodge functor. -/
def ordinary : (DMStack.{w} B (Sp K) h)ᵒᵖ ⥤ MHSCat.{0} :=
  (separatedFTDM B (Sp K) h).ι.op ⋙ SFTStack.ordinary s i

abbrev H (U : DMStack.{w} B (Sp K) h) := (ordinary s i).obj (op U)

def pull (f : U.obj.stack ⟶ V.obj.stack) : H s i V ⟶ H s i U :=
  (ordinary s i).map (ofMap (X := U) (Y := V) f).op

@[simp] theorem pull_id (U : DMStack.{w} B (Sp K) h) :
    pull s i (𝟙 U.obj.stack) = 𝟙 (H s i U) :=
  (ordinary s i).map_id (op U)

theorem pull_comp (f : U.obj.stack ⟶ V.obj.stack) (g : V.obj.stack ⟶ T.obj.stack) :
    pull (U := U) (V := T) s i (f ≫ g) = pull s i g ≫ pull s i f :=
  SFTStack.pull_comp s i f g

theorem pull_eq_of_iso {f g : U.obj.stack ⟶ V.obj.stack} (e : f ≅ g) :
    pull (U := U) (V := V) s i f = pull s i g :=
  SFTStack.pull_eq_of_iso s i e

/-- Compute the groups using any specified model, canonically. -/
def inModelIso (U : DMStack.{w} B (Sp K) h) (D : SchemeModel U.obj.stack) :
    H s i U ≅ SFTStack.inModel (X := U.obj) s i D :=
  SFTStack.inModelIso s i U.obj D

theorem weight_bounds (U : DMStack.{w} B (Sp K) h) :
    (H s i U).str.W (-1) = ⊥ ∧ (H s i U).str.W (2 * i) = ⊤ :=
  SFTStack.weight_bounds s i U.obj

end DMStack

end StackMHS
