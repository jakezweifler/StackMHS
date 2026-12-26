module

public import StackMHS.Geometry.ActionNerve
public import StackMHS.Descent.GroupoidMap
public import StacksFrontier.AlgebraicGeometry.GroupScheme.Examples.ConstantAction
public import StacksFrontier.CategoryTheory.Monoidal.ActionGroupoid

/-!
# The Stacks groupoid scheme of a finite group action

Use the constant group scheme and its action in the slice over S.
This specializes the construction of the Stacks Project, Tag 0234,
to the case where no further change of base is needed.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Stacks.Groupoids
open CartesianMonoidalCategory
open scoped CategoryTheory.MonObj CategoryTheory.MonoidalCategory

namespace StackMHS.FiniteAction

/-- The action groupoid in the slice, using the Stacks structure maps. -/
def groupoidOfMod {S : Scheme.{0}} (H U : Over S) [GrpObj H] [ModObj H U] :
    GroupoidScheme S where
  objects := U
  arrows := H ⊗ U
  source := snd H U
  target := γ[H, U]
  comp := ActionGroupoid.composition H U
  identity := ActionGroupoid.identity H U
  inverse := ActionGroupoid.inverse H U
  source_identity := ActionGroupoid.identity_source H U
  target_identity := ActionGroupoid.identity_target H U
  source_inverse := ActionGroupoid.inverse_source H U
  target_inverse := ActionGroupoid.inverse_target H U
  source_comp := ActionGroupoid.composition_source H U
  target_comp := ActionGroupoid.composition_target H U
  left_identity := ActionGroupoid.composition_left_identity H U
  right_identity := ActionGroupoid.composition_right_identity H U
  left_inverse := ActionGroupoid.composition_left_inverse H U
  right_inverse := ActionGroupoid.composition_right_inverse H U
  assoc := ActionGroupoid.composition_assoc H U

open ActionNerve

variable {G : Type} [Group G] {S : Scheme.{0}} {X Y Z : SFT S} (a : G →* End X)

abbrev base (X : SFT S) : Over S := Over.mk X.π

def over (f : X ⟶ Y) : base X ⟶ base Y := Over.homMk f.hom f.over

@[simp] theorem over_id (X : SFT S) : over (𝟙 X) = 𝟙 _ := rfl

@[reassoc] theorem over_comp (f : X ⟶ Y) (g : Y ⟶ Z) :
    over (f ≫ g) = over f ≫ over g := rfl

/-- The given left action in the slice. -/
def action : G →* Aut (base X) where
  toFun g := .of
    { hom := over (a g).asHom
      inv := over (a g⁻¹).asHom
      hom_inv_id := by rw [← over_comp, ← End.mul_asHom, ← map_mul, inv_mul_cancel, map_one]; rfl
      inv_hom_id := by rw [← over_comp, ← End.mul_asHom, ← map_mul, mul_inv_cancel, map_one]; rfl }
  map_one' := by
    apply Aut.ext
    apply Iso.ext
    change over (a 1).asHom = 𝟙 _
    rw [map_one]
    rfl
  map_mul' g h := by
    apply Aut.ext
    apply Iso.ext
    change over (a (g * h)).asHom = over (a h).asHom ≫ over (a g).asHom
    rw [map_mul, End.mul_asHom, over_comp]

/-- The scheme groupoid for the action by the constant group scheme. -/
def groupoid : GroupoidScheme S :=
  @groupoidOfMod S (constantGroupSchemeObj G S) (base X)
    (inferInstanceAs (GrpObj (constantGroupScheme G S).X))
    (constantGroupSchemeModObj (base X) (action a))

def leg (g : G) : base X ⟶ (groupoid a).arrows :=
  constantGroupSchemeLeg (base X) g

@[reassoc] theorem leg_source (g : G) :
    leg a g ≫ (groupoid a).source = 𝟙 (base X) :=
  constantGroupSchemeLeg_snd (base X) g

@[reassoc] theorem leg_target (g : G) :
    leg a g ≫ (groupoid a).target = over (a g).asHom :=
  constantGroupSchemeLeg_smul (base X) (action a) g

variable [Finite G]

/-- Objects are SFT by the hypothesis on the original scheme. -/
scoped instance objectsSFT : IsSFT (groupoid a).objects.hom := X.sft

variable {J : Type} [Finite J] {T : Over S} (c : J → (base X ⟶ T))

def cofanMap : base (copies X J) ⟶ T :=
  Over.homMk ((SFTSum.underlyingIso (fun _ : J => X)).inv ≫
    Sigma.desc (fun j => (c j).left)) (by
      apply (cancel_epi (SFTSum.underlyingIso (fun _ : J => X)).hom).mp
      apply Sigma.hom_ext
      intro j
      rw [Category.assoc, Iso.hom_inv_id_assoc, Sigma.ι_comp_desc_assoc, Over.w,
        ← Category.assoc, ← SFTSum.inclusion_hom]
      exact (includeCopy X j).over.symm)

@[reassoc] theorem incl_cofanMap (j : J) :
    over (includeCopy X j) ≫ cofanMap c = c j := by
  apply Over.OverMorphism.ext
  change (includeCopy X j).hom ≫ (SFTSum.underlyingIso (fun _ : J => X)).inv ≫
    Sigma.desc (fun k => (c k).left) = _
  rw [SFTSum.inclusion_hom, Category.assoc, Iso.hom_inv_id_assoc, Sigma.ι_comp_desc]

theorem over_ext {f g : base (copies X J) ⟶ T}
    (h : ∀ j : J, over (includeCopy X j) ≫ f = over (includeCopy X j) ≫ g) : f = g := by
  apply Over.OverMorphism.ext
  apply (cancel_epi (SFTSum.underlyingIso (fun _ : J => X)).hom).mp
  apply Sigma.hom_ext
  intro j
  rw [← Category.assoc, ← Category.assoc, ← SFTSum.inclusion_hom]
  exact congrArg Over.Hom.left (h j)

def cofanIso (h : IsColimit (Cofan.mk T c)) : base (copies X J) ≅ T where
  hom := cofanMap c
  inv := Cofan.IsColimit.desc h fun j => over (includeCopy X j)
  hom_inv_id := by
    apply over_ext
    intro j
    rw [incl_cofanMap_assoc, Category.comp_id]
    exact Cofan.IsColimit.fac h _ j
  inv_hom_id := by
    apply Cofan.IsColimit.hom_ext h
    intro j
    change c j ≫ Cofan.IsColimit.desc h (fun k => over (includeCopy X k)) ≫ cofanMap c =
      c j ≫ 𝟙 _
    have H : c j ≫ Cofan.IsColimit.desc h (fun k => over (includeCopy X k)) =
        over (includeCopy X j) := Cofan.IsColimit.fac h _ j
    rw [← Category.assoc, H, incl_cofanMap, Category.comp_id]

/-- Arrows form a finite disjoint union of copies of X. -/
def arrowsIso : base (copies X G) ≅ (groupoid a).arrows :=
  cofanIso (leg a) (isColimit_constantGroupSchemeTensorCofan (G := G) (base X))

scoped instance arrowsSFT : IsSFT (groupoid a).arrows.hom :=
  letI : IsSFT (base (copies X G)).hom := (copies X G).sft
  Descent.Groupoid.isSFT_iso (arrowsIso a).symm

end StackMHS.FiniteAction
