module

public import StackMHS.Hodge.Abelian
public import StackMHS.Hodge.Tensor
public import Mathlib.Algebra.Category.ModuleCat.Monoidal.Symmetric
public import Mathlib.CategoryTheory.Monoidal.Linear

/-!
# The symmetric monoidal structure on rational mixed Hodge structures

We use the rational tensor product with its tensor filtrations in every universe.
To place the Tate line ℚ(0) in the universe of the objects we take its canonical
`ULift`; both unitor maps are induced by scalar multiplication. Coherence can be
checked on pure tensors, as for mathlib's category of modules. Tensoring on
either side is ℚ-linear and preserves finite limits and finite colimits.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open scoped TensorProduct

universe u

namespace StackMHS.MHSCat

/-- The tensor unit in the same universe as the other objects. -/
def tateLine (m : ℤ) : MHSCat.{u} := of (MHS.tateSpace (ULift.{u} ℚ) m)

theorem isPure_tateLine (m : ℤ) : (tateLine.{u} m).str.IsPure (-2 * m) :=
  MHS.isPure_tateSpace _ m

/-- Project a lifted Tate generator to the ordinary rational Tate line. -/
def tateDown (m : ℤ) : MHS.Hom (tateLine.{u} m).str (MHS.tate m) :=
  MHS.tateMap m ULift.moduleEquiv.toLinearMap

/-- Lift a rational Tate generator to the object universe. -/
def tateUp (m : ℤ) : MHS.Hom (MHS.tate m) (tateLine.{u} m).str :=
  MHS.tateMap m ULift.moduleEquiv.symm.toLinearMap

namespace Tensor

/-- Tensoring objects uses the original rational vector space tensor product. -/
def obj (X Y : MHSCat.{u}) : MHSCat.{u} := of (X.str.tensor Y.str)

/-- Associator of mixed Hodge structures. -/
def assoc (X Y Z : MHSCat.{u}) : obj (obj X Y) Z ≅ obj X (obj Y Z) where
  hom := MHS.Hom.tensorAssoc X.str Y.str Z.str
  inv := MHS.Hom.tensorAssocInv X.str Y.str Z.str
  hom_inv_id := MHS.Hom.tensorAssocInv_comp ..
  inv_hom_id := MHS.Hom.tensorAssoc_comp ..

/-- Multiplication by scalars from the left. -/
def leftUnit (X : MHSCat.{u}) : obj (tateLine 0) X ≅ X where
  hom := (MHS.Hom.tensorUnitLeft X.str).comp ((tateDown 0).tensor (MHS.Hom.id X.str))
  inv := ((tateUp 0).tensor (MHS.Hom.id X.str)).comp (MHS.Hom.tensorUnitLeftInv X.str)
  hom_inv_id := by
    apply hom_ext
    refine TensorProduct.ext' fun q x => ?_
    change (ULift.up 1 : ULift.{u} ℚ) ⊗ₜ[ℚ] (q.down • x) = q ⊗ₜ[ℚ] x
    rw [← TensorProduct.smul_tmul]
    change ULift.up (q.down * 1) ⊗ₜ[ℚ] x = q ⊗ₜ[ℚ] x
    rw [mul_one]
    cases q
    rfl
  inv_hom_id := hom_ext (LinearMap.ext fun x => one_smul ℚ x)

/-- Multiplication by scalars from the right. -/
def rightUnit (X : MHSCat.{u}) : obj X (tateLine 0) ≅ X where
  hom := (MHS.Hom.tensorUnitRight X.str).comp ((MHS.Hom.id X.str).tensor (tateDown 0))
  inv := ((MHS.Hom.id X.str).tensor (tateUp 0)).comp (MHS.Hom.tensorUnitRightInv X.str)
  hom_inv_id := by
    apply hom_ext
    refine TensorProduct.ext' fun x q => ?_
    change (q.down • x) ⊗ₜ[ℚ] (ULift.up 1 : ULift.{u} ℚ) = x ⊗ₜ[ℚ] q
    rw [TensorProduct.smul_tmul]
    change x ⊗ₜ[ℚ] ULift.up (q.down * 1) = x ⊗ₜ[ℚ] q
    rw [mul_one]
    cases q
    rfl
  inv_hom_id := hom_ext (LinearMap.ext fun x => one_smul ℚ x)

/-- Interchange the two factors, with no sign convention on ungraded objects. -/
def comm (X Y : MHSCat.{u}) : obj X Y ≅ obj Y X where
  hom := MHS.Hom.tensorComm X.str Y.str
  inv := MHS.Hom.tensorComm Y.str X.str
  hom_inv_id := MHS.Hom.tensorComm_comp ..
  inv_hom_id := MHS.Hom.tensorComm_comp ..

end Tensor

instance monoidalStruct : MonoidalCategoryStruct MHSCat.{u} where
  tensorObj := Tensor.obj
  whiskerLeft X _ _ f := (MHS.Hom.id X.str).tensor (hom f)
  whiskerRight f X := (hom f).tensor (MHS.Hom.id X.str)
  tensorHom f g := (hom f).tensor (hom g)
  tensorUnit := tateLine 0
  associator := Tensor.assoc
  leftUnitor := Tensor.leftUnit
  rightUnitor := Tensor.rightUnit

/-- The pentagon and triangle can be checked on fourfold and threefold tensors. -/
instance monoidalCategory : MonoidalCategory MHSCat.{u} :=
  MonoidalCategory.ofTensorHom
    (id_tensorHom_id := fun X Y => MHS.Hom.tensor_id X.str Y.str)
    (id_tensorHom := fun _ {_ _} _ => rfl)
    (tensorHom_id := fun _ _ => rfl)
    (tensorHom_comp_tensorHom := fun f g h k =>
      (MHS.Hom.tensor_comp (hom f) (hom g) (hom h) (hom k)).symm)
    (associator_naturality := fun f g h => MHS.Hom.tensorAssoc_natural (hom f) (hom g) (hom h))
    (leftUnitor_naturality := fun f => hom_ext <| TensorProduct.ext' fun q x =>
      (map_smul (hom f).toLinearMap q.down x).symm)
    (rightUnitor_naturality := fun f => hom_ext <| TensorProduct.ext' fun x q =>
      (map_smul (hom f).toLinearMap q.down x).symm)
    (pentagon := fun _ _ _ _ => hom_ext <| TensorProduct.ext_fourfold fun _ _ _ _ => rfl)
    (triangle := fun _ _ => hom_ext <| TensorProduct.ext_threefold fun x q y =>
      (TensorProduct.smul_tmul q.down x y).symm)

/-- Symmetry comes from the ordinary flip over ℚ. -/
instance symmetricCategory : SymmetricCategory MHSCat.{u} where
  braiding := Tensor.comm
  braiding_naturality_left f X :=
    MHS.Hom.tensorComm_natural (hom f) (MHS.Hom.id X.str)
  braiding_naturality_right X _ _ f :=
    MHS.Hom.tensorComm_natural (MHS.Hom.id X.str) (hom f)
  hexagon_forward _ _ _ := hom_ext (TensorProduct.ext_threefold fun _ _ _ => rfl)
  hexagon_reverse X Y Z := by
    apply (cancel_epi (α_ X Y Z).hom).mp
    exact hom_ext (TensorProduct.ext_threefold fun _ _ _ => rfl)
  symmetry X Y := MHS.Hom.tensorComm_comp X.str Y.str

instance monoidalPreadditive : MonoidalPreadditive MHSCat.{u} where
  whiskerLeft_zero {_ _ Z} := hom_ext (TensorProduct.ext' fun x _ =>
    TensorProduct.tmul_zero Z x)
  zero_whiskerRight {_ _ Z} := hom_ext (TensorProduct.ext' fun _ x =>
    TensorProduct.zero_tmul Z x)
  whiskerLeft_add f g := hom_ext (TensorProduct.ext' fun x y =>
    TensorProduct.tmul_add x (f y) (g y))
  add_whiskerRight f g := hom_ext (TensorProduct.ext' fun y x =>
    TensorProduct.add_tmul (f y) (g y) x)

instance monoidalLinear : MonoidalLinear ℚ MHSCat.{u} where
  whiskerLeft_smul _ _ _ r f := hom_ext (TensorProduct.ext' fun x y =>
    TensorProduct.tmul_smul r x (f y))
  smul_whiskerRight r _ _ f _ := hom_ext (TensorProduct.ext' fun y x =>
    (TensorProduct.smul_tmul' r (f y) x).symm)

variable {W X Y Z : MHSCat.{u}}

@[simp] theorem tensor_str (X Y : MHSCat.{u}) :
    (X ⊗ Y).str = X.str.tensor Y.str := rfl

@[simp] theorem hom_tensorHom (f : W ⟶ X) (g : Y ⟶ Z) :
    hom (f ⊗ₘ g) = (hom f).tensor (hom g) := rfl

@[simp] theorem tensorHom_tmul (f : W ⟶ X) (g : Y ⟶ Z) (w : W) (y : Y) :
    (f ⊗ₘ g) (w ⊗ₜ[ℚ] y) = f w ⊗ₜ[ℚ] g y := rfl

@[simp] theorem associator_hom_tmul (x : X) (y : Y) (z : Z) :
    (α_ X Y Z).hom ((x ⊗ₜ[ℚ] y) ⊗ₜ[ℚ] z) = x ⊗ₜ[ℚ] (y ⊗ₜ[ℚ] z) := rfl

@[simp] theorem associator_inv_tmul (x : X) (y : Y) (z : Z) :
    (α_ X Y Z).inv (x ⊗ₜ[ℚ] (y ⊗ₜ[ℚ] z)) = (x ⊗ₜ[ℚ] y) ⊗ₜ[ℚ] z := rfl

@[simp] theorem braiding_hom_tmul (x : X) (y : Y) :
    (β_ X Y).hom (x ⊗ₜ[ℚ] y) = y ⊗ₜ[ℚ] x := rfl

@[simp] theorem braiding_inv_tmul (x : X) (y : Y) :
    (β_ X Y).inv (y ⊗ₜ[ℚ] x) = x ⊗ₜ[ℚ] y := rfl

@[simp] theorem leftUnitor_hom_tmul (q : ULift.{u} ℚ) (x : X) :
    (λ_ X).hom (q ⊗ₜ[ℚ] x) = q.down • x := rfl

@[simp] theorem leftUnitor_inv_apply (x : X) :
    (λ_ X).inv x = (ULift.up 1 : ULift.{u} ℚ) ⊗ₜ[ℚ] x := rfl

@[simp] theorem rightUnitor_hom_tmul (x : X) (q : ULift.{u} ℚ) :
    (ρ_ X).hom (x ⊗ₜ[ℚ] q) = q.down • x := rfl

@[simp] theorem rightUnitor_inv_apply (x : X) :
    (ρ_ X).inv x = x ⊗ₜ[ℚ] (ULift.up 1 : ULift.{u} ℚ) := rfl

/-- Short exactness survives tensoring by an arbitrary object on the left. -/
theorem tensorLeft_shortExact (A : MHSCat.{u}) (S : ShortComplex MHSCat.{u})
    (h : S.ShortExact) : (S.map (tensorLeft A)).ShortExact := by
  obtain ⟨hi, he, hs⟩ := (shortExact_iff S).mp h
  exact (shortExact_iff _).mpr
    (MHS.Hom.tensorLeft_shortExact A.str (hom S.f) (hom S.g) hi he hs)

/-- Short exactness survives tensoring by an arbitrary object on the right. -/
theorem tensorRight_shortExact (A : MHSCat.{u}) (S : ShortComplex MHSCat.{u})
    (h : S.ShortExact) : (S.map (tensorRight A)).ShortExact := by
  obtain ⟨hi, he, hs⟩ := (shortExact_iff S).mp h
  exact (shortExact_iff _).mpr
    (MHS.Hom.tensorRight_shortExact A.str (hom S.f) (hom S.g) hi he hs)

theorem tensorLeft_exact (A : MHSCat.{u}) :
    PreservesFiniteLimits (tensorLeft A) ∧ PreservesFiniteColimits (tensorLeft A) :=
  ((Functor.exact_tfae (tensorLeft A)).out 1 4).mp (tensorLeft_shortExact A)

theorem tensorRight_exact (A : MHSCat.{u}) :
    PreservesFiniteLimits (tensorRight A) ∧ PreservesFiniteColimits (tensorRight A) :=
  ((Functor.exact_tfae (tensorRight A)).out 1 4).mp (tensorRight_shortExact A)

instance tensorLeft_preservesFiniteLimits (A : MHSCat.{u}) :
    PreservesFiniteLimits (tensorLeft A) := (tensorLeft_exact A).1

instance tensorLeft_preservesFiniteColimits (A : MHSCat.{u}) :
    PreservesFiniteColimits (tensorLeft A) := (tensorLeft_exact A).2

instance tensorRight_preservesFiniteLimits (A : MHSCat.{u}) :
    PreservesFiniteLimits (tensorRight A) := (tensorRight_exact A).1

instance tensorRight_preservesFiniteColimits (A : MHSCat.{u}) :
    PreservesFiniteColimits (tensorRight A) := (tensorRight_exact A).2

/-!
Mathlib's tensor structure on `ModuleCat R` is in the universe of the
coefficient ring R. For R = ℚ this gives a target for `forget.{0}`.
-/

/-- Forgetting the filtrations commutes with tensors. The comparison on units
just inserts the universe lift on the rational Tate line. -/
def forgetCoreMonoidal : forget.{0}.CoreMonoidal where
  εIso := (ULift.moduleEquiv (R := ℚ) (M := ℚ)).symm.toModuleIso
  μIso _ _ := Iso.refl _
  μIso_hom_natural_left _ _ := ModuleCat.hom_ext (TensorProduct.ext' fun _ _ => rfl)
  μIso_hom_natural_right _ _ := ModuleCat.hom_ext (TensorProduct.ext' fun _ _ => rfl)
  associativity _ _ _ := ModuleCat.hom_ext (TensorProduct.ext_threefold fun _ _ _ => rfl)
  left_unitality _ := ModuleCat.hom_ext (TensorProduct.ext' fun _ _ => rfl)
  right_unitality _ := ModuleCat.hom_ext (TensorProduct.ext' fun _ _ => rfl)

instance forgetMonoidal : forget.{0}.Monoidal := forgetCoreMonoidal.toMonoidal

instance forgetBraided : forget.{0}.Braided where
  braided _ _ := ModuleCat.hom_ext (TensorProduct.ext' fun _ _ => rfl)

end StackMHS.MHSCat
