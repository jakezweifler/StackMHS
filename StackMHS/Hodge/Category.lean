module

public import StackMHS.Hodge.Isomorphism
public import Mathlib.Algebra.Category.ModuleCat.Basic
public import Mathlib.CategoryTheory.Functor.ReflectsIso.Basic
public import Mathlib.CategoryTheory.Linear.LinearFunctor

/-!
# The category of rational mixed Hodge structures

The objects of `MHSCat` bundle arbitrary finite-dimensional rational vector
spaces with their filtrations. The arrows are literally `MHS.Hom`. Forgetting
the filtrations is faithful and reflects isomorphisms, by strictness.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

universe u

namespace StackMHS

namespace MHS.Hom

variable {U V : Type*} [AddCommGroup U] [Module ℚ U] [FiniteDimensional ℚ U]
  [AddCommGroup V] [Module ℚ V] [FiniteDimensional ℚ V]
  {M : MHS U} {N : MHS V}

instance : FunLike (Hom M N) U V where
  coe f := f.toLinearMap
  coe_injective _ _ h := Hom.ext (LinearMap.ext (congrFun h))

instance : Zero (Hom M N) where
  zero :=
    { toLinearMap := 0
      mapW _ := by simp
      mapF _ := by simp }

instance : Add (Hom M N) where
  add f g :=
    { toLinearMap := f.toLinearMap + g.toLinearMap
      mapW n := by
        rintro _ ⟨x, hx, rfl⟩
        exact (N.W n).add_mem (f.mapW n ⟨x, hx, rfl⟩) (g.mapW n ⟨x, hx, rfl⟩)
      mapF p := by
        rw [LinearMap.baseChange_add]
        rintro _ ⟨x, hx, rfl⟩
        exact (N.F p).add_mem (f.mapF p ⟨x, hx, rfl⟩) (g.mapF p ⟨x, hx, rfl⟩) }

instance : Neg (Hom M N) where
  neg f :=
    { toLinearMap := -f.toLinearMap
      mapW n := by
        rintro _ ⟨x, hx, rfl⟩
        exact (N.W n).neg_mem (f.mapW n ⟨x, hx, rfl⟩)
      mapF p := by
        rw [LinearMap.baseChange_neg]
        rintro _ ⟨x, hx, rfl⟩
        exact (N.F p).neg_mem (f.mapF p ⟨x, hx, rfl⟩) }

@[simp] theorem zero_toLinearMap : (0 : Hom M N).toLinearMap = 0 := rfl

@[simp] theorem add_toLinearMap (f g : Hom M N) :
    (f + g).toLinearMap = f.toLinearMap + g.toLinearMap := rfl

@[simp] theorem neg_toLinearMap (f : Hom M N) : (-f).toLinearMap = -f.toLinearMap := rfl

instance : AddCommGroup (Hom M N) where
  add_assoc _ _ _ := Hom.ext (add_assoc ..)
  zero_add _ := Hom.ext (zero_add _)
  add_zero _ := Hom.ext (add_zero _)
  add_comm _ _ := Hom.ext (add_comm ..)
  neg_add_cancel _ := Hom.ext (neg_add_cancel _)
  nsmul := nsmulRec
  zsmul := zsmulRec

instance : SMul ℚ (Hom M N) where
  smul r f :=
    { toLinearMap := r • f.toLinearMap
      mapW n := by
        rintro _ ⟨x, hx, rfl⟩
        exact (N.W n).smul_mem r (f.mapW n ⟨x, hx, rfl⟩)
      mapF p := by
        rw [LinearMap.baseChange_smul]
        rintro _ ⟨x, hx, rfl⟩
        exact (N.F p).smul_of_tower_mem r (f.mapF p ⟨x, hx, rfl⟩) }

@[simp] theorem smul_toLinearMap (r : ℚ) (f : Hom M N) :
    (r • f).toLinearMap = r • f.toLinearMap := rfl

instance : Module ℚ (Hom M N) :=
  Function.Injective.module ℚ
    { toFun := Hom.toLinearMap, map_zero' := zero_toLinearMap, map_add' := add_toLinearMap }
    (fun _ _ h => Hom.ext h) smul_toLinearMap

/-- The rational linear inclusion of Hodge morphisms into all linear maps. -/
def toLinearMapₗ : Hom M N →ₗ[ℚ] (U →ₗ[ℚ] V) where
  toFun := Hom.toLinearMap
  map_add' := add_toLinearMap
  map_smul' := smul_toLinearMap

instance : FiniteDimensional ℚ (Hom M N) :=
  FiniteDimensional.of_injective toLinearMapₗ fun _ _ h => Hom.ext h

end MHS.Hom

/-- A finite-dimensional rational vector space with a mixed Hodge structure. -/
structure MHSCat where
  /-- Underlying rational vector space. -/
  carrier : Type u
  [isAddCommGroup : AddCommGroup carrier]
  [isModule : Module ℚ carrier]
  [finite : FiniteDimensional ℚ carrier]
  /-- Weight and Hodge filtrations satisfying graded opposition. -/
  str : MHS carrier

attribute [instance] MHSCat.isAddCommGroup MHSCat.isModule MHSCat.finite

namespace MHSCat

instance : CoeSort MHSCat.{u} (Type u) := ⟨carrier⟩

/-- Bundle an existing mixed Hodge structure. -/
abbrev of {V : Type u} [AddCommGroup V] [Module ℚ V] [FiniteDimensional ℚ V]
    (M : MHS V) : MHSCat.{u} := ⟨V, M⟩

instance : Category.{u} MHSCat.{u} where
  Hom X Y := MHS.Hom X.str Y.str
  id X := MHS.Hom.id X.str
  comp f g := g.comp f
  id_comp f := MHS.Hom.comp_id f
  comp_id f := MHS.Hom.id_comp f
  assoc f g h := (MHS.Hom.comp_assoc h g f).symm

instance : ConcreteCategory MHSCat.{u} (fun X Y => MHS.Hom X.str Y.str) (CC := carrier) where
  hom f := f
  ofHom f := f
  hom_ofHom _ := rfl
  ofHom_hom _ := rfl
  id_apply _ := rfl
  comp_apply _ _ _ := rfl

variable {X Y Z : MHSCat.{u}}

/-- Read a categorical arrow as an unbundled Hodge morphism. -/
abbrev hom (f : X ⟶ Y) : MHS.Hom X.str Y.str := f

/-- Bundle a Hodge morphism as an arrow. -/
abbrev ofHom {U V : Type u} [AddCommGroup U] [Module ℚ U] [FiniteDimensional ℚ U]
    [AddCommGroup V] [Module ℚ V] [FiniteDimensional ℚ V] {M : MHS U} {N : MHS V}
    (f : MHS.Hom M N) : of M ⟶ of N := f

@[ext] theorem hom_ext {f g : X ⟶ Y} (h : (hom f).toLinearMap = (hom g).toLinearMap) :
    f = g := MHS.Hom.ext h

@[simp] theorem hom_id (X : MHSCat) : hom (𝟙 X) = MHS.Hom.id X.str := rfl

@[simp] theorem hom_comp (f : X ⟶ Y) (g : Y ⟶ Z) : hom (f ≫ g) = (hom g).comp (hom f) := rfl

instance : Preadditive MHSCat.{u} where
  homGroup X Y := inferInstanceAs (AddCommGroup (MHS.Hom X.str Y.str))
  add_comp _ _ _ f g h := hom_ext (LinearMap.ext fun x => map_add (hom h).toLinearMap (f x) (g x))
  comp_add _ _ _ _ _ _ := rfl

instance : Linear ℚ MHSCat.{u} where
  homModule X Y := inferInstanceAs (Module ℚ (MHS.Hom X.str Y.str))
  smul_comp _ _ _ r f g := hom_ext (LinearMap.ext fun x => map_smul (hom g).toLinearMap r (f x))
  comp_smul _ _ _ _ _ _ := rfl

instance : FiniteDimensional ℚ (X ⟶ Y) :=
  inferInstanceAs (FiniteDimensional ℚ (MHS.Hom X.str Y.str))

@[simp] theorem hom_zero : hom (0 : X ⟶ Y) = 0 := rfl

@[simp] theorem hom_add (f g : X ⟶ Y) : hom (f + g) = hom f + hom g := rfl

@[simp] theorem hom_smul (r : ℚ) (f : X ⟶ Y) : hom (r • f) = r • hom f := rfl

theorem isZero_iff_subsingleton : IsZero X ↔ Subsingleton X := by
  rw [IsZero.iff_id_eq_zero]
  constructor
  · intro h
    exact subsingleton_of_forall_eq 0 (fun x => congrArg (fun f : X ⟶ X => f x) h)
  · intro h
    exact hom_ext <| LinearMap.ext fun _ => Subsingleton.elim _ _

instance : HasZeroObject MHSCat.{u} :=
  ⟨⟨of (MHS.tateSpace PUnit.{u+1} 0), isZero_iff_subsingleton.mpr inferInstance⟩⟩

/-- Forget both filtrations. -/
def forget : MHSCat.{u} ⥤ ModuleCat.{u} ℚ where
  obj X := ModuleCat.of ℚ X
  map f := ModuleCat.ofHom (hom f).toLinearMap
  map_id _ := rfl
  map_comp _ _ := rfl

instance : forget.Faithful where
  map_injective h := hom_ext (congrArg ModuleCat.Hom.hom h)

instance : forget.Additive where
  map_add := rfl

instance : forget.Linear ℚ where
  map_smul _ _ := rfl

/-- Strictness ensures that an inverse as a vector-space map respects both filtrations. -/
theorem isIso_of_bijective (f : X ⟶ Y) (hf : Function.Bijective (hom f).toLinearMap) :
    IsIso f :=
  ⟨⟨(hom f).inverse hf, (hom f).inverse_comp hf, (hom f).comp_inverse hf⟩⟩

instance : forget.ReflectsIsomorphisms where
  reflects f := isIso_of_bijective f (asIso (forget.map f)).toLinearEquiv.bijective

end MHSCat

end StackMHS
