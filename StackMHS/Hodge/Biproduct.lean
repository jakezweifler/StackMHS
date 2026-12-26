/-
Adapted in part from OpenAI, openai/math, Apache License 2.0.
Revision 25d68c071b4859f800ddbe07a3d51f37830104d2.
Source lean/OAI/NumberTheory/Transcendence/Groups/Hodge/Sum.lean,
sumSub, conjSub_sumSub, sumSub_inf, sumSub_sup and MHS.sum.
Use tensor products and rational submodules instead of matrices on coordinate
spaces, and verify the universal property in the category of rational MHS.
-/
module

public import StackMHS.Hodge.Category
public import Mathlib.LinearAlgebra.TensorProduct.Prod
public import Mathlib.CategoryTheory.Preadditive.Biproducts
public import Mathlib.CategoryTheory.Limits.Constructions.FiniteProductsOfBinaryProducts

/-!
# Direct sums of rational mixed Hodge structures

The two descriptions of a direct sum of complex subspaces (using the projections
or the injections) give the four canonical Hodge morphisms. The product of the
underlying rational spaces then represents both product and coproduct.
-/

@[expose] public noncomputable section

open scoped TensorProduct
open CategoryTheory CategoryTheory.Limits

universe u

namespace StackMHS

section Complexification

variable {U V : Type*} [AddCommGroup U] [Module ℚ U] [AddCommGroup V] [Module ℚ V]

/-- Pull back the product of two complex subspaces along the canonical
distributivity isomorphism for complexification. -/
def prodSub (S : Submodule ℂ (ℂ ⊗[ℚ] U)) (T : Submodule ℂ (ℂ ⊗[ℚ] V)) :
    Submodule ℂ (ℂ ⊗[ℚ] (U × V)) :=
  (S.prod T).comap (TensorProduct.prodRight ℚ ℂ ℂ U V).toLinearMap

variable (S : Submodule ℂ (ℂ ⊗[ℚ] U)) (T : Submodule ℂ (ℂ ⊗[ℚ] V))

theorem prodSub_inf :
    prodSub S T = S.comap ((LinearMap.fst ℚ U V).baseChange ℂ) ⊓
      T.comap ((LinearMap.snd ℚ U V).baseChange ℂ) := by
  have h : (TensorProduct.prodRight ℚ ℂ ℂ U V).toLinearMap =
      ((LinearMap.fst ℚ U V).baseChange ℂ).prod ((LinearMap.snd ℚ U V).baseChange ℂ) := by
    ext <;> rfl
  rw [prodSub, h]
  exact Submodule.ext fun _ => Iff.rfl

theorem prodSub_sup :
    prodSub S T = S.map ((LinearMap.inl ℚ U V).baseChange ℂ) ⊔
      T.map ((LinearMap.inr ℚ U V).baseChange ℂ) := by
  rw [prodSub, Submodule.comap_equiv_eq_map_symm]
  exact LinearMap.map_coprod_prod ((LinearMap.inl ℚ U V).baseChange ℂ)
    ((LinearMap.inr ℚ U V).baseChange ℂ) S T

theorem conjSub_prodSub :
    conjSub (prodSub S T) = prodSub (conjSub S) (conjSub T) := by
  rw [prodSub_inf, map_inf, conjSub_comap, conjSub_comap, prodSub_inf]

theorem baseChange_prod (P : Submodule ℚ U) (Q : Submodule ℚ V) :
    (P.prod Q).baseChange ℂ = prodSub (P.baseChange ℂ) (Q.baseChange ℂ) := by
  rw [LinearMap.prod_eq_sup_map, Submodule.baseChange_sup, baseChange_map, baseChange_map,
    prodSub_sup]

end Complexification

namespace MHS

variable {U V : Type*}
  [AddCommGroup U] [Module ℚ U] [FiniteDimensional ℚ U]
  [AddCommGroup V] [Module ℚ V] [FiniteDimensional ℚ V]
  (M : MHS U) (N : MHS V)

/-- The direct sum on the product of the rational vector spaces. -/
@[simps]
def prod : MHS (U × V) where
  W n := (M.W n).prod (N.W n)
  F p := prodSub (M.F p) (N.F p)
  opposed := by
    simp only [baseChange_prod, conjSub_prodSub]
    exact (M.opposed.prod N.opposed).orderIso
      (Submodule.orderIsoMapComap (TensorProduct.prodRight ℚ ℂ ℂ U V)).symm

/-- Projection to the left summand. -/
def fst : Hom (M.prod N) M where
  toLinearMap := LinearMap.fst ℚ U V
  mapW _ := by rintro _ ⟨x, hx, rfl⟩; exact hx.1
  mapF _ := by
    rw [Submodule.map_le_iff_le_comap, prod_F, prodSub_inf]
    exact inf_le_left

/-- Projection to the right summand. -/
def snd : Hom (M.prod N) N where
  toLinearMap := LinearMap.snd ℚ U V
  mapW _ := by rintro _ ⟨x, hx, rfl⟩; exact hx.2
  mapF _ := by
    rw [Submodule.map_le_iff_le_comap, prod_F, prodSub_inf]
    exact inf_le_right

/-- Inclusion of the left summand. -/
def inl : Hom M (M.prod N) where
  toLinearMap := LinearMap.inl ℚ U V
  mapW n := by rintro _ ⟨x, hx, rfl⟩; exact ⟨hx, (N.W n).zero_mem⟩
  mapF _ := by
    rw [prod_F, prodSub_sup]
    exact le_sup_left

/-- Inclusion of the right summand. -/
def inr : Hom N (M.prod N) where
  toLinearMap := LinearMap.inr ℚ U V
  mapW n := by rintro _ ⟨x, hx, rfl⟩; exact ⟨(M.W n).zero_mem, hx⟩
  mapF _ := by
    rw [prod_F, prodSub_sup]
    exact le_sup_right

end MHS

namespace MHSCat

variable (X Y : MHSCat.{u})

/-- The concrete product together with both projections and both inclusions. -/
def binaryBicone : BinaryBicone X Y where
  pt := of (X.str.prod Y.str)
  fst := X.str.fst Y.str
  snd := X.str.snd Y.str
  inl := X.str.inl Y.str
  inr := X.str.inr Y.str
  inl_fst := rfl
  inl_snd := rfl
  inr_fst := rfl
  inr_snd := rfl

/-- The direct sum is both a product and a coproduct. -/
def binaryBiconeIsBilimit : (binaryBicone X Y).IsBilimit :=
  isBinaryBilimitOfTotal _ (by
    apply hom_ext
    apply LinearMap.ext
    rintro ⟨x, y⟩
    change (x, (0 : Y)) + ((0 : X), y) = (x, y)
    simp)

instance : HasBinaryBiproducts MHSCat.{u} where
  has_binary_biproduct X Y := HasBinaryBiproduct.mk ⟨_, binaryBiconeIsBilimit X Y⟩

instance : HasFiniteProducts MHSCat.{u} := hasFiniteProducts_of_has_binary_and_terminal

instance : HasFiniteBiproducts MHSCat.{u} := HasFiniteBiproducts.of_hasFiniteProducts

end MHSCat

end StackMHS
