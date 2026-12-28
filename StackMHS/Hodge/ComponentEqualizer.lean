module

public import StackMHS.Betti.DenseComparison
public import StackMHS.Descent.Equalizer
public import StackMHS.Hodge.SchemeZero
public import Mathlib.Logic.Function.Coequalizer

/-!
# Degree-zero cohomology of simplicial schemes via algebraic components

Over ℂ the equalizer of degree-zero face pullbacks is precisely the
space of rational-valued functions on the coequalizer of the two maps
of Zariski connected components. The comparison commutes with pullback
for every simplicial map.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory Opposite
open OAI.NumberTheory.Transcendence.Betti
open StackMHS.Descent.SimplicialBetti
open scoped Simplicial

namespace StackMHS.Betti.ComponentEqualizer

/-- The connected component map of a finite-type complex scheme morphism. -/
abbrev onComponents {A B : SchFT ℂ} (f : A ⟶ B) :
    ConnectedComponents A.X → ConnectedComponents B.X :=
  f.hom.continuous.connectedComponentsMap

@[simp] theorem onComponents_id (A : SchFT ℂ) (x : ConnectedComponents A.X) :
    onComponents (𝟙 A) x = x := by
  obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe x
  rfl

@[simp] theorem onComponents_comp {A B C : SchFT ℂ} (f : A ⟶ B) (g : B ⟶ C)
    (x : ConnectedComponents A.X) :
    onComponents (f ≫ g) x = onComponents g (onComponents f x) := by
  obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe x
  rfl

/-- Singular H⁰ evaluated on the algebraic connected components. -/
def schemeValues (A : SchFT ℂ) :
    cohom ℚ (A.pt complexBasePoint) 0 ≃ₗ[ℚ] (ConnectedComponents A.X → ℚ) :=
  valueLinearEquiv.trans (LinearEquiv.funCongrLeft ℚ ℚ (complexComponents A).symm)

@[simp] theorem schemeValues_mk (A : SchFT ℂ) (a : cohom ℚ (A.pt complexBasePoint) 0)
    (x : A.pt complexBasePoint) :
    schemeValues A a (.mk x.val.support) = value x a := by
  change valueLinearEquiv (R := ℚ) a ((complexComponents A).symm
      (complexComponents A (.mk x))) = _
  rw [Equiv.symm_apply_apply]
  rfl

theorem schemeValues_pull {A B : SchFT ℂ} (f : A ⟶ B)
    (a : cohom ℚ (B.pt complexBasePoint) 0) (x : ConnectedComponents A.X) :
    schemeValues A (pullH ℚ (f.an complexBasePoint) 0 a) x =
      schemeValues B a (onComponents f x) := by
  obtain ⟨c, rfl⟩ := (complexComponents A).surjective x
  obtain ⟨x, rfl⟩ := ZerothHomotopy.mk_surjective c
  change schemeValues A _ (.mk x.val.support) =
    schemeValues B _ (.mk (f.an complexBasePoint x).val.support)
  rw [schemeValues_mk, schemeValues_mk]
  exact value_pull (f.an complexBasePoint) a x

variable (Z : SimplicialObject (SchFT ℂ))

/-- The algebraic components of a simplicial scheme, with both faces
from level one imposing the relation. -/
abbrev components : Type :=
  Function.Coequalizer (onComponents (Z.δ (0 : Fin 2))) (onComponents (Z.δ (1 : Fin 2)))

/-- A component of degree zero regarded up to the face relation. -/
abbrev mk : ConnectedComponents (Z _⦋0⦌).X → components Z :=
  Function.Coequalizer.mk _ _

theorem mk_surjective : Function.Surjective (mk Z) := Function.Coequalizer.mk_surjective _ _

instance finiteComponents : Finite (components Z) := by
  let e := complexComponents (Z _⦋0⦌)
  exact Finite.of_surjective _ ((mk_surjective Z).comp e.surjective)

theorem condition (x : ConnectedComponents (Z _⦋1⦌).X) :
    mk Z (onComponents (Z.δ (0 : Fin 2)) x) = mk Z (onComponents (Z.δ (1 : Fin 2)) x) :=
  Function.Coequalizer.condition _ _ x

variable {Z} {T U : SimplicialObject (SchFT ℂ)}

/-- Functoriality of components for simplicial maps. -/
def map (f : Z ⟶ T) : components Z → components T :=
  Function.Coequalizer.desc _ _ (mk T ∘ onComponents (f.app (op ⦋0⦌))) (by
    funext x
    have h (i : Fin 2) : Z.δ i ≫ f.app (op ⦋0⦌) = f.app (op ⦋1⦌) ≫ T.δ i :=
      f.naturality (SimplexCategory.δ i).op
    simp only [Function.comp_apply, ← onComponents_comp, h]
    rw [onComponents_comp, onComponents_comp]
    exact condition T (onComponents (f.app (op ⦋1⦌)) x))

@[simp] theorem map_mk (f : Z ⟶ T) (x : ConnectedComponents (Z _⦋0⦌).X) :
    map f (mk Z x) = mk T (onComponents (f.app (op ⦋0⦌)) x) := rfl

@[simp] theorem map_id (x : components Z) : map (𝟙 Z) x = x := by
  obtain ⟨x, rfl⟩ := mk_surjective Z x
  simp

@[simp] theorem map_comp (f : Z ⟶ T) (g : T ⟶ U) (x : components Z) :
    map (f ≫ g) x = map g (map f x) := by
  obtain ⟨x, rfl⟩ := mk_surjective Z x
  simp

variable (Z)

theorem face_iff (a : cohom ℚ ((Z _⦋0⦌).pt complexBasePoint) 0) :
    a ∈ faceEqualizer (SFT.anFunctor complexBasePoint) ℚ Z ↔
      schemeValues _ a ∘ onComponents (Z.δ (0 : Fin 2)) =
      schemeValues _ a ∘ onComponents (Z.δ (1 : Fin 2)) := by
  erw [mem_faceEqualizer]
  change pullH ℚ ((Z.δ (0 : Fin 2)).an complexBasePoint) 0 a =
    pullH ℚ ((Z.δ (1 : Fin 2)).an complexBasePoint) 0 a ↔ _
  rw [← (schemeValues (Z _⦋1⦌)).injective.eq_iff, funext_iff, funext_iff]
  exact forall_congr' (fun x => by rw [schemeValues_pull, schemeValues_pull]; rfl)

/-- Read off degree-zero simplicial classes on algebraic components. -/
def zeroMap : HB complexBasePoint ℚ Z 0 →ₗ[ℚ] (components Z → ℚ) where
  toFun a := Function.Coequalizer.desc _ _
    (schemeValues _ (restrictZero (SFT.anFunctor complexBasePoint) ℚ Z a))
    ((face_iff Z _).mp (equalizerEquiv (SFT.anFunctor complexBasePoint) ℚ Z a).property)
  map_add' a b := by
    funext x
    obtain ⟨x, rfl⟩ := mk_surjective Z x
    simp only [mk, Function.Coequalizer.desc_mk, Pi.add_apply, map_add]
    erw [map_add]
    rfl
  map_smul' r a := by
    funext x
    obtain ⟨x, rfl⟩ := mk_surjective Z x
    simp only [mk, Function.Coequalizer.desc_mk, Pi.smul_apply, map_smul, RingHom.id_apply]
    erw [map_smul]
    rfl

/-- Evaluation identifies H⁰ of the whole simplicial scheme with functions
on the algebraic coequalizer. -/
def zeroEquiv : HB complexBasePoint ℚ Z 0 ≃ₗ[ℚ] (components Z → ℚ) := by
  refine LinearEquiv.ofBijective (zeroMap Z) ⟨?_, ?_⟩
  · intro a b e
    apply restrictZero_injective (SFT.anFunctor complexBasePoint) ℚ Z
    apply (schemeValues (Z _⦋0⦌)).injective
    exact funext fun x => congrFun e (mk Z x)
  · intro u
    obtain ⟨a, ha⟩ := (schemeValues (Z _⦋0⦌)).surjective (u ∘ mk Z)
    have hm : a ∈ faceEqualizer (SFT.anFunctor complexBasePoint) ℚ Z := by
      rw [face_iff, ha]
      exact funext fun x => congrArg u (condition Z x)
    rw [← range_restrictZero] at hm
    obtain ⟨b, rfl⟩ := hm
    refine ⟨b, ?_⟩
    funext x
    obtain ⟨x, rfl⟩ := mk_surjective Z x
    exact congrFun ha x

@[simp] theorem zeroEquiv_mk (a : HB complexBasePoint ℚ Z 0)
    (x : ConnectedComponents (Z _⦋0⦌).X) :
    zeroEquiv Z a (mk Z x) = schemeValues _
      (restrictZero (SFT.anFunctor complexBasePoint) ℚ Z a) x := rfl

variable {Z}

/-- The canonical comparison intertwines simplicial pullback and
precomposition on the coequalizer. -/
theorem zeroEquiv_naturality (f : Z ⟶ T) (a : HB complexBasePoint ℚ T 0) (x : components Z) :
    zeroEquiv Z (pullB complexBasePoint ℚ 0 f a) x = zeroEquiv T a (map f x) := by
  obtain ⟨x, rfl⟩ := mk_surjective Z x
  rw [map_mk, zeroEquiv_mk, zeroEquiv_mk]
  erw [restrictZero_natural]
  exact schemeValues_pull (f.app (op ⦋0⦌)) _ x

end StackMHS.Betti.ComponentEqualizer
