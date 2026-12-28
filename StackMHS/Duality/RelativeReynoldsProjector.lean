module

public import StackMHS.Duality.RelativeReynoldsAbsolute

/-!
# The transfer projector for a cartesian simplicial pair

Use the zeroth proper étale face to transfer the pullback along the other
face. The two degree-two squares show this is a projector. Its compatibility
with the entire cone sequence follows from relative transfer and its
base-change law.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory Opposite StackMHS.Betti.FiniteTransfer
open scoped Simplicial

namespace StackMHS.Betti.SimplicialPair

variable {K : Type} [Field K] (s : K →+* ℂ) (i : ℤ)

/-- All transitions in the map of simplicial schemes are cartesian. -/
abbrev CartesianMap (X : Pair K) :=
  ∀ {m n : SimplexCategoryᵒᵖ} (f : m ⟶ n),
    IsPullback (X.hom.app m) (X.left.map f) (X.right.map f) (X.hom.app n)

variable {X : Pair K} (h : CartesianMap X) (hX : Cartesian X.right)

include h in
theorem face_square {p : ℕ} (j : Fin (p+2)) :
    IsPullback (X.hom.app (op ⦋p+1⦌)) (X.left.δ j) (X.right.δ j) (X.hom.app (op ⦋p⦌)) :=
  h (SimplexCategory.δ j).op

include h hX in
theorem cartesian_left : Cartesian X.left where
  proper p := by
    have := hX.proper p
    exact proper_of_cart (face_square h (0 : Fin (p+2)))
  etale p := by
    have := hX.etale p
    exact etale_of_cart (face_square h (0 : Fin (p+2)))
  cartesian {p} j := by
    refine IsPullback.of_right ?_ (X.left.δ_comp_δ (Fin.zero_le j)) (face_square h (0 : Fin (p+2)))
    rw [← (face_square h j.succ).w, ← (face_square h j).w]
    exact (face_square h (0 : Fin (p+3))).paste_horiz (hX.cartesian j)

theorem first_surjective (Y : SimplicialObject (SchFT K)) :
    Surjective (Y.δ (0 : Fin 2)).hom := by
  constructor
  intro x
  refine ⟨(Y.σ (0 : Fin 1)).hom x, ?_⟩
  exact congrArg (fun z => SFT.Hom.hom z x)
    (Y.δ_comp_σ_self' (i := (0 : Fin 1)) (j := 0) rfl)

def relTransfer (p : ℕ) :
    (relativeFunctor s i).obj (op (levels X _⦋p+1⦌)) ⟶
      (relativeFunctor s i).obj (op (levels X _⦋p⦌)) :=
  have := hX.proper p
  have := hX.etale p
  MHSCat.ofHom (relativeMorphism s (face_square h (0 : Fin (p+2))) i)

theorem relTransfer_leftInverse :
    (relativeFunctor s i).map ((levels X).δ (0 : Fin 2)).op ≫ relTransfer s i h hX 0 = 𝟙 _ := by
  have := hX.proper 0
  have := hX.etale 0
  have := first_surjective X.right
  exact relativeMorphism_pull s (face_square h (0 : Fin 2)) i

theorem relTransfer_face (j : Fin 2) :
    relTransfer s i h hX 0 ≫ (relativeFunctor s i).map ((levels X).δ j).op =
      (relativeFunctor s i).map ((levels X).δ j.succ).op ≫ relTransfer s i h hX 1 := by
  have := hX.proper 0
  have := hX.etale 0
  have := hX.proper 1
  have := hX.etale 1
  exact (relativeMorphism_baseChange s (face_square h (0 : Fin 2)) i
    (face_square h (0 : Fin 3)) ((levels X).δ j.succ).w ((levels X).δ j).w
    (hX.cartesian j) ((cartesian_left h hX).cartesian j)).symm

abbrev relProjector :=
  (relativeFunctor s i).map ((levels X).δ (1 : Fin 2)).op ≫ relTransfer s i h hX 0

theorem relProjector_invariant :
    relProjector s i h hX ≫ (relativeFunctor s i).map ((levels X).δ (0 : Fin 2)).op =
      relProjector s i h hX ≫ (relativeFunctor s i).map ((levels X).δ (1 : Fin 2)).op := by
  have k : (levels X).δ (0 : Fin 2).succ ≫ (levels X).δ (1 : Fin 2) =
      (levels X).δ (1 : Fin 2).succ ≫ (levels X).δ (1 : Fin 2) :=
    ((levels X).δ_comp_δ (le_refl (1 : Fin 2))).symm
  rw [relProjector, Category.assoc, Category.assoc, relTransfer_face, relTransfer_face,
    ← Category.assoc, ← Category.assoc, ← Functor.map_comp, ← op_comp, k, op_comp, Functor.map_comp]

theorem relProjector_fixed {D : MHSCat.{0}} (z : D ⟶ (relativeFunctor s i).obj (op (levels X _⦋0⦌)))
    (hz : z ≫ (relativeFunctor s i).map ((levels X).δ (0 : Fin 2)).op =
      z ≫ (relativeFunctor s i).map ((levels X).δ (1 : Fin 2)).op) :
    z ≫ relProjector s i h hX = z := by
  rw [relProjector, ← Category.assoc, ← hz, Category.assoc, relTransfer_leftInverse,
    Category.comp_id]

@[reassoc] theorem vertex_relProjector :
    vertex s i X ≫ relProjector s i h hX = vertex s i X :=
  relProjector_fixed s i h hX _ (vertex_condition s i X)

@[reassoc] theorem relProjector_idempotent :
    relProjector s i h hX ≫ relProjector s i h hX = relProjector s i h hX :=
  relProjector_fixed s i h hX _ (relProjector_invariant s i h hX)

@[reassoc] theorem relProjector_projection :
    relProjector s i h hX ≫ MHSCat.ofHom (relativeProjection s i (levels X _⦋0⦌).hom) =
      MHSCat.ofHom (relativeProjection s i (levels X _⦋0⦌).hom) ≫ absProjector s i hX := by
  have := hX.proper 0
  have := hX.etale 0
  have w : relTransfer s i h hX 0 ≫ MHSCat.ofHom (relativeProjection s i (levels X _⦋0⦌).hom) =
      MHSCat.ofHom (relativeProjection s i (levels X _⦋1⦌).hom) ≫ absTransfer s i hX 0 :=
    relativeMorphism_projection s (face_square h (0 : Fin 2)) i
  have t : (relativeFunctor s i).map ((levels X).δ (1 : Fin 2)).op ≫
      MHSCat.ofHom (relativeProjection s i (levels X _⦋1⦌).hom) =
      MHSCat.ofHom (relativeProjection s i (levels X _⦋0⦌).hom) ≫ absFace s i X.right 1 :=
    relativeProjection_natural s i _ _ _ _ ((levels X).δ (1 : Fin 2)).w
  erw [relProjector, Category.assoc, w, ← Category.assoc, t, Category.assoc]

@[reassoc] theorem delta_relProjector {j : ℤ} (e : i + 1 = j) :
    MHSCat.ofHom (relativeDelta s i (levels X _⦋0⦌).hom e) ≫ relProjector s j h hX =
      absProjector s i (cartesian_left h hX) ≫
        MHSCat.ofHom (relativeDelta s i (levels X _⦋0⦌).hom e) := by
  have := hX.proper 0
  have := hX.etale 0
  have := (cartesian_left h hX).proper 0
  have := (cartesian_left h hX).etale 0
  have w : MHSCat.ofHom (relativeDelta s i (levels X _⦋1⦌).hom e) ≫ relTransfer s j h hX 0 =
      absTransfer s i (cartesian_left h hX) 0 ≫
        MHSCat.ofHom (relativeDelta s i (levels X _⦋0⦌).hom e) :=
    relativeMorphism_delta s (face_square h (0 : Fin 2)) i e
  have t : MHSCat.ofHom (relativeDelta s i (levels X _⦋0⦌).hom e) ≫
      (relativeFunctor s j).map ((levels X).δ (1 : Fin 2)).op =
      absFace s i X.left 1 ≫ MHSCat.ofHom (relativeDelta s i (levels X _⦋1⦌).hom e) :=
    relativeDelta_natural s i _ _ _ _ ((levels X).δ (1 : Fin 2)).w e
  erw [relProjector, ← Category.assoc, t, Category.assoc, w, absProjector, Category.assoc]
  rfl

end StackMHS.Betti.SimplicialPair
