module

public import StackMHS.Descent.AtlasCocycle

/-!
# A geometric cocycle criterion for diagrams of schemes

The hypotheses only concern the actual diagrams, their projections at the
common vertex, and presentation of the indicated rows by smooth surjective
Čech nerves. There is no cohomology or mixed Hodge hypothesis. In particular
the theorem applies when all the rows are presented by surjective étale maps.
Producing such diagrams from the atlases of a given stack is separate.
-/

@[expose] public noncomputable section

open CategoryTheory Opposite AlgebraicGeometry
open SimplicialObject.Augmented (drop point)
open scoped Simplicial

namespace StackMHS.Descent.Trisimplicial

open Bisimplicial (changeAug changeExchange comparisonS transferS)

variable {S : Scheme.{0}}

/-- Presentation by the Čech nerve of a smooth surjection. Any choice of
the SFT schemes representing the Čech powers is allowed. -/
def SmoothCech (A : SimplicialObject.Augmented (SFT S)) : Prop :=
  ∃ p : Arrow (SFT S), Surjective p.hom.hom ∧ Smooth p.hom.hom ∧
    Nonempty (A ≅ p.augmentedCechNerve)

theorem SmoothCech.of_smooth {A : SimplicialObject.Augmented (SFT S)}
    (p : Arrow (SFT S)) [Surjective p.hom.hom] [Smooth p.hom.hom]
    (e : A ≅ p.augmentedCechNerve) : SmoothCech A :=
  ⟨p, inferInstance, inferInstance, ⟨e⟩⟩

theorem SmoothCech.of_etale {A : SimplicialObject.Augmented (SFT S)}
    (p : Arrow (SFT S)) [Surjective p.hom.hom] [Etale p.hom.hom]
    (e : A ≅ p.augmentedCechNerve) : SmoothCech A :=
  SmoothCech.of_smooth p e

/-- Every row of the family presents a smooth surjective Čech cover. -/
def SmoothRows (X : Rows (SFT S)) : Prop := ∀ i : ℕ, SmoothCech (X _⦋i⦌)

theorem SmoothCech.bijective {A : SimplicialObject.Augmented (SFT S)}
    (h : SmoothCech A) (s : S.pt ℂ) (R : Type) [Ring R] (a : ℤ) :
    Function.Bijective (SimplicialBetti.comparisonS (SFT.anFunctor s) R a A) := by
  obtain ⟨p, _, _, ⟨e⟩⟩ := h
  exact SchemeDescent.bijective_of_smooth s R a A p e

theorem SmoothRows.bijective {X : Rows (SFT S)}
    (h : SmoothRows X) (s : S.pt ℂ) (R : Type) [Ring R] (a : ℤ) :
    Function.Bijective (comparisonS (SFT.anFunctor s) R a X) :=
  Bisimplicial.bijective_comparisonS _ R a X fun i b => (h i).bijective s R b

variable (s : S.pt ℂ) (R : Type) [Ring R] (a : ℤ)

/-- Comparison via two compatible families of smooth scheme covers.
Its map is independent of proofs and of the row presentations used
to establish smooth Čech descent. -/
def smoothTransfer (X Z : Rows (SFT S)) (e : (X ⋙ drop).flip ≅ Z ⋙ drop)
    (hx : SmoothRows X) (hz : SmoothRows Z) :
    SimplicialBetti.HB s R (Z ⋙ point) a ≃ₗ[R] SimplicialBetti.HB s R (X ⋙ point) a :=
  transferS X Z e (SFT.anFunctor s) R a (hx.bijective s R a) (hz.bijective s R a)

theorem smoothTransfer_symm (X Z : Rows (SFT S)) (e : (X ⋙ drop).flip ≅ Z ⋙ drop)
    (hx : SmoothRows X) (hz : SmoothRows Z) :
    (smoothTransfer s R a X Z e hx hz).symm =
      smoothTransfer s R a Z X (Bisimplicial.reverse X Z e) hz hx :=
  Bisimplicial.transferS_symm X Z e (SFT.anFunctor s) R a
    (hx.bijective s R a) (hz.bijective s R a)

/-- Naturality for morphisms of the two comparison diagrams. -/
theorem smoothTransfer_natural {X Y X' Y' : Rows (SFT S)}
    (e : (X ⋙ drop).flip ≅ Y ⋙ drop) (e' : (X' ⋙ drop).flip ≅ Y' ⋙ drop)
    (f : X ⟶ X') (g : Y ⟶ Y')
    (h : (flipFunctor _ _ _).map (Functor.whiskerRight f drop) ≫ e'.hom =
      e.hom ≫ Functor.whiskerRight g drop)
    (hx : SmoothRows X) (hy : SmoothRows Y) (hx' : SmoothRows X') (hy' : SmoothRows Y')
    (y : SimplicialBetti.HB s R (Y' ⋙ point) a) :
    SimplicialBetti.pullB s R a (Functor.whiskerRight f point)
      (smoothTransfer s R a X' Y' e' hx' hy' y) =
      smoothTransfer s R a X Y e hx hy
        (SimplicialBetti.pullB s R a (Functor.whiskerRight g point) y) :=
  Bisimplicial.transferS_natural (SFT.anFunctor s) R a e e' f g h
    (hx.bijective s R a) (hy.bijective s R a) (hx'.bijective s R a) (hy'.bijective s R a) y

variable (T U : Cube (SFT S)) (e : (T ⋙ drop).flip ≅ U ⋙ drop)
    (X Z : Rows (SFT S))
    (x : ((T ⋙ point) ⋙ drop).flip ≅ X ⋙ drop)
    (z : ((U ⋙ point) ⋙ drop).flip ≅ Z ⋙ drop)
    (q : X ⋙ point ⟶ Z ⋙ point)
    (h : VertexCommutes T U e X Z x z q)
    (ht : SmoothRows (T ⋙ point)) (hx : SmoothRows X)
    (hu : SmoothRows (U ⋙ point)) (hz : SmoothRows Z)
    (hp : SmoothRows (changeAug point T)) (hb : SmoothRows (changeAug point U))
    (hw : ∀ i j : ℕ, SmoothCech (((T ⋙ drop) _⦋i⦌) _⦋j⦌))

include h hw in
/-- The geometric cocycle over three smooth or étale presentations.
The two occurrences of the third atlas are related by q, typically
the identity or a change of representatives. -/
theorem smoothTransfer_cocycle :
    (smoothTransfer s R a (T ⋙ point) X x ht hx).toLinearMap.comp
      (SimplicialBetti.pullB s R a q) =
    (smoothTransfer s R a (changeAug point T) (changeAug point U) (changeExchange point T U e)
      hp hb).toLinearMap.comp (smoothTransfer s R a (U ⋙ point) Z z hu hz).toLinearMap :=
  transfer_cocycle (SFT.anFunctor s) R a T U e X Z x z q h
    (ht.bijective s R a) (hx.bijective s R a) (hu.bijective s R a)
    (hz.bijective s R a) (hp.bijective s R a) (hb.bijective s R a)
    (fun i j b => (hw i j).bijective s R b)

include h ht hx hu hz hp hb hw in
/-- A morphism between the two versions of the third atlas, subject to
the vertex compatibility above, necessarily induces an isomorphism.
No invertibility of the simplicial map itself is required. -/
theorem bijective_pullB :
    Function.Bijective (SimplicialBetti.pullB s R a q) := by
  let d := smoothTransfer s R a (T ⋙ point) X x ht hx
  let f := smoothTransfer s R a (U ⋙ point) Z z hu hz
  let g := smoothTransfer s R a (changeAug point T) (changeAug point U)
    (changeExchange point T U e) hp hb
  have he : SimplicialBetti.pullB s R a q = ((f.trans g).trans d.symm).toLinearMap := by
    apply LinearMap.ext
    intro y
    apply d.injective
    exact (DFunLike.congr_fun
      (smoothTransfer_cocycle s R a T U e X Z x z q h ht hx hu hz hp hb hw) y).trans
        (d.apply_symm_apply (g (f y))).symm
  rw [he]
  exact ((f.trans g).trans d.symm).bijective

include h ht hx hu hz hp hb hw in
/-- Any two compatible maps of the third presentation induce the same
map on singular cohomology. -/
theorem pullB_independent (q' : X ⋙ point ⟶ Z ⋙ point)
    (h' : VertexCommutes T U e X Z x z q') :
    SimplicialBetti.pullB s R a q = SimplicialBetti.pullB s R a q' := by
  apply LinearMap.ext
  intro y
  apply (smoothTransfer s R a (T ⋙ point) X x ht hx).injective
  exact DFunLike.congr_fun
    ((smoothTransfer_cocycle s R a T U e X Z x z q h ht hx hu hz hp hb hw).trans
      (smoothTransfer_cocycle s R a T U e X Z x z q' h' ht hx hu hz hp hb hw).symm) y

end StackMHS.Descent.Trisimplicial
