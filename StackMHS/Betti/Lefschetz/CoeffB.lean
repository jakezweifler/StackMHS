/-
Adapted from OpenAI, openai/math, Apache License 2.0.
Revision 25d68c071b4859f800ddbe07a3d51f37830104d2.
Source lean/OAI/NumberTheory/Transcendence/Lefschetz/CoeffB.lean.
StackMHS port to Lean 4.36.0. Updated sibling imports.
-/
module

public import StackMHS.Geometry.Along.Betti
public import StackMHS.Betti.Lefschetz.HBFinite

/-! # Change of coefficients in Betti cohomology along a ring homomorphism -/

@[expose] public section
noncomputable section

open AlgebraicGeometry CategoryTheory

namespace OAI.NumberTheory.Transcendence.Cell

variable {S T : Scheme.{0}} (X : Cell (SFT S)) (s : S.pt ℂ) (i : ℤ)

variable {A B C : Type} [CommRing A] [CommRing B] [CommRing C]

/-- Change of coefficients (semilinear). -/
abbrev coeffB (f : A →+* B) : X.HB s A i →ₛₗ[f] X.HB s B i :=
  X.coeffS (SFT.anFunctor s) i f

lemma coeffB_apply (f : A →+* B) (x) :
    X.coeffB s i f x = X.postS (SFT.anFunctor s) i f.toAddMonoidHom x := rfl

lemma coeffB_id (x) :
    X.coeffB s i (RingHom.id A) x = x :=
  DFunLike.congr_fun (X.postS_id _ _) x

lemma coeffB_comp (g : B →+* C) (f : A →+* B) (x) :
    X.coeffB s i (g.comp f) x = X.coeffB s i g (X.coeffB s i f x) :=
  X.postS_comp_apply _ _ g.toAddMonoidHom f.toAddMonoidHom x

lemma coeffB_algebraMap (A B : Type) [CommRing A] [CommRing B] [Algebra A B] (x) :
    X.coeffB s i (algebraMap A B) x = X.castB s i A B x := rfl

lemma coeffB_castB_int (f : A →+* B) (x) :
    X.coeffB s i f (X.castB s i ℤ A x) = X.castB s i ℤ B x := by
  rw [← coeffB_algebraMap, ← coeffB_comp,
    Subsingleton.elim (f.comp (algebraMap ℤ A)) (algebraMap ℤ B), coeffB_algebraMap]

variable {X}

lemma coeffB_pullB {Y : Cell (SFT S)} (f : X ⟶ Y) (r : A →+* B) (x) :
    X.coeffB s i r (pullB s A i f x) = pullB s B i f (Y.coeffB s i r x) :=
  postS_pullS _ i r.toAddMonoidHom f x

variable {s}

lemma Along.coeffB_pullB {Y : Cell (SFT T)} {t : T.pt ℂ} {u : S ⟶ T}
    (h : u.pt s = t) (f : Along X Y u) (r : A →+* B) (x) :
    X.coeffB s i r (f.pullB A i h x) = f.pullB B i h (Y.coeffB t i r x) :=
  f.postS_pullB i h r.toAddMonoidHom x

end OAI.NumberTheory.Transcendence.Cell
