module

public import StackMHS.Geometry.OpenPair
public import StackMHS.Hodge.ProperPair

/-!
# Extension by zero on compactly supported cohomology

An inclusion of opens in one proper ambient changes the closed part of the
pair contravariantly. Proper excision on dense refinements identifies this
construction with the map from every representative of the open immersion.
This yields covariant functoriality in rational mixed Hodge structures.
-/

set_option linter.concreteInstances false

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory Opposite OAI.NumberTheory.Transcendence

namespace StackMHS

open Betti Compactification

variable {K : Type} [Field K] [Geo.Mixed] (s : K →+* ℂ) (i : ℤ)
    {U V W : SchFT K} [Nonempty (Compactification U)]
    [Nonempty (Compactification V)] [Nonempty (Compactification W)]

namespace ProperPair

variable {M : ProperPair W} {N : ProperPair V} {L : ProperPair U}

/-- Relative pullback transported to compactly supported groups. -/
def induced (f : N.arrow ⟶ L.arrow) : compactSupport s i U ⟶ compactSupport s i V :=
  (L.supportIso s i).hom ≫
    (relativeFunctor s i).map (X := op L.arrow) (Y := op N.arrow) f.op ≫
    (N.supportIso s i).inv

theorem induced_comp (f : M.arrow ⟶ N.arrow) (g : N.arrow ⟶ L.arrow) :
    induced s i (f ≫ g) = induced s i g ≫ induced s i f := by
  unfold induced
  rw [show (f ≫ g).op = g.op ≫ f.op from rfl, Functor.map_comp]
  simp only [Category.assoc, Iso.inv_hom_id_assoc]

theorem induced_proper (g : V ⟶ U) [IsProper g.hom] (f : N.arrow ⟶ L.arrow)
    (e : N.j ≫ f.right = g ≫ L.j) :
    induced s i f = properPull s i g := by
  unfold induced
  rw [← Category.assoc, ← supportIso_natural s i g f e, Category.assoc,
    Iso.hom_inv_id, Category.comp_id]

theorem induced_id {P : ProperPair V} (f : N.arrow ⟶ P.arrow)
    (e : N.j ≫ f.right = P.j) : induced s i f = 𝟙 _ := by
  unfold induced
  rw [← Category.assoc, supportIso_compare s i N P f e, Iso.hom_inv_id]

variable {u : U ⟶ V} [IsOpenImmersion u.hom] {f : N.arrow ⟶ L.arrow}

/-- Factor through the restriction in any dense refinement of the ambient
model. The two changes of proper pair induce identity maps. -/
theorem induced_refine (hf : Represents u f) {A : Compactification V} (a : A ⟶ N.dense) :
    induced s i f = induced s i (restriction u A.j) := by
  let m := fromDense N a
  have hm : Represents (𝟙 V) m := represents_fromDense N a
  have hk : Represents u (m ≫ f) := by
    have e := hm.comp hf
    rwa [Category.comp_id] at e
  let b := openMap (u ≫ A.j) L (m ≫ f).right hk.preimage.le
  have eq : restriction u A.j ≫ b = m ≫ f := by
    apply arrow_ext (M := fromOpen A.j) (N := L)
    exact Category.id_comp _
  have h₁ : induced s i b = 𝟙 _ := induced_id s i b hk.comm
  have h₂ : induced s i m = 𝟙 _ :=
    induced_id s i m (by simpa only [Category.id_comp] using hm.comm)
  have e := congrArg (fun k : (fromOpen A.j).arrow ⟶ L.arrow => induced s i k) eq
  rw [induced_comp, induced_comp, h₁, h₂, Category.id_comp, Category.comp_id] at e
  exact e.symm

theorem induced_unique {N' : ProperPair V} {L' : ProperPair U} {f' : N'.arrow ⟶ L'.arrow}
    (hf : Represents u f) (hf' : Represents u f') : induced s i f = induced s i f' :=
  (induced_refine s i hf (first N.dense N'.dense)).trans
    (induced_refine s i hf' (second N.dense N'.dense)).symm

end ProperPair

namespace Betti

open ProperPair

/-- Extension by zero along an open immersion. -/
def openPush (u : U ⟶ V) [IsOpenImmersion u.hom] :
    compactSupport s i U ⟶ compactSupport s i V :=
  induced s i (restriction u (Classical.arbitrary (Compactification V)).j)

theorem openPush_eq (u : U ⟶ V) [IsOpenImmersion u.hom] {N : ProperPair V} {L : ProperPair U}
    {f : N.arrow ⟶ L.arrow} (hf : Represents u f) : openPush s i u = induced s i f :=
  induced_unique s i (represents_restriction u _) hf

/-- Compute extension by zero on any compatible pair of models. -/
@[reassoc] theorem openPush_model (u : U ⟶ V) [IsOpenImmersion u.hom]
    {N : ProperPair V} {L : ProperPair U} {f : N.arrow ⟶ L.arrow} (hf : Represents u f) :
    openPush s i u ≫ (N.supportIso s i).hom =
      (L.supportIso s i).hom ≫ (relativeFunctor s i).map f.op := by
  rw [openPush_eq s i u hf, induced, Category.assoc, Category.assoc, Iso.inv_hom_id,
    Category.comp_id]

@[simp] theorem openPush_id (U : SchFT K) [Nonempty (Compactification U)] :
    openPush s i (𝟙 U) = 𝟙 _ := by
  unfold openPush
  apply ProperPair.induced_id
  exact (Category.comp_id _).trans (Category.id_comp _).symm

theorem openPush_comp (u : U ⟶ V) (v : V ⟶ W) [IsOpenImmersion u.hom]
    [IsOpenImmersion v.hom] :
    openPush s i (u ≫ v) = openPush s i u ≫ openPush s i v := by
  let A := Classical.arbitrary (Compactification W)
  have h := (represents_restriction v A.j).comp (represents_restriction u (v ≫ A.j))
  rw [openPush_eq s i _ h, induced_comp, openPush_eq s i u (represents_restriction u (v ≫ A.j))]
  rfl

end Betti
end StackMHS
