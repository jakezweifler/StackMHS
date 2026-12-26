module

public import StackMHS.Geometry.LocalizationMap
public import StackMHS.Hodge.Localization

/-!
# The canonical connecting homomorphism of localization

The boundary of a triple is natural in maps of triples. Transporting
this identity across proper excision proves invariance under all changes
of compactification and naturality for compatible proper maps between
open-closed decompositions.
-/

set_option linter.concreteInstances false

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory Opposite OAI.NumberTheory.Transcendence

namespace StackMHS

open Betti Compactification

variable {K : Type} [Field K] [Geo.Mixed] (s : K →+* ℂ)
    {Z T X Y U V : SchFT K} {A : Compactification X} {B : Compactification Y}
    {f : X ⟶ Y} [IsProper f.hom] (l : Extension A B f)
    {z : Z ⟶ X} {t : T ⟶ Y} [IsClosedImmersion z.hom] [IsClosedImmersion t.hom]
    (g : Z ⟶ T) (w : z ≫ f = g ≫ t)

namespace Compactification.Localization

def innerPull (i : ℤ) : relativeObj s (inner B t) i ⟶ relativeObj s (inner A z) i :=
  (relativeFunctor s i).map (X := op (Arrow.mk (inner B t))) (Y := op (Arrow.mk (inner A z)))
    (innerMap l g w).op

def outerPull (i : ℤ) : relativeObj s (outer B t) i ⟶ relativeObj s (outer A z) i :=
  (relativeFunctor s i).map (X := op (Arrow.mk (outer B t))) (Y := op (Arrow.mk (outer A z)))
    (outerMap l g w).op

omit [Geo.Mixed] in
private theorem squares {D E F D' E' F' : MHSCat.{0}}
    {a : D ⟶ E} {b : E ⟶ F} {a' : D' ⟶ E'} {b' : E' ⟶ F'}
    {x : D ⟶ D'} {y : E ⟶ E'} {z : F ⟶ F'}
    (hx : x ≫ a' = a ≫ y) (hy : b ≫ z = y ≫ b') :
    x ≫ a' ≫ b' = (a ≫ b) ≫ z := by
  rw [← Category.assoc, hx, Category.assoc, Category.assoc, hy]

theorem triple_natural {i j : ℤ} (e : i + 1 = j) :
    innerPull s l g w i ≫ Triple.connecting s (inner A z) (outer A z) e =
      Triple.connecting s (inner B t) (outer B t) e ≫ outerPull s l g w j := by
  let p := MHSCat.ofHom (singularPull s i (unionMap l g w))
  have h₁ : innerPull s l g w i ≫ MHSCat.ofHom (relativeProjection s i (inner A z)) =
      MHSCat.ofHom (relativeProjection s i (inner B t)) ≫ p :=
    relativeProjection_natural s i (inner A z) (inner B t) (unionMap l g w)
      l.boundaryMap (inner_unionMap l g w).symm
  have h₂ : MHSCat.ofHom (relativeDelta s i (outer B t) e) ≫ outerPull s l g w j =
      p ≫ MHSCat.ofHom (relativeDelta s i (outer A z) e) :=
    relativeDelta_natural s i (outer A z) (outer B t) l.map (unionMap l g w)
      (unionMap_outer l g w) e
  exact squares h₁ h₂

variable [IsProper g.hom]

theorem excisionIso_natural (i : ℤ) :
    innerPull s l g w i ≫ (excisionIso s A z i).hom =
      (excisionIso s B t i).hom ≫ (closedExtension l g w).pull s i := by
  have eq := (relativeFunctor s i).map_comp (innerMap l g w).op (excisionMap A z).op
  rw [show (innerMap l g w).op ≫ (excisionMap A z).op =
      (excisionMap A z ≫ innerMap l g w).op from rfl, excision_natural] at eq
  exact eq.symm.trans ((relativeFunctor s i).map_comp
    (excisionMap B t).op (closedExtension l g w).pair.op)

variable [Nonempty (Compactification Z)] [Nonempty (Compactification T)]

theorem closedIso_natural (i : ℤ) :
    properPull s i g ≫ (closedIso s A z i).hom =
      (closedIso s B t i).hom ≫ innerPull s l g w i := by
  apply (cancel_mono (excisionIso s A z i).hom).mp
  unfold closedIso
  simp only [Iso.trans_hom, Iso.symm_hom, Category.assoc, Iso.inv_hom_id, Category.comp_id,
    excisionIso_natural, Iso.inv_hom_id_assoc]
  exact properPull_model s i (closedExtension l g w)

variable {u : U ⟶ X} {v : V ⟶ Y} [IsOpenImmersion u.hom] [IsOpenImmersion v.hom]
    (q : U ⟶ V) [IsProper q.hom] (r : u ≫ f = q ≫ v)
    (h : Set.range z.hom = (Set.range u.hom)ᶜ) (k : Set.range t.hom = (Set.range v.hom)ᶜ)
    [Nonempty (Compactification U)] [Nonempty (Compactification V)]

include r in
omit [IsProper g.hom] [Nonempty (Compactification Z)] [Nonempty (Compactification T)] in
theorem openIso_natural (i : ℤ) :
    properPull s i q ≫ (openIso s A z u h i).hom =
      (openIso s B t v k i).hom ≫ outerPull s l g w i := by
  have e : (u ≫ A.j) ≫ l.map = q ≫ v ≫ B.j := by
    rw [Category.assoc, l.comm, ← Category.assoc, r, Category.assoc]
  exact ProperPair.supportIso_natural s i (M := openModel A z u h) (N := openModel B t v k)
    q (outerMap l g w) e

include l w r in
theorem connecting_natural {i j : ℤ} (e : i + 1 = j) :
    properPull s i g ≫ connecting s A z u h e =
      connecting s B t v k e ≫ properPull s j q := by
  apply (cancel_mono (openIso s A z u h j).hom).mp
  rw [Category.assoc, Category.assoc, connecting_openIso, openIso_natural s l g w q r h k,
    ← Category.assoc, closedIso_natural s l g w, Category.assoc, triple_natural,
    ← Category.assoc, ← connecting_openIso s B t v k e, Category.assoc]

section Model

variable (z : Z ⟶ X) [IsClosedImmersion z.hom] (u : U ⟶ X) [IsOpenImmersion u.hom]
    (h : Set.range z.hom = (Set.range u.hom)ᶜ)

theorem connecting_change {A B : Compactification X} (a : A ⟶ B)
    {i j : ℤ} (e : i + 1 = j) :
    connecting s A z u h e = connecting s B z u h e := by
  have E := connecting_natural s a.extension (𝟙 Z)
    (show z ≫ 𝟙 X = 𝟙 Z ≫ z by simp) (𝟙 U)
    (show u ≫ 𝟙 X = 𝟙 U ≫ u by simp) h h e
  simpa only [properPull_id, Category.id_comp, Category.comp_id] using E

theorem connecting_eq (A B : Compactification X) {i j : ℤ} (e : i + 1 = j) :
    connecting s A z u h e = connecting s B z u h e :=
  (connecting_change s z u h (first A B) e).symm.trans
    (connecting_change s z u h (second A B) e)

end Model
end Compactification.Localization

namespace Betti

open Compactification.Localization

variable [Nonempty (Compactification X)] [Nonempty (Compactification Y)]
    [Nonempty (Compactification Z)] [Nonempty (Compactification T)]
    [Nonempty (Compactification U)] [Nonempty (Compactification V)]
    {u : U ⟶ X} {v : V ⟶ Y} [IsOpenImmersion u.hom] [IsOpenImmersion v.hom]

/-- Every compactification gives the same localization map. -/
theorem localizationDelta_model (A : Compactification X)
    (h : Set.range z.hom = (Set.range u.hom)ᶜ) {i j : ℤ} (e : i + 1 = j) :
    localizationDelta s u z h e = connecting s A z u h e := connecting_eq s z u h _ A e

variable [IsProper g.hom] (q : U ⟶ V) [IsProper q.hom]

include w in
/-- Naturality for proper maps of decompositions. -/
theorem localizationDelta_natural (r : u ≫ f = q ≫ v)
    (h : Set.range z.hom = (Set.range u.hom)ᶜ) (k : Set.range t.hom = (Set.range v.hom)ᶜ)
    {i j : ℤ} (e : i + 1 = j) :
    properPull s i g ≫ localizationDelta s u z h e =
      localizationDelta s v t k e ≫ properPull s j q := by
  let A₀ := Classical.arbitrary (Compactification X)
  let B := Classical.arbitrary (Compactification Y)
  rw [localizationDelta_model s (graphClosure A₀ B f), localizationDelta_model s B]
  exact connecting_natural s (graphSecond A₀ B f) g w q r h k e

end Betti
end StackMHS
