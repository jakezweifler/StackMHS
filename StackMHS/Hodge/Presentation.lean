module

public import StackMHS.Hodge.GroupoidRestriction
public import StackMHS.Geometry.Presentation

/-!
# Rational mixed Hodge structures on localized presentations

In each degree the geometric cohomology of the nerve gives a
contravariant functor on SFT groupoid presentations. It takes fully
faithful smooth covers and split refinements to isomorphisms. Hence
the functor descends along the localization of presentations, preserving
the original groups and pullback maps. Isomorphisms there give canonical
comparisons for specified changes of presentation. A general stack still
requires a geometric presentation and a link to its intrinsic cohomology.
-/

@[expose] public noncomputable section

open CategoryTheory Opposite AlgebraicGeometry Stacks.Groupoids
open StackMHS.Descent.Groupoid

namespace StackMHS

variable {K : Type} [Field K] (s : K →+* ℂ) (i : ℤ)

namespace GroupoidBetti

variable {G H : GroupoidScheme (Sp K)} [IsSFT G.objects.hom] [IsSFT G.arrows.hom]
    [IsSFT H.objects.hom] [IsSFT H.arrows.hom] {f g : GroupoidScheme.Hom G H}

/-- 2-isomorphic homomorphisms give equal mixed Hodge morphisms. -/
theorem pull_eq_of_twoIso (α : TwoIso f g) : pull s i f = pull s i g :=
  MHS.Hom.ext (pullB_eq_of_twoIso (Sp.pt s) ℚ i α)

theorem isIso_pull_of_section (f : GroupoidScheme.Hom G H)
    (hf : ∀ T, (f.evaluation T).FullyFaithful)
    (b : H.objects ⟶ G.objects) (h : b ≫ f.mapObjects = 𝟙 _) :
    IsIso (pull s i f) :=
  MHSCat.isIso_of_bijective _
    (bijective_nerveMap_of_section f (Sp.pt s) ℚ i hf b h)

theorem isIso_pull_of_morita (f : GroupoidScheme.Hom G H)
    (hf : ∀ T, (f.evaluation T).FullyFaithful)
    [Smooth (reach f).left] [Surjective (reach f).left] :
    IsIso (pull s i f) :=
  MHSCat.isIso_of_bijective _ (bijective_of_morita f (Sp.pt s) ℚ i hf)

/-- The geometric pullback itself realizes the smooth Morita comparison. -/
def moritaIso (f : GroupoidScheme.Hom G H) (hf : ∀ T, (f.evaluation T).FullyFaithful)
    [Smooth (reach f).left] [Surjective (reach f).left] :
    cohomology s i H ≅ cohomology s i G :=
  @asIso _ _ _ _ (pull s i f) (isIso_pull_of_morita s i f hf)

@[simp] theorem moritaIso_hom (f : GroupoidScheme.Hom G H)
    (hf : ∀ T, (f.evaluation T).FullyFaithful)
    [Smooth (reach f).left] [Surjective (reach f).left] :
    (moritaIso s i f hf).hom = pull s i f := rfl

end GroupoidBetti

namespace Presentation

open GroupoidBetti

variable {P Q : Presentation (Sp K)}

/-- Contravariant cohomology of SFT groupoids with their homomorphisms. -/
def nerveCohomology : Presentation (Sp K) ⥤ (MHSCat.{0})ᵒᵖ where
  obj P := op (cohomology s i P.groupoid)
  map f := (pull s i (hom f)).op
  map_id P := Quiver.Hom.unop_inj (pull_id s i (hom (𝟙 P)) rfl rfl)
  map_comp f g := Quiver.Hom.unop_inj (pull_comp s i (hom f) (hom g) (hom (f ≫ g)) rfl rfl)

theorem inverts : (refinements (Sp K)).IsInvertedBy (nerveCohomology s i) := by
  rintro P Q f ⟨⟨hf⟩, h⟩
  have hi : IsIso (pull s i (hom f)) := by
    rcases h with ⟨hs, ht⟩ | ⟨b, hb⟩
    · exact isIso_pull s i (hom f) hf
    · exact isIso_pull_of_section s i (hom f) hf b hb
  exact (inferInstance : IsIso (pull s i (hom f)).op)

/-- The unique extension along the localization, in opposite variance. -/
def localizedOp : Localized (Sp K) ⥤ (MHSCat.{0})ᵒᵖ :=
  Localization.Construction.lift (nerveCohomology s i) (inverts s i)

theorem localizedOp_fac : project (Sp K) ⋙ localizedOp s i = nerveCohomology s i :=
  Localization.Construction.fac _ _

theorem localizedOp_unique (F : Localized (Sp K) ⥤ (MHSCat.{0})ᵒᵖ)
    (h : project (Sp K) ⋙ F = nerveCohomology s i) : F = localizedOp s i :=
  Localization.Construction.uniq F _ (h.trans (localizedOp_fac s i).symm)

/-- Cohomology descends to the localization of presentations. -/
def localized : (Localized (Sp K))ᵒᵖ ⥤ MHSCat.{0} := (localizedOp s i).leftOp

@[simp] theorem localized_obj (P : Presentation (Sp K)) :
    (localized s i).obj (op ((project _).obj P)) = cohomology s i P.groupoid := rfl

theorem localized_map (f : P ⟶ Q) :
    (localized s i).map ((project _).map f).op = pull s i (hom f) := by
  have e : (localizedOp s i).map ((project _).map f) = (nerveCohomology s i).map f :=
    eq_of_heq (Functor.hcongr_hom (localizedOp_fac s i) f)
  exact congrArg Quiver.Hom.unop e

/-- A morphism represented by a zigzag induces a genuine MHS map. -/
def pullback (f : (project _).obj P ⟶ (project _).obj Q) :
    cohomology s i Q.groupoid ⟶ cohomology s i P.groupoid :=
  (localized s i).map f.op

@[simp] theorem pullback_project (f : P ⟶ Q) :
    pullback s i ((project _).map f) = pull s i (hom f) := localized_map s i f

@[simp] theorem pullback_id (P : Presentation (Sp K)) :
    pullback s i (𝟙 ((project _).obj P)) = 𝟙 _ :=
  (localized s i).map_id _

theorem pullback_comp {R : Presentation (Sp K)}
    (f : (project _).obj P ⟶ (project _).obj Q) (g : (project _).obj Q ⟶ (project _).obj R) :
    pullback s i (f ≫ g) = pullback s i g ≫ pullback s i f :=
  (localized s i).map_comp g.op f.op

/-- Change of presentation along a specified isomorphism in the localization. -/
def compare (e : (project _).obj P ≅ (project _).obj Q) :
    cohomology s i Q.groupoid ≅ cohomology s i P.groupoid :=
  (localized s i).mapIso e.op

theorem compare_trans {R : Presentation (Sp K)} (e : (project _).obj P ≅ (project _).obj Q)
    (d : (project _).obj Q ≅ (project _).obj R) :
    compare s i (e ≪≫ d) = compare s i d ≪≫ compare s i e :=
  Iso.ext (pullback_comp s i e.hom d.hom)

end Presentation
end StackMHS
