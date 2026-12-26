module

public import StackMHS.Hodge.Singular
public import StackMHS.Betti.Excision

/-!
# Relative cohomology as a functor, localization and excision

A pair is an arrow of schemes D → X. Its cohomology is that of the
mapping fiber of singular pullback. The rational excision theorem suffices
to identify two such mixed Hodge structures, since strictness supplies
the filtered inverse. The proper case allows a closed subscheme supported
on the inverse image of the original boundary. It need not carry the
scheme structure of the fiber product.
-/

set_option linter.concreteInstances false

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Opposite OAI.NumberTheory.Transcendence
open OAI.NumberTheory.Transcendence.Betti

namespace StackMHS.Betti

variable {K : Type} [Field K] [Geo.Mixed] (s : K →+* ℂ) (i : ℤ)
    {X Y Z D E G : SchFT K}

theorem relativePull_id (u : D ⟶ X) :
    relativePull s i u u (𝟙 X) (𝟙 D) (by simp) = MHS.Hom.id _ := by
  apply MHS.Hom.ext
  rw [relativePull_toLinearMap]
  simp only [SFT.id_an, relPullH_id]
  rfl

theorem relativePull_comp (u : D ⟶ X) (v : E ⟶ Y) (t : G ⟶ Z)
    (f : X ⟶ Y) (g : D ⟶ E) (w : g ≫ v = u ≫ f)
    (a : Y ⟶ Z) (b : E ⟶ G) (w' : b ≫ t = v ≫ a) :
    (relativePull s i u v f g w).comp (relativePull s i v t a b w') =
      relativePull s i u t (f ≫ a) (g ≫ b) (by rw [Category.assoc, w', ← Category.assoc, w, Category.assoc]) := by
  apply MHS.Hom.ext
  change (relativePull s i u v f g w).toLinearMap ∘ₗ
      (relativePull s i v t a b w').toLinearMap = _
  simp only [relativePull_toLinearMap, SFT.comp_an, relPullH_comp]

/-- Contravariant functor in the arrow of schemes. -/
def relativeFunctor : (Arrow (SchFT K))ᵒᵖ ⥤ MHSCat.{0} where
  obj p := MHSCat.of (relativeMHS s i p.unop.hom)
  map f := MHSCat.ofHom (relativePull s i _ _ f.unop.right f.unop.left f.unop.w)
  map_id p := relativePull_id s i p.unop.hom
  map_comp f g := (relativePull_comp s i _ _ _
    g.unop.right g.unop.left g.unop.w f.unop.right f.unop.left f.unop.w).symm

variable (u : D ⟶ X) (v : E ⟶ Y) (f : X ⟶ Y) (g : D ⟶ E) (w : g ≫ v = u ≫ f)

theorem relativeProjection_natural :
    (relativeProjection s i u).comp (relativePull s i u v f g w) =
      (singularPull s i f).comp (relativeProjection s i v) :=
  MHS.Hom.ext (LinearMap.ext (πH_relPullH ℚ _ _ _ _ (SFT.Hom.anSquare (Sp.pt s) w)))

theorem relativeDelta_natural {j : ℤ} (h : i + 1 = j) :
    (relativePull s j u v f g w).comp (relativeDelta s i v h) =
      (relativeDelta s i u h).comp (singularPull s i g) :=
  MHS.Hom.ext (LinearMap.ext (relPullH_δH ℚ _ _ _ _ (SFT.Hom.anSquare (Sp.pt s) w) h))

/-- The three adjacent exact triples in the long exact sequence of a pair. -/
theorem relative_exact {j : ℤ} (h : i + 1 = j) :
    Function.Exact (relativeProjection s i u).toLinearMap (singularPull s i u).toLinearMap ∧
    Function.Exact (singularPull s i u).toLinearMap (relativeDelta s i u h).toLinearMap ∧
    Function.Exact (relativeDelta s i u h).toLinearMap (relativeProjection s j u).toLinearMap :=
  ⟨exact_πH_pullH ℚ (u.an (Sp.pt s)) i, exact_pullH_δH ℚ (u.an (Sp.pt s)) h,
    exact_δH_πH ℚ (u.an (Sp.pt s)) h⟩

theorem relative_weight_exact {j : ℤ} (h : i + 1 = j) (n : ℤ) :
    Function.Exact ((relativeProjection s i u).weightMap n) ((singularPull s i u).weightMap n) ∧
    Function.Exact ((singularPull s i u).weightMap n) ((relativeDelta s i u h).weightMap n) ∧
    Function.Exact ((relativeDelta s i u h).weightMap n) ((relativeProjection s j u).weightMap n) :=
  ⟨MHS.Hom.weight_exact _ _ (relative_exact s i u h).1 n,
    MHS.Hom.weight_exact _ _ (relative_exact s i u h).2.1 n,
    MHS.Hom.weight_exact _ _ (relative_exact s i u h).2.2 n⟩

/-- Excision for pullback squares of schemes, including Nisnevich squares. -/
def relativeExcisionIso (he : IsExcision v.hom f.hom)
    (hp : IsPullback g.hom u.hom v.hom f.hom) (w : g ≫ v = u ≫ f) :
    MHSCat.of (relativeMHS s i v) ≅ MHSCat.of (relativeMHS s i u) := by
  let a := MHSCat.ofHom (relativePull s i u v f g w)
  have : IsIso a := (MHSCat.isIso_iff_bijective a).mpr
    ((BettiExcision.excision (Sp.pt s) ℚ v f g u he hp).qiso i)
  exact asIso a

/-- Pullback along a proper modification, with no Cartesian hypothesis. -/
theorem relativeProper_isIso [IsClosedImmersion u.hom]
    (he : IsProperExcision v.hom f.hom)
    (hs : f.hom ⁻¹' Set.range v.hom ⊆ Set.range u.hom) :
    IsIso (MHSCat.ofHom (relativePull s i u v f g w)) :=
  (MHSCat.isIso_iff_bijective _).mpr
    ((BettiExcision.proper (Sp.pt s) ℚ v f g u he w hs).qiso i)

def relativeProperIso [IsClosedImmersion u.hom]
    (he : IsProperExcision v.hom f.hom)
    (hs : f.hom ⁻¹' Set.range v.hom ⊆ Set.range u.hom) (w : g ≫ v = u ≫ f) :
    MHSCat.of (relativeMHS s i v) ≅ MHSCat.of (relativeMHS s i u) := by
  have := relativeProper_isIso s i u v f g w he hs
  exact asIso (MHSCat.ofHom (relativePull s i u v f g w))

end StackMHS.Betti
