module

public import StackMHS.Duality.GermNaturalityPull
public import StackMHS.Betti.DenseIrreducible
public import StackMHS.Geometry.Smooth.Reduced

/-!
# Factoring Čech maps over closed and open subobjects

A map to an algebraic variety whose complex points lie in a prescribed
open factors through it. The closed analogue holds for a reduced source.
For a cartesian simplicial subobject the vertex factorization suffices.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry Set
open OAI.NumberTheory.Transcendence
open StackMHS.Descent StackMHS.Descent.Groupoid
open scoped Simplicial

namespace StackMHS.Betti.GermSum.Naturality

local notation "b" => Sp.pt (RingHom.id ℂ)

section

variable {V D X : SchFT ℂ} (f : V ⟶ X) (i : D ⟶ X)

theorem factor_range [SurjectiveOnStalks i.hom]
    (hl : IsLocallyClosed (Set.range i.hom)ᶜ) (h : ∀ v, f.an b v ∈ Set.range (i.an b)) :
    Set.range f.hom ⊆ Set.range i.hom := by
  rintro _ ⟨x,rfl⟩
  by_contra hx
  obtain ⟨v,hv⟩ := exists_pt_locallyClosed V
    (show (f.hom ⁻¹' (Set.range i.hom)ᶜ).Nonempty from ⟨x,hx⟩) (hl.preimage f.hom.continuous)
  exact hv ((i.mem_range_analytic_pt (f.an b v)).mp (h v))

theorem factor_open [IsOpenImmersion i.hom] (h : ∀ v, f.an b v ∈ Set.range (i.an b)) :
    ∃ u : V ⟶ D, u ≫ i = f := by
  have he := factor_range f i i.hom.isOpenEmbedding.isOpen_range.isClosed_compl.isLocallyClosed h
  let g := IsOpenImmersion.lift i.hom f.hom he
  have hg : g ≫ i.hom = f.hom := IsOpenImmersion.lift_fac ..
  exact ⟨⟨g, by rw [← i.over, ← Category.assoc, hg, f.over]⟩, SFT.Hom.ext hg⟩

theorem factor_closed [IsClosedImmersion i.hom] [IsReduced V.X]
    (h : ∀ v, f.an b v ∈ Set.range (i.an b)) : ∃ u : V ⟶ D, u ≫ i = f := by
  have he := factor_range f i i.hom.isClosedEmbedding.isClosed_range.isOpen_compl.isLocallyClosed h
  let a := pullback.fst f.hom i.hom
  let d := pullback.snd f.hom i.hom
  have : Surjective a := by
    rw [surjective_iff, ← Set.range_eq_univ, Scheme.Pullback.range_fst]
    exact Set.eq_univ_of_forall fun x => he (Set.mem_range_self x)
  have : IsIso a := isIso_of_isClosedImmersion_of_surjective a
  have hg : (inv a ≫ d) ≫ i.hom = f.hom := by
    rw [Category.assoc, ← pullback.condition, IsIso.inv_hom_id_assoc]
  exact ⟨⟨inv a ≫ d, by rw [← i.over, ← Category.assoc, hg, f.over]⟩, SFT.Hom.ext hg⟩

end

section

variable {C : Type*} [Category* C] {T X Y : SimplicialObject C}
    (f : T ⟶ Y) (g : X ⟶ Y)
    (hg : ∀ {a c : SimplexCategoryᵒᵖ} (u : a ⟶ c),
      IsPullback (g.app a) (X.map u) (Y.map u) (g.app c))

include hg in
theorem factor_cartesian [Mono (g.app (op ⦋0⦌))]
    (h : ∃ u, u ≫ g.app (op ⦋0⦌) = f.app (op ⦋0⦌)) :
    ∃ u, u ≫ g = f := by
  obtain ⟨u,hu⟩ := h
  let v (j : SimplexCategoryᵒᵖ) := (SimplexCategory.const ⦋0⦌ j.unop 0).op
  have hm (j : SimplexCategoryᵒᵖ) : Mono (g.app j) := (hg (v j)).mono_fst_of_mono
  have w (j : SimplexCategoryᵒᵖ) : f.app j ≫ Y.map (v j) = (T.map (v j) ≫ u) ≫ g.app (op ⦋0⦌) := by
    rw [Category.assoc, hu, f.naturality]
  let l (j : SimplexCategoryᵒᵖ) := (hg (v j)).lift _ _ (w j)
  have hl (j : SimplexCategoryᵒᵖ) : l j ≫ g.app j = f.app j := (hg (v j)).lift_fst ..
  refine ⟨⟨l, ?_⟩, ?_⟩
  · intro j k a
    rw [← cancel_mono (g.app k), Category.assoc, hl, Category.assoc, g.naturality,
      ← Category.assoc, hl, f.naturality]
  · ext1 j
    exact hl j

end

end StackMHS.Betti.GermSum.Naturality
