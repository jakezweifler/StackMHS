module

public import StackMHS.Geometry.Compactification
public import StackMHS.Geometry.Proj.BaseChange
public import StackMHS.Geometry.Deep.ProjectiveLine.Induction
import StackMHS.Geometry.Smooth.Dimension
import StackMHS.Betti.An.Eval

/-!
# Induction from smooth projective schemes by proper excision

Use the smooth locus of the reduction, an immersion into the original
scheme. Resolution over this immersion is an isomorphism there and gives
a proper excision square. The closed subset missed by this locus is
strictly smaller. Noetherian induction uses the supports, avoiding any
equidimensionality, reducedness or irreducibility hypotheses.
-/

@[expose] public noncomputable section

open AlgebraicGeometry AlgebraicGeometry.Scheme.IdealSheafData
open CategoryTheory TopologicalSpace OAI.NumberTheory.Transcendence

namespace StackMHS.Geometry

variable {K : Type} [Field K] [CharZero K]

/-- A nonempty smooth immersion into a nonempty finite type scheme over
a field of characteristic zero with open image on underlying spaces.
It need not be an open immersion when the target is nonreduced. -/
theorem exists_smooth_immersion (X : SchFT K) [Nonempty X.X] :
    ∃ (U : Scheme.{0}) (g : U ⟶ X.X), IsImmersion g ∧ Smooth (g ≫ X.π) ∧
      IsOpen (Set.range g) ∧ (Set.range g).Nonempty := by
  let I := vanishingIdeal (⊤ : Closeds X.X)
  let r := I.subschemeι
  have hr : Function.Surjective r := by
    apply Set.range_eq_univ.mp
    exact I.range_subschemeι.trans (coe_support_vanishingIdeal _)
  have : Nonempty I.subscheme := hr.nonempty
  have : AlgebraicGeometry.IsReduced I.subscheme :=
    inferInstanceAs (AlgebraicGeometry.IsReduced (vanishingIdeal (⊤ : Closeds X.X)).subscheme)
  let v := r ≫ X.π
  let U := v.smoothLocus
  have hU : (U : Set I.subscheme).Nonempty := v.dense_smoothLocus_of_perfectField.nonempty
  have he : Set.range (U.ι ≫ r) = r '' (U : Set I.subscheme) := by
    rw [Scheme.Hom.comp_base, TopCat.coe_comp, Set.range_comp, U.range_ι]
  refine ⟨U, U.ι ≫ r, inferInstance, ?_, ?_, he.symm ▸ hU.image r⟩
  · rw [Category.assoc]
    change Smooth (U.ι ≫ v)
    rw [← Scheme.Hom.smoothLocus_eq_top_iff, ← Scheme.Hom.preimage_smoothLocus_eq]
    exact top_unique (fun x _ => x.property)
  · rw [he, ← isClosed_compl_iff, ← Set.image_compl_eq (show Function.Bijective r from ⟨r.isClosedEmbedding.injective, hr⟩)]
    exact r.isClosedMap _ U.isOpen.isClosed_compl

/-- A proper map which is cartesian over an immersion gives proper
excision along the complementary closed subscheme. -/
theorem excision_of_resolution {X U Y Z : Scheme.{0}} (z : Z ⟶ X)
    (g : U ⟶ X) (j : U ⟶ Y) (p : Y ⟶ X) [IsClosedImmersion z] [IsProper p]
    [IsImmersion g] (h : Set.range z = (Set.range g)ᶜ)
    (sq : IsPullback j (𝟙 U) p g) : IsProperExcision z p where
  closed := inferInstance
  proper := inferInstance
  lifts := by
    intro L inst x hx
    rw [z.range_pt_support, Set.mem_preimage, h, Set.mem_compl_iff, not_not] at hx
    obtain ⟨u, rfl⟩ : x ∈ Set.range g.pt := by
      rw [g.range_pt_support]
      exact hx
    refine ⟨j.pt u, ?_, ?_⟩
    · change p.pt (j.pt u) = g.pt u
      rw [← Scheme.pt.pt_comp, sq.w, Category.id_comp]
    · intro y hy
      have e : y.hom ≫ p = u.hom ≫ g := congrArg Scheme.pt.hom hy
      have he := sq.lift_snd _ _ e
      rw [Category.comp_id] at he
      exact Scheme.pt.ext ((sq.lift_fst _ _ e).symm.trans (congrArg (· ≫ j) he))

/-- Proper excision by a smooth projective scheme, away from a strict
closed subset. The exceptional inverse image can have singularities. -/
theorem exists_projective_resolution (X : SchFT K) [IsProjective X.π] [Nonempty X.X] :
    ∃ (Y Z : SchFT K) (p : Y ⟶ X) (z : Z ⟶ X),
      Smooth Y.π ∧ IsProjective Y.π ∧ IsProperExcision z.hom p.hom ∧
        ¬ Function.Surjective z.hom := by
  obtain ⟨U, g, hg, hsm, ho, hn⟩ := exists_smooth_immersion X
  have := IsProjective.isQuasiProjective X.π
  obtain ⟨M, p, hp⟩ := Resolution.resolve g X.π hsm
  have := hp.projective
  have := IsProjective.isProper p
  let Y : SchFT K := ⟨M.Y, M.π⟩
  let F : Closeds X.X := ⟨(Set.range g)ᶜ, ho.isClosed_compl⟩
  let I := vanishingIdeal F
  let Z : SchFT K := { X := I.subscheme, π := I.subschemeι ≫ X.π, sft := {} }
  have he : Set.range I.subschemeι = (Set.range g)ᶜ :=
    I.range_subschemeι.trans (coe_support_vanishingIdeal F)
  refine ⟨Y, Z, ⟨p, hp.over⟩, ⟨I.subschemeι, rfl⟩, inferInstanceAs (Smooth M.π),
    hp.projective_comp inferInstance, excision_of_resolution _ g _ p he hp.isPullback, ?_⟩
  obtain ⟨x,hx⟩ := hn
  intro hs
  exact (show x ∈ (Set.range g)ᶜ from he ▸ (show x ∈ Set.range I.subschemeι from hs x)) hx

omit [CharZero K] in
/-- Noetherian induction on closed subschemes of S. The induction hypothesis
holds for every closed immersion missing at least one point. -/
theorem induction_closed (P : SchFT K → Prop) (S : SchFT K)
    (step : ∀ (X : SchFT K) (u : X ⟶ S) [IsClosedImmersion u.hom],
      (∀ (Z : SchFT K) (z : Z ⟶ X) [IsClosedImmersion z.hom],
        ¬ Function.Surjective z.hom → P Z) → P X) : P S := by
  have := QuasiCompact.compactSpace_of_compactSpace S.π
  have := LocallyOfFiniteType.isLocallyNoetherian S.π
  have : AlgebraicGeometry.IsNoetherian S.X := {}
  let bad : Set (Closeds S.X) := {F | ∃ (X : SchFT K) (u : X ⟶ S),
    IsClosedImmersion u.hom ∧ (F : Set S.X) = Set.range u.hom ∧ ¬ P X}
  by_contra hs
  have hb : bad.Nonempty := by
    refine ⟨⊤, S, 𝟙 S, ?_, ?_, hs⟩
    · rw [SFT.id_hom]
      infer_instance
    · rw [SFT.id_hom]
      exact Set.range_id.symm
  obtain ⟨F, ⟨X,u,hu,hF,hX⟩, hmin⟩ := wellFounded_lt.has_min bad hb
  apply hX
  apply step X u
  intro Z z hz0 hn
  have hz : IsClosedImmersion (z ≫ u).hom := by
    rw [SFT.comp_hom]
    infer_instance
  let G : Closeds S.X :=
    ⟨Set.range (z ≫ u).hom, (z ≫ u).hom.isClosedEmbedding.isClosed_range⟩
  by_contra hzP
  apply hmin G ⟨Z, z ≫ u, hz, rfl, hzP⟩
  refine lt_of_le_not_ge ?_ ?_
  · change Set.range (z ≫ u).hom ⊆ (F : Set S.X)
    rw [hF]
    exact fun _ ⟨x,hx⟩ => ⟨z.hom x, hx⟩
  · intro hle
    change (F : Set S.X) ⊆ Set.range (z ≫ u).hom at hle
    rw [hF] at hle
    apply hn
    intro x
    obtain ⟨y,hy⟩ := hle (Set.mem_range_self x)
    exact ⟨y,u.hom.isClosedEmbedding.injective hy⟩

/-- Noetherian induction for projective schemes. To handle a scheme
already covered by a resolution square, the induction hypothesis is
given on the smaller closed subscheme of the base. -/
theorem induction_projective (P : SchFT K → Prop)
    (smooth : ∀ (X : SchFT K) [IsProjective X.π] [Smooth X.π], P X)
    (excision : ∀ (X Y Z : SchFT K) [IsProjective X.π] [IsProjective Y.π]
      [Smooth Y.π] [IsProjective Z.π] (p : Y ⟶ X) (z : Z ⟶ X),
      IsProperExcision z.hom p.hom → P Z → P X)
    (S : SchFT K) [IsProjective S.π] : P S := by
  apply induction_closed P S
  intro X u hu ih
  have : IsProjective X.π := by
    rw [← u.over]
    exact IsProjective.comp_isClosedImmersion _ _
  cases isEmpty_or_nonempty X.X with
  | inl h =>
    have : Smooth X.π := by
      rw [← Scheme.Hom.smoothLocus_eq_top_iff]
      exact top_unique fun x => isEmptyElim x
    exact smooth X
  | inr h =>
    obtain ⟨Y, Z, p, z, hy, hp, he, hn⟩ := exists_projective_resolution X
    have := he.closed
    have : IsProjective Z.π := by
      rw [← z.over]
      exact IsProjective.comp_isClosedImmersion _ _
    exact excision X Y Z p z he (ih Z z hn)

end StackMHS.Geometry
