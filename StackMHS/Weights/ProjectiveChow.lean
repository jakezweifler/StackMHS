module

public import StackMHS.Weights.ProjectiveResolution
public import StackMHS.Geometry.Proj.Projective
public import StacksFrontier.AlgebraicGeometry.Limits.ChowLemmaAffineBase
public import StacksFrontier.AlgebraicGeometry.Limits.ProjGradedSurjection01N0

/-!
# Projective modifications over a field

The pinned Stacks formalization of Chow's lemma (Stacks Project, Tag 0200)
uses a projective space over ULift ℤ. The resolution library uses a
product with a projective space over ℤ. The isomorphism below connects
the two models, so that the dense-open modification can be used with
the projectivity predicate of the resolution library.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits OAI.NumberTheory.Transcendence

namespace StackMHS.Geometry

section Models

attribute [local instance] MvPolynomial.gradedAlgebra

variable (ι R S : Type) [CommRing R] [CommRing S]

/-- Extension of coefficients with the total degree grading. -/
def gradedCoeff (f : R →+* S) :
    MvPolynomial.homogeneousSubmodule ι R →+*ᵍ MvPolynomial.homogeneousSubmodule ι S where
  toRingHom := MvPolynomial.map f
  map_mem h := MvPolynomial.IsHomogeneous.map h f

/-- Change of integral model induced by a coefficient isomorphism. -/
def projCoeff (e : R ≃+* S) :
    AlgebraicGeometry.Proj (MvPolynomial.homogeneousSubmodule ι S) ⟶
      AlgebraicGeometry.Proj (MvPolynomial.homogeneousSubmodule ι R) :=
  Proj.map (gradedCoeff ι R S e.toRingHom) (Proj.irrelevant_le_map_of_surjective _
    (MvPolynomial.map_surjective e.toRingHom e.surjective))

theorem projCoeff_symm (e : R ≃+* S) :
    projCoeff ι R S e ≫ projCoeff ι S R e.symm = 𝟙 _ := by
  unfold projCoeff
  rw [← Proj.map_comp]
  have he : (gradedCoeff ι R S e.toRingHom).comp (gradedCoeff ι S R e.symm.toRingHom) =
      GradedRingHom.id _ := GradedRingHom.ext (fun p =>
        MvPolynomial.map_leftInverse (f := e.toRingHom) (g := e.symm.toRingHom)
          e.apply_symm_apply p)
  exact (show ∀ (f : MvPolynomial.homogeneousSubmodule ι S →+*ᵍ
      MvPolynomial.homogeneousSubmodule ι S) (hf), f = .id _ →
        Proj.map f hf = 𝟙 _ from by
    rintro _ _ rfl
    exact Proj.map_id) _ _ he

/-- Projective spectra of polynomial rings over isomorphic coefficients. -/
def projCoeffIso (e : R ≃+* S) :
    AlgebraicGeometry.Proj (MvPolynomial.homogeneousSubmodule ι S) ≅
      AlgebraicGeometry.Proj (MvPolynomial.homogeneousSubmodule ι R) where
  hom := projCoeff ι R S e
  inv := projCoeff ι S R e.symm
  hom_inv_id := projCoeff_symm ι R S e
  inv_hom_id := projCoeff_symm ι S R e.symm

/-- Compare the absolute projective spaces after transporting coefficients. -/
def projectiveSpaceIso (n : ℕ) :
    projectiveSpaceAtUniverse.{0} n ≅ PSpace (Fin (n + 1)) :=
  projCoeffIso (Fin (n + 1)) ℤ (ULift.{0} ℤ) ULift.ringEquiv.symm

/-- Relative projective space over S as the product with the absolute
projective space of the resolution library. -/
def projectiveSpaceOverIso (n : ℕ) (X : Scheme.{0}) :
    projectiveSpaceOver n X ≅ X ⨯ PSpace (Fin (n + 1)) :=
  (IsPullback.of_hasBinaryProduct' X (projectiveSpaceAtUniverse.{0} n)).isoPullback.symm ≪≫
    prod.mapIso (Iso.refl X) (projectiveSpaceIso n)

theorem projectiveSpaceOverIso_fst (n : ℕ) (X : Scheme.{0}) :
    (projectiveSpaceOverIso n X).hom ≫ prod.fst = (projectiveSpaceOver n X ↘ X) := by
  rw [projectiveSpaceOverIso, Iso.trans_hom, Category.assoc, prod.mapIso_hom,
    prod.map_fst, Iso.refl_hom, Category.comp_id]
  exact (IsPullback.of_hasBinaryProduct' X (projectiveSpaceAtUniverse.{0} n)).isoPullback_inv_fst

theorem projectiveSpaceOver_projective (n : ℕ) (X : Scheme.{0}) :
    IsProjective (projectiveSpaceOver n X ↘ X) := by
  rw [← projectiveSpaceOverIso_fst]
  exact IsProjective.comp_isClosedImmersion _ (prod.fst : X ⨯ PSpace (Fin (n + 1)) ⟶ X)

end Models

/-- Chow's lemma in the global projective embedding convention, with an
isomorphism on a dense open. -/
theorem exists_chow_modification {X S : Scheme.{0}} (f : X ⟶ S) [IsAffine S]
    [AlgebraicGeometry.IsNoetherian S] [IsSeparated f] [LocallyOfFiniteType f] [QuasiCompact f] :
    ∃ (Y : Scheme.{0}) (p : Y ⟶ X) (U : X.Opens), IsProper p ∧ Surjective p ∧
      IsQuasiProjective (p ≫ f) ∧ Dense (U : Set X) ∧ IsIso (p ∣_ U) := by
  obtain ⟨n,Y,p,j,U,hp,hs,hj,e,hd,hi⟩ := hasChowModificationIsoOnDenseOpen_of_isAffine f
  refine ⟨Y,p,U,hp,hs,?_,hd,hi⟩
  have := projectiveSpaceOver_projective n S
  have := IsProjective.isQuasiProjective (projectiveSpaceOver n S ↘ S)
  have : QuasiCompact (j ≫ (projectiveSpaceOver n S ↘ S)) := by rw [← e]; infer_instance
  have : QuasiCompact j := QuasiCompact.of_comp j (projectiveSpaceOver n S ↘ S)
  rw [e]
  exact IsQuasiProjective.comp_isImmersion _ _

private theorem cartesian_over {X Y : Scheme.{0}} (p : Y ⟶ X) (U : X.Opens)
    [IsIso (p ∣_ U)] :
    IsPullback (inv (p ∣_ U) ≫ (p ⁻¹ᵁ U).ι) (𝟙 _) p U.ι := by
  refine (isPullback_morphismRestrict p U).flip.of_iso (asIso (p ∣_ U))
    (.refl _) (.refl _) (.refl _) ?_ ?_ ?_ ?_ <;> simp

variable {K : Type} [Field K]

/-- Every proper scheme, including a nonreduced one, admits a
projective surjection that is an isomorphism over a dense open. -/
theorem exists_projective_modification (X : SchFT K) [IsProper X.π] :
    ∃ (Y : SchFT K) (p : Y ⟶ X) (U : X.X.Opens) (j : U.toScheme ⟶ Y.X),
      IsProjective Y.π ∧ IsProper p.hom ∧ Surjective p.hom ∧ Dense (U : Set X.X) ∧
        IsOpenImmersion j ∧ IsPullback j (𝟙 _) p.hom U.ι := by
  obtain ⟨Y,p,U,hp,hs,hq,hd,hi⟩ := exists_chow_modification X.π
  let Z : SchFT K := { X := Y, π := p ≫ X.π, sft := {} }
  exact ⟨Z, ⟨p,rfl⟩, U, inv (p ∣_ U) ≫ (p ⁻¹ᵁ U).ι,
    (isProjective_iff _).mpr ⟨hq,inferInstance⟩, hp, hs, hd,
    inferInstanceAs (IsOpenImmersion (inv (p ∣_ U) ≫ (p ⁻¹ᵁ U).ι)), cartesian_over p U⟩

/-- Resolve the projective modification without changing the dense open.
This gives a proper birational domination by a smooth projective scheme. -/
theorem exists_smooth_projective_modification [CharZero K] (X : SchFT K)
    [IsProper X.π] [Smooth X.π] :
    ∃ (Z : SchFT K) (p : Z ⟶ X) (U : X.X.Opens) (j : U.toScheme ⟶ Z.X),
      Smooth Z.π ∧ IsProjective Z.π ∧ IsProper p.hom ∧ Surjective p.hom ∧
        Dense (U : Set X.X) ∧ IsOpenImmersion j ∧ DenseRange j ∧
          IsPullback j (𝟙 _) p.hom U.ι := by
  obtain ⟨Y,p,U,j,hY,hp,_,hd,hj,sq⟩ := exists_projective_modification X
  have h := IsProjective.isQuasiProjective Y.π
  have hsm : Smooth (j ≫ Y.π) := by
    rw [← p.over, ← Category.assoc, sq.w, Category.id_comp]
    infer_instance
  obtain ⟨M,q,hq⟩ := Resolution.resolve j Y.π hsm
  let Z : SchFT K := ⟨M.Y,M.π⟩
  let r : Z ⟶ X := ⟨q ≫ p.hom, by rw [Category.assoc, p.over, hq.over]⟩
  have sq' : IsPullback M.j (𝟙 _) (q ≫ p.hom) U.ι := by
    simpa only [Category.id_comp] using hq.isPullback.paste_vert sq
  have := hq.projective
  have := IsProjective.isProper q
  have : IsDominant (M.j ≫ q ≫ p.hom) := by
    rw [sq'.w, Category.id_comp]
    exact AlgebraicGeometry.Opens.isDominant_ι hd
  have := IsDominant.of_comp M.j (q ≫ p.hom)
  exact ⟨Z, r, U, M.j, inferInstanceAs (Smooth M.π), hq.projective_comp hY,
    inferInstanceAs (IsProper (q ≫ p.hom)), inferInstanceAs (Surjective (q ≫ p.hom)),
    hd, M.openImm, M.dense, sq'⟩

/-- Proper excision by a projective modification away from a strictly
smaller closed subset of a nonempty proper scheme. -/
theorem exists_projective_excision (X : SchFT K) [IsProper X.π] [Nonempty X.X] :
    ∃ (Y Z : SchFT K) (p : Y ⟶ X) (z : Z ⟶ X), IsProjective Y.π ∧
      IsProperExcision z.hom p.hom ∧ ¬ Function.Surjective z.hom := by
  open Scheme.IdealSheafData in
    obtain ⟨Y,p,U,j,hY,hp,_,hd,_,sq⟩ := exists_projective_modification X
    let F : TopologicalSpace.Closeds X.X := ⟨(U : Set X.X)ᶜ, U.isOpen.isClosed_compl⟩
    let I := vanishingIdeal F
    let Z : SchFT K := { X := I.subscheme, π := I.subschemeι ≫ X.π, sft := {} }
    have he : Set.range I.subschemeι = (Set.range U.ι)ᶜ := by
      rw [U.range_ι]
      exact I.range_subschemeι.trans (coe_support_vanishingIdeal F)
    refine ⟨Y,Z,p,⟨I.subschemeι,rfl⟩,hY,excision_of_resolution _ U.ι j p.hom he sq,?_⟩
    obtain ⟨x,hx⟩ := hd.nonempty
    intro hs
    have hm : x ∈ Set.range I.subschemeι := hs x
    rw [he, U.range_ι] at hm
    exact hm hx

/-- Reduce a theorem on all proper schemes to smooth projective schemes
by two successive applications of proper excision and Noetherian induction.
In the excision step the modification is projective and can be singular. -/
theorem induction_proper [CharZero K] (P : SchFT K → Prop)
    (smooth : ∀ (X : SchFT K) [IsProjective X.π] [Smooth X.π], P X)
    (excision : ∀ (X Y Z : SchFT K) [IsProper X.π] [IsProjective Y.π]
      [IsProper Z.π] (p : Y ⟶ X) (z : Z ⟶ X),
      IsProperExcision z.hom p.hom → P Y → P Z → P X)
    (S : SchFT K) [IsProper S.π] : P S := by
  have proj : ∀ (X : SchFT K) [IsProjective X.π], P X := by
    apply induction_projective P smooth
    intro X Y Z hX hY sm hZ p z he hz
    have := IsProjective.isProper X.π
    have := IsProjective.isProper Z.π
    exact excision X Y Z p z he (smooth Y) hz
  apply induction_closed P S
  intro X u hu ih
  have : IsProper X.π := by rw [← u.over]; infer_instance
  cases isEmpty_or_nonempty X.X with
  | inl h =>
    have := IsProjective.of_isClosedImmersion X.π
    exact proj X
  | inr h =>
    obtain ⟨Y,Z,p,z,hY,he,hn⟩ := exists_projective_excision X
    have := he.closed
    have : IsProper Z.π := by rw [← z.over]; infer_instance
    exact excision X Y Z p z he (proj Y) (ih Z z hn)

end StackMHS.Geometry
