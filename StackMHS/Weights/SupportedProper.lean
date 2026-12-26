module

public import StackMHS.Weights.Supported
public import StackMHS.Hodge.ProperPair

/-!
# Upper bounds for all proper and compactifiable schemes

An affine open U in a proper scheme X has a projective compactification.
Thus Hⁱ(X,X∖U) has weights ≤ i by comparison with a projective model,
even though X itself need not be projective. Noetherian induction on the
closed complement proves the bound for Hⁱ(X). The same bound follows
for H_cⁱ of every scheme admitting a compactification.
-/

@[expose] public noncomputable section

open AlgebraicGeometry AlgebraicGeometry.Scheme.IdealSheafData
open CategoryTheory TopologicalSpace OAI.NumberTheory.Transcendence

namespace StackMHS

namespace Geometry

variable {K : Type} [Field K]

/-- A nonempty affine open and its reduced closed complement, both
regarded as separated finite type schemes over the base field. -/
theorem exists_affine_open (X : SchFT K) [Nonempty X.X] :
    ∃ (U Z : SchFT K) (u : U ⟶ X) (z : Z ⟶ X), IsAffine U.X ∧
      IsOpenImmersion u.hom ∧ IsClosedImmersion z.hom ∧
      Set.range z.hom = (Set.range u.hom)ᶜ ∧ ¬ Function.Surjective z.hom := by
  obtain ⟨x⟩ := ‹Nonempty X.X›
  obtain ⟨R, j, hj, hx, -⟩ := Scheme.exists_affine_mem_range_and_range_subset
    (show x ∈ (⊤ : X.X.Opens) from trivial)
  have := LocallyOfFiniteType.isLocallyNoetherian X.π
  have : IsSFT j := {}
  let U : SchFT K := ⟨Spec R, j ≫ X.π⟩
  let F : Closeds X.X := ⟨(Set.range j)ᶜ, j.isOpenEmbedding.isOpen_range.isClosed_compl⟩
  let I := vanishingIdeal F
  let Z : SchFT K := { X := I.subscheme, π := I.subschemeι ≫ X.π, sft := {} }
  have he : Set.range I.subschemeι = (Set.range j)ᶜ :=
    I.range_subschemeι.trans (coe_support_vanishingIdeal F)
  refine ⟨U,Z,⟨j,rfl⟩,⟨I.subschemeι,rfl⟩, inferInstanceAs (IsAffine (Spec R)), hj,
    inferInstanceAs (IsClosedImmersion I.subschemeι), he, ?_⟩
  intro hs
  exact (show x ∈ (Set.range j)ᶜ from he ▸ (show x ∈ Set.range I.subschemeι from hs x)) hx

end Geometry

namespace Betti

variable {K : Type} [Field K] (s : K →+* ℂ) (i : ℤ)

/-- Cohomology of an arbitrary proper scheme has weights ≤ i in degree i. -/
theorem scheme_proper_upper (S : SchFT K) [IsProper S.π] :
    (schemeMHS s i S).W i = ⊤ := by
  let : CharZero K := s.charZero
  apply Geometry.induction_closed (fun X => (schemeMHS s i X).W i = ⊤) S
  intro X a ha ih
  have : IsProper X.π := by
    rw [← a.over]
    infer_instance
  cases isEmpty_or_nonempty X.X with
  | inl h =>
    have : IsQuasiProjective X.π := SnPair.ProjectiveInputs.affine X
    have : IsProjective X.π := (isProjective_iff _).mpr ⟨‹_›, ‹_›⟩
    exact scheme_projective_upper s i X
  | inr h =>
    obtain ⟨U,Z,u,z,hU,hu,hz,he,hn⟩ := Geometry.exists_affine_open X
    have : IsQuasiProjective U.π := SnPair.ProjectiveInputs.affine U
    let A : ProperPair U :=
      { ambient := X, j := u, boundary := Z, inclusion := z, complement := he }
    have hr := MHSCat.weight_top_of_iso (A.denseIso s i) (supported_upper s i U A.dense)
    exact MHS.Hom.weight_top_of_exact _ _ (relative_exact s i z rfl).1 hr (ih Z z hn)

/-- Relative cohomology of two proper schemes, without any smoothness. -/
theorem schemePair_proper_upper {D X : SchFT K} [IsProper D.π] [IsProper X.π]
    (z : D ⟶ X) : (schemePair s i z).W i = ⊤ :=
  schemePair_upper_of_bounds s i z
    (top_unique ((scheme_proper_upper s (i - 1) D).ge.trans
      ((schemeMHS s (i - 1) D).monoW (by omega))))
    (scheme_proper_upper s i X)

/-- Weights in [0,i] for compact supports whenever a compactification
exists. The proper ambient and boundary may both be singular. -/
theorem compactSupport_weights (U : SchFT K) [Nonempty (Compactification U)] :
    (compactSupport s i U).str.W (-1) = ⊥ ∧ (compactSupport s i U).str.W i = ⊤ :=
  ⟨compactSupport_nonnegative s i U,
    schemePair_proper_upper s i (Classical.arbitrary (Compactification U)).inclusion⟩

end Betti
end StackMHS
