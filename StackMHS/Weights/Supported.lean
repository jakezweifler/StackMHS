module

public import StackMHS.Weights.Projective

/-!
# Weights with compact support and interior cohomology

In the compactification model of H_cⁱ, the existence of a projective model
gives weights in [0,i] for any quasi-projective scheme. The calculation is
independent of which proper compactification is used. For smooth U the
weight bounds on the source and target of H_cⁱ(U) → Hⁱ(U) show that the
image, often called interior cohomology, is pure of weight i.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory OAI.NumberTheory.Transcendence

namespace StackMHS

namespace MHS.Hom

variable {V Z : Type*} [AddCommGroup V] [Module ℚ V] [FiniteDimensional ℚ V]
  [AddCommGroup Z] [Module ℚ Z] [FiniteDimensional ℚ Z]
  {M : MHS V} {N : MHS Z} (f : Hom M N)

/-- A map from weights ≤ n to weights ≥ n has pure image. -/
theorem image_pure_of_bounds {n : ℤ} (hm : M.W n = ⊤)
    (hn : ∀ w, w < n → N.W w = ⊥) : f.image.IsPure n where
  below w hw := by
    change (N.W w).comap (LinearMap.range f.toLinearMap).subtype = ⊥
    rw [hn w hw, Submodule.comap_bot, LinearMap.ker_eq_bot]
    exact Submodule.subtype_injective _
  above w hw := by
    apply top_unique
    rintro ⟨x,y,e⟩ _
    change x ∈ N.W w
    exact N.monoW hw (f.mapW n ⟨y, hm.symm ▸ Submodule.mem_top, e⟩)

end MHS.Hom

namespace Betti

open Compactification

variable {K : Type} [Field K] (s : K →+* ℂ) (i : ℤ) (U : SchFT K)

/-- Nonnegative weights without an assumption of quasi-projectivity. -/
theorem compactSupport_nonnegative [Nonempty (Compactification U)] :
    (compactSupport s i U).str.W (-1) = ⊥ := by
  let A := Classical.arbitrary (Compactification U)
  change (relativeMHS s i A.inclusion).W (-1) = ⊥
  rw [relativeMHS, MHS.transport_W, cellMHS_nonnegative _ _ _ _ (by decide), Submodule.map_bot]

theorem supported_upper_of_projective (A : Compactification U) [IsProjective A.ambient.π] :
    (A.supported s i).str.W i = ⊤ := by
  have : IsProjective A.boundary.π := by
    rw [← A.inclusion.over]
    exact IsProjective.comp_isClosedImmersion _ _
  exact schemePair_projective_upper s i A.inclusion

variable [IsQuasiProjective U.π]

/-- Even a nonprojective compactification computes an object of weights ≤ i. -/
theorem supported_upper (A : Compactification U) :
    (A.supported s i).str.W i = ⊤ := by
  obtain ⟨B, hB⟩ := Compactification.exists_projective U
  exact MHSCat.weight_top_of_iso (Compactification.compare s i A B)
    (supported_upper_of_projective s i U B)

theorem compactSupport_upper [Nonempty (Compactification U)] :
    (compactSupport s i U).str.W i = ⊤ :=
  supported_upper s i U (Classical.arbitrary _)

/-- Both bounds on the choice-independent compact support object, with
no typeclass assumption about existence of compactifications. -/
theorem schemeCompactSupport_weights :
    (schemeCompactSupport s i U).str.W (-1) = ⊥ ∧
    (schemeCompactSupport s i U).str.W i = ⊤ := by
  let : Nonempty (Compactification U) := Compactification.exists_of_quasiProjective U
  exact ⟨compactSupport_nonnegative s i U, compactSupport_upper s i U⟩

/-- The canonical map with the quasi-projective existence proof inserted. -/
def schemeForgetSupport : schemeCompactSupport s i U ⟶ MHSCat.of (schemeMHS s i U) :=
  letI := Compactification.exists_of_quasiProjective U
  forgetSupport s i U

/-- Interior cohomology is the image of the actual map forgetting supports. -/
abbrev interior := (MHSCat.hom (schemeForgetSupport s i U)).image

/-- Interior cohomology of a smooth quasi-projective scheme is pure. -/
theorem interior_pure [Smooth U.π] : (interior s i U).IsPure i :=
  MHS.Hom.image_pure_of_bounds _ (schemeCompactSupport_weights s i U).2
    (scheme_smooth_lower s i U)

end Betti
end StackMHS
