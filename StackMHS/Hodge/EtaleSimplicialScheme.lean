module

public import StackMHS.Hodge.EtaleSimplicial
public import StackMHS.Hodge.ComponentEqualizerFace
import Mathlib.AlgebraicGeometry.Morphisms.Descent

/-!
# Vanishing on smooth separated finite-type schemes

An affine étale cover has a smooth quasi-projective Čech nerve even when
the base is not quasi-projective. Its face squares therefore yield
positive-degree weight-zero vanishing by shrinking and transfer. The étale
descent isomorphism in mixed Hodge structures carries this result to the base.
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Opposite
open OAI.NumberTheory.Transcendence
open scoped Simplicial

namespace StackMHS.Betti

open Descent.CechBaseChange Weights.CechPower

variable {K : Type} [Field K] (s : K →+* ℂ)

/-- The first two endpoint projections of the Čech nerve of an étale map are étale. -/
theorem cech_endpoints_etale {A B : SchFT K} (p : A ⟶ B) [Etale p.hom] :
    Etale ((nerve p).δ (0 : Fin 2)).hom ∧ Etale ((nerve p).δ (1 : Fin 2)).hom := by
  have e : Etale (base p (op ⦋0⦌)).hom := by
    rw [← zeroIso_base, SFT.comp_hom]
    infer_instance
  have hp := SFT.isPullback_hom (endpoint_square p)
  exact ⟨MorphismProperty.of_isPullback (P := @Etale) hp.flip e,
    MorphismProperty.of_isPullback (P := @Etale) hp e⟩

/-- A smooth quasi-projective étale cover suffices to eliminate W₀ on the base. -/
theorem scheme_weightZero_of_cover {A B : SchFT K} (p : A ⟶ B)
    [Surjective p.hom] [Etale p.hom] [Smooth A.π] [IsQuasiProjective A.π]
    (n : ℕ) (hn : 0 < n) : (schemeMHS s n B).W 0 = ⊥ := by
  have := smooth p 0
  have := quasiProjective p 0
  have := quasiProjective p 1
  obtain ⟨e₀, e₁⟩ := cech_endpoints_etale p
  have he := EtaleSimplicial.weightZero_of_faces s (nerve p) (face_square p) n hn
  have : Surjective (Arrow.mk p).hom.hom := inferInstanceAs (Surjective p.hom)
  have : Etale (Arrow.mk p).hom.hom := inferInstanceAs (Etale p.hom)
  let f := (etaleDescent s n (Arrow.mk p)).hom
  exact MHSCat.weight_bot_of_weightMono f he

/-- A finite family of affine open charts gives an affine étale surjection. -/
theorem exists_affine_etale (X : SchFT K) :
    ∃ (A : SchFT K) (p : A ⟶ X), Surjective p.hom ∧ Etale p.hom ∧ IsAffine A.X := by
  have := QuasiCompact.compactSpace_of_compactSpace X.π
  have : IsZariskiLocalAtSource (@Etale.{0}) :=
    HasRingHomProperty.instIsZariskiLocalAtSource (Q := RingHom.Etale)
  have : MorphismProperty.ContainsIdentities (@Etale.{0}) :=
    ⟨fun X => inferInstanceAs (Etale (𝟙 X))⟩
  obtain ⟨U, p, hs, he, ha⟩ :=
    Scheme.exists_hom_isAffine_of_isZariskiLocalAtSource (@Etale) X.X
  have : Etale p := he
  let A : SchFT K := { X := U, π := p ≫ X.π, sft := {} }
  exact ⟨A, ⟨p, rfl⟩, hs, he, ha⟩

/-- Positive-degree W₀ vanishes for every smooth separated finite-type scheme. -/
theorem scheme_weightZero (X : SchFT K) [Smooth X.π] (n : ℕ) (hn : 0 < n) :
    (schemeMHS s n X).W 0 = ⊥ := by
  obtain ⟨A, p, hs, he, ha⟩ := exists_affine_etale X
  have : Smooth A.π := by rw [← p.over]; infer_instance
  have : CharZero K := s.charZero
  have : IsQuasiProjective A.π := SnPair.ProjectiveInputs.affine A
  exact scheme_weightZero_of_cover s p n hn

end StackMHS.Betti
