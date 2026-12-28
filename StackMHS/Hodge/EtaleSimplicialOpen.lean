module

public import StackMHS.Betti.Point.Limits
public import Mathlib.AlgebraicTopology.SimplicialObject.Basic
public import Mathlib.AlgebraicGeometry.Morphisms.Etale
public import Mathlib.AlgebraicGeometry.Morphisms.Finite
import Mathlib.AlgebraicGeometry.PullbackCarrier
import StacksFrontier.AlgebraicGeometry.Descent.Germs.EtaleQuasiFinite
import StacksFrontier.AlgebraicGeometry.Morphisms.QuasiFinite.FiniteOverDenseOpen
import StacksFrontier.AlgebraicGeometry.Morphisms.QuasiFinite.NowhereDenseImage

/-!
# Invariant opens for simplicial schemes

A single cartesian square in degree two ensures that two arrows with a common
source give an arrow between their targets. Together with degeneracies this
makes saturation invariant, without choosing a groupoid object. The dense
open of finiteness for the first face can therefore be shrunk to an invariant
dense open by deleting the closure of the saturation of its complement.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory
open scoped Simplicial

namespace StackMHS.Betti.EtaleSimplicial

variable {K : Type} [Field K] (Y : SimplicialObject (SchFT K))

/-- The two endpoint maps on schemes. -/
abbrev source := (Y.δ (0 : Fin 2)).hom
abbrev target := (Y.δ (1 : Fin 2)).hom

variable (sq : IsPullback (Y.δ (1 : Fin 3)) (Y.δ 0) (Y.δ 0) (Y.δ 0))

private theorem identity_endpoints (x : (Y _⦋0⦌).X) :
    source Y ((Y.σ (0 : Fin 1)).hom x) = x ∧ target Y ((Y.σ (0 : Fin 1)).hom x) = x := by
  have e₀ : Y.σ (0 : Fin 1) ≫ Y.δ 0 = 𝟙 _ := Y.δ_comp_σ_self
  have e₁ : Y.σ (0 : Fin 1) ≫ Y.δ 1 = 𝟙 _ := Y.δ_comp_σ_succ
  unfold source target
  rw [← Scheme.Hom.comp_apply, ← SFT.comp_hom, e₀,
    ← Scheme.Hom.comp_apply, ← SFT.comp_hom, e₁, SFT.id_hom]
  exact ⟨rfl, rfl⟩

private theorem difference_of_pullback {A B C : SchFT K}
    {s t : B ⟶ A} {f g : C ⟶ B} (p : IsPullback f g s s) (r : C ⟶ B)
    (e₀ : r ≫ s = g ≫ t) (e₁ : r ≫ t = f ≫ t) (a b : B.X) (h : s.hom a = s.hom b) :
    ∃ c : B.X, s.hom c = t.hom b ∧ t.hom c = t.hom a := by
  obtain ⟨u, ha, hb⟩ := Scheme.exists_preimage_of_isPullback (SFT.isPullback_hom p) a b h
  refine ⟨r.hom u, ?_, ?_⟩
  · exact (congrArg (fun q : C ⟶ A => q.hom u) e₀).trans (congrArg t.hom hb)
  · exact (congrArg (fun q : C ⟶ A => q.hom u) e₁).trans (congrArg t.hom ha)

include sq in
private theorem difference (a b : (Y _⦋1⦌).X) (h : source Y a = source Y b) :
    ∃ c : (Y _⦋1⦌).X, source Y c = target Y b ∧ target Y c = target Y a :=
  difference_of_pullback (t := Y.δ (1 : Fin 2)) sq (Y.δ (1 : Fin 2).succ)
    (Y.δ_comp_δ (show (0 : Fin 2) ≤ 1 by decide))
    (Y.δ_comp_δ (show (1 : Fin 2) ≤ 1 by decide)) a b h

include sq in
theorem saturation_invariant (Z : Set (Y _⦋0⦌).X) :
    let A := source Y '' (target Y ⁻¹' Z)
    source Y ⁻¹' A = target Y ⁻¹' A := by
  intro A
  have h (b : (Y _⦋1⦌).X) (hb : source Y b ∈ A) : target Y b ∈ A := by
    obtain ⟨a, ha, hab⟩ := hb
    obtain ⟨c, hc, hc'⟩ := difference Y sq a b hab
    exact ⟨c, show target Y c ∈ Z by rw [hc']; exact ha, hc⟩
  refine Set.Subset.antisymm (fun b hb => h b hb) fun b hb => ?_
  obtain ⟨e₀, e₁⟩ := identity_endpoints Y (source Y b)
  obtain ⟨c, hc, hc'⟩ := difference Y sq _ b e₀
  change source Y b ∈ A
  rw [← e₁, ← hc']
  apply h
  rw [hc]
  exact hb

variable [Etale (source Y)] [Etale (target Y)]

include sq in
/-- Any dense open in degree zero contains a dense open whose inverse
images under both faces agree. -/
theorem exists_invariant_le (U : (Y _⦋0⦌).X.Opens) (hd : Dense (U : Set (Y _⦋0⦌).X)) :
    ∃ V : (Y _⦋0⦌).X.Opens, Dense (V : Set (Y _⦋0⦌).X) ∧
      source Y ⁻¹ᵁ V = target Y ⁻¹ᵁ V ∧ V ≤ U := by
  have : LocallyQuasiFinite (source Y) := (locallyQuasiFinite_of_etale _).2
  let Z := (U : Set (Y _⦋0⦌).X)ᶜ
  let A := source Y '' (target Y ⁻¹' Z)
  have hZ := isClosed_compl_and_isNowhereDense_compl.mpr ⟨U.is_open', hd⟩
  have hP := isClosedNowhereDense_preimage_of_isOpenMap (target Y).base
    (target Y).continuous (target Y).isOpenMap Z hZ.1 hZ.2
  have hA : IsNowhereDense A :=
    isNowhereDense_image_of_quasiFinite (source Y) _ hP.1 hP.2
  let V : (Y _⦋0⦌).X.Opens := ⟨(closure A)ᶜ, isClosed_closure.isOpen_compl⟩
  refine ⟨V, interior_eq_empty_iff_dense_compl.mp hA, ?_, ?_⟩
  · apply TopologicalSpace.Opens.ext
    change source Y ⁻¹' (closure A)ᶜ = target Y ⁻¹' (closure A)ᶜ
    rw [Set.preimage_compl, Set.preimage_compl,
      (source Y).isOpenMap.preimage_closure_eq_closure_preimage (source Y).continuous,
      (target Y).isOpenMap.preimage_closure_eq_closure_preimage (target Y).continuous,
      saturation_invariant Y sq Z]
  · intro x hx
    by_contra hxU
    obtain ⟨e₀, e₁⟩ := identity_endpoints Y x
    apply hx
    exact subset_closure ⟨_, show target Y _ ∈ Z by rw [e₁]; exact hxU, e₀⟩

include sq in
/-- The first face is finite over an invariant dense open. -/
theorem exists_invariant_finite :
    ∃ V : (Y _⦋0⦌).X.Opens, Dense (V : Set (Y _⦋0⦌).X) ∧
      source Y ⁻¹ᵁ V = target Y ⁻¹ᵁ V ∧ IsFinite (source Y ∣_ V) := by
  have : LocallyQuasiFinite (source Y) := (locallyQuasiFinite_of_etale _).2
  obtain ⟨U, hd, hf⟩ := exists_dense_open_isFinite_of_quasiFinite (source Y)
  obtain ⟨V, hdV, hi, hVU⟩ := exists_invariant_le Y sq U hd
  refine ⟨V, hdV, hi, ?_⟩
  have e : U.ι ''ᵁ (U.ι ⁻¹ᵁ V) = V := by
    rw [Scheme.Hom.image_preimage_eq_opensRange_inf, Scheme.Opens.opensRange_ι, inf_eq_right.mpr hVU]
  have : MorphismProperty.RespectsIso (@IsFinite : MorphismProperty Scheme.{0}) :=
    Stacks.Morphisms.isFinite_isZariskiLocalAtTarget.toRespects
  exact (MorphismProperty.arrow_mk_iso_iff (P := @IsFinite)
    (morphismRestrictRestrict (source Y) U (U.ι ⁻¹ᵁ V) ≪≫ morphismRestrictEq _ e)).mp
      (by infer_instance)

end StackMHS.Betti.EtaleSimplicial
