module

public import StackMHS.Betti.Point.SFT
public import StacksFrontier.AlgebraicGeometry.Spaces.FiniteCoproduct
public import StacksFrontier.AlgebraicGeometry.Spaces.Representability
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import Mathlib.AlgebraicGeometry.Morphisms.UniversallyOpen

/-!
# Simultaneous separated finite-type refinement of two smooth atlases

Given smooth surjections W → U and W → V to quasi-compact schemes,
a single finite collection of affine opens of W still covers both.
Their disjoint union is affine and remains in the big site. Over an
affine base S, if U and V are SFT over S, this gives a common SFT
refinement even when W is not quasi-compact or separated.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace StackMHS.AtlasShrink

variable {W U : Scheme.{0}}

/-- Finitely many affine pieces of the domain suffice to cover the target. -/
theorem finite_cover (f : W ⟶ U) [UniversallyOpen f] [Surjective f] [CompactSpace U] :
    ∃ I : Finset W.affineCover.I₀, ∀ x : U, ∃ i ∈ I, x ∈ Set.range (W.affineCover.f i ≫ f) := by
  let A (i : W.affineCover.I₀) := Set.range (W.affineCover.f i ≫ f)
  have hA : ∀ i, IsOpen (A i) := fun i => (W.affineCover.f i ≫ f).isOpenMap.isOpen_range
  have hc : Set.univ ⊆ ⋃ i, A i := by
    rintro x _
    obtain ⟨w, rfl⟩ := f.surjective x
    obtain ⟨i, y, rfl⟩ := W.affineCover.exists_eq w
    exact Set.mem_iUnion.mpr ⟨i, y, rfl⟩
  obtain ⟨I, hI⟩ := isCompact_univ.elim_finite_subcover A hA hc
  refine ⟨I, fun x => ?_⟩
  simpa only [Set.mem_iUnion, exists_prop, A] using hI (Set.mem_univ x)

abbrev pieces (I : Finset W.affineCover.I₀) : Scheme.{0} :=
  ∐ fun i : I => W.affineCover.X i.val

def inclusion (I : Finset W.affineCover.I₀) : pieces I ⟶ W :=
  Sigma.desc fun i : I => W.affineCover.f i.val

theorem smooth (I : Finset W.affineCover.I₀) : Smooth (inclusion I) := by
  have : IsZariskiLocalAtSource (@Smooth.{0}) :=
    HasRingHomProperty.instIsZariskiLocalAtSource (Q := RingHom.Smooth)
  apply (IsZariskiLocalAtSource.iff_of_openCover (P := @Smooth)
    (sigmaOpenCover (fun i : I => W.affineCover.X i.val))).mpr
  intro (i : I)
  change Smooth (Sigma.ι (fun i : I => W.affineCover.X i.val) i ≫ inclusion I)
  rw [inclusion, Sigma.ι_comp_desc]
  infer_instance

theorem surjective (f : W ⟶ U) (I : Finset W.affineCover.I₀)
    (h : ∀ x : U, ∃ i ∈ I, x ∈ Set.range (W.affineCover.f i ≫ f)) :
    Surjective (inclusion I ≫ f) := by
  constructor
  intro x
  obtain ⟨i, hi, y, rfl⟩ := h x
  refine ⟨(Sigma.ι (fun i : I => W.affineCover.X i.val) ⟨i, hi⟩) y, ?_⟩
  rw [← Scheme.Hom.comp_apply, inclusion, Sigma.ι_comp_desc_assoc]

theorem exists_sft (B : BigFppfSite.{0}) {S : Scheme.{0}} [IsAffine S]
    (_hS : B.Contains S) {W U V : Over S} (hW : B.Contains W.left)
    (f : W ⟶ U) (g : W ⟶ V) [IsSFT U.hom] [IsSFT V.hom]
    [Smooth f.left] [Surjective f.left] [Smooth g.left] [Surjective g.left] :
    ∃ (T : Over S) (j : T ⟶ W), B.Contains T.left ∧ IsSFT T.hom ∧
      Smooth (j ≫ f).left ∧ Surjective (j ≫ f).left ∧
      Smooth (j ≫ g).left ∧ Surjective (j ≫ g).left := by
  classical
  let _ : CompactSpace U.left := QuasiCompact.compactSpace_of_compactSpace U.hom
  let _ : CompactSpace V.left := QuasiCompact.compactSpace_of_compactSpace V.hom
  obtain ⟨I, hI⟩ := finite_cover f.left
  obtain ⟨J, hJ⟩ := finite_cover g.left
  let L := I ∪ J
  let T := Over.mk (inclusion L ≫ W.hom)
  let j : T ⟶ W := Over.homMk (inclusion L) rfl
  have hs := smooth L
  refine ⟨T, j, B.contains_sigma (fun i : L => W.left.affineCover.X i.val)
    (fun i => B.contains_of_isOpenImmersion (W.left.affineCover.f i.val) hW), ?_, ?_, ?_, ?_, ?_⟩
  · change IsSFT (inclusion L ≫ W.hom)
    rw [← Over.w f]
    exact {}
  · exact inferInstanceAs (Smooth (inclusion L ≫ f.left))
  · apply surjective f.left L
    intro x
    obtain ⟨i, hi, h⟩ := hI x
    exact ⟨i, Finset.mem_union.mpr (.inl hi), h⟩
  · exact inferInstanceAs (Smooth (inclusion L ≫ g.left))
  · apply surjective g.left L
    intro x
    obtain ⟨i, hi, h⟩ := hJ x
    exact ⟨i, Finset.mem_union.mpr (.inr hi), h⟩

end StackMHS.AtlasShrink
