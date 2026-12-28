module

public import StackMHS.Descent.FiniteClosedCharts
public import StackMHS.Descent.DoubleCechScheme
public import StackMHS.Boundary.ClosedDescent

/-!
# Betti descent for finite unramified surjections

After an étale cover, the map can be covered on its source by clopen
pieces that are closed immersions into the target. Every singular simplex
upstairs lies in a single piece. Thus the kernel on actual singular
cochains is acyclic by proper excision for finite closed covers.
A double Čech comparison then descends this result from the étale chart
in every integer cohomological degree.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Betti
open StackMHS.Descent StackMHS.Descent.SimplicialBetti StackMHS.Descent.SimplicialCell
open scoped Simplicial

namespace StackMHS.Boundary.FiniteClosedDescent

open ClosedCover

variable {S : Scheme.{0}} {Y Z : SFT S}

/-- Choose finitely many clopen pieces above the whole target. -/
theorem finite_family [CompactSpace S] {p : Y ⟶ Z} (hp : HasClosedPieces p.hom) :
    ∃ (ι : Type) (_ : Finite ι) (W : ι → SFT S) (j : ∀ k, W k ⟶ Y),
      (∀ k, IsOpenImmersion (j k).hom) ∧ (∀ k, IsClosedImmersion (j k).hom) ∧
      (∀ k, IsClosedImmersion (j k ≫ p).hom) ∧ (∀ y : Y.X, ∃ k, y ∈ Set.range (j k).hom) := by
  classical
  have : CompactSpace Y.X := QuasiCompact.compactSpace_of_compactSpace Y.π
  choose V f ho hc hm using hp
  have h : Set.univ ⊆ ⋃ y, Set.range (f y) := fun y _ => Set.mem_iUnion.mpr ⟨y, hm y⟩
  obtain ⟨I, hI⟩ := isCompact_univ.elim_finite_subcover _
    (fun y => (f y).isOpenEmbedding.isOpen_range) h
  have closed (k : I) : IsClosedImmersion (f k.val) := IsClosedImmersion.of_comp _ p.hom
  have sft (k : I) : IsSFT (f k.val) := {}
  let W : I → SFT S := fun k => ⟨V k.val, f k.val ≫ Y.π⟩
  let j : ∀ k, W k ⟶ Y := fun k => ⟨f k.val, rfl⟩
  refine ⟨I, inferInstance, W, j, fun k => ho k.val, closed, fun k => hc k.val, ?_⟩
  intro y
  obtain ⟨k, hk, hx⟩ := Set.mem_iUnion₂.mp (hI (Set.mem_univ y))
  exact ⟨⟨k, hk⟩, hx⟩

variable (s : S.pt ℂ) {A : Type} [AddCommGroup A] {i j : ℤ}

/-- A cochain on a clopen cover is detected by its restrictions. The
chosen clopen pieces need not be pairwise disjoint. -/
theorem cochain_zero {ι : Type} {W : ι → SFT S} (u : ∀ k, W k ⟶ Y)
    [∀ k, IsOpenImmersion (u k).hom] [∀ k, IsClosedImmersion (u k).hom]
    (hcov : ∀ y : Y.X, ∃ k, y ∈ Set.range (u k).hom)
    (x : (complex s A Y).E i) (hx : ∀ k, (res s A (u k)).f i x = 0) : x = 0 := by
  cases i with
  | negSucc _ => exact Subsingleton.elim _ _
  | ofNat n =>
    refine Betti.eval_ext n rfl fun t => ?_
    let a := (Y.π.anSupport s).comp t
    obtain ⟨k, hk⟩ := hcov (a (vertex 0))
    have hc : IsClopen (Set.range (u k).hom) :=
      ⟨(u k).hom.isClosedEmbedding.isClosed_range, (u k).hom.isOpenEmbedding.isOpen_range⟩
    have ht : a ⁻¹' Set.range (u k).hom = Set.univ :=
      (hc.preimage a.continuous).eq_univ ⟨vertex 0, hk⟩
    exact (vanish_iff s _ n x).mp ((res_zero_iff _).mp (hx k)) t
      (fun z => ht.ge (Set.mem_univ z))

theorem res_comp {W : SFT S} (u : W ⟶ Y) (p : Y ⟶ Z) (x : (complex s A Z).E i) :
    (res s A (u ≫ p)).f i x = (res s A u).f i ((res s A p).f i x) := by
  rw [res, SFT.comp_an, pull_comp]
  rfl

/-- Closed-cover acyclicity applied to the pieces of the source. -/
theorem primitive [CompactSpace S] {p : Y ⟶ Z} [Surjective p.hom]
    (hp : HasClosedPieces p.hom) (e : i + 1 = j) (x : (complex s A Z).E j)
    (hx : (complex s A Z).Cycle x) (hz : (res s A p).f j x = 0) :
    ∃ y : (complex s A Z).E i, (complex s A Z).d e y = x ∧ (res s A p).f i y = 0 := by
  obtain ⟨ι, hι, W, u, ho, hc, hcp, hcov⟩ := finite_family hp
  have hZ (z : Z.X) : ∃ k, z ∈ Set.range (u k ≫ p).hom := by
    obtain ⟨y, rfl⟩ := p.hom.surjective z
    obtain ⟨k, b, rfl⟩ := hcov y
    exact ⟨k, b, rfl⟩
  obtain ⟨y, hy, hv⟩ := ClosedCover.primitive s (fun k => u k ≫ p) hZ e x hx
    (fun k => by rw [res_comp, hz, map_zero])
  exact ⟨y, hy, cochain_zero s u hcov _ fun k => (res_comp s (u k) p y).symm.trans (hv k)⟩

variable (R : Type) [Ring R] (a : ℤ)

/-- Descent for the split chart with any coefficient ring. -/
theorem bijective_of_closed_pieces [CompactSpace S] (p : Y ⟶ Z) [Surjective p.hom]
    (hp : HasClosedPieces p.hom) :
    Function.Bijective (DoubleCech.fromBase (SFT.anFunctor s) R a p) := by
  let q := (SFT.anFunctor s).map p
  have hk : EdgeKernelAcyclic (CechRows.singular R) (CechRows.diagram q) := by
    intro i j e x hx h
    obtain ⟨y, hy, hv⟩ := primitive s hp e x hx ((edge_zero q _).mp h)
    exact ⟨y, hy, (edge_zero q _).mpr hv⟩
  let e := Realization.cechIso (SFT.anFunctor s) (Arrow.mk p)
  exact bijective_comparisonS _ _ _ _
    (Realization.rowExact_realize _ _ _ (Realization.rowExact_iso _ e
      (CechRows.rowExact q R)))
    (Realization.kernelAcyclic_realize _ _ _ (Realization.kernelAcyclic_iso _ e hk))

open DoubleCech

/-- Every row after pulling back to the étale Čech nerve has closed pieces,
since the row base maps to the splitting chart by its first projection. -/
theorem bijective_from_chart [CompactSpace S] {V : SFT S} {p : Y ⟶ Z} {q : V ⟶ Z}
    [Surjective p.hom] (h : HasClosedPieces (pullback.snd p.hom q.hom))
    (P : Family q p) : Function.Bijective (fromFirst (SFT.anFunctor s) R a P) := by
  apply Bisimplicial.bijective_comparisonS
  intro i b
  have := over_surjective P (op ⦋i⦌)
  apply bijective_of_closed_pieces s R b (P.over (op ⦋i⦌))
  exact h.along (SFT.isPullback_hom (P.cart _)).flip (CechBaseChange.proj q _ 0).hom
    (congrArg SFT.Hom.hom (CechBaseChange.proj_comp q _ 0))

/-- Descent through the double Čech diagram of a finite unramified
surjection and a single affine étale splitting chart. -/
theorem bijective_fromBase [IsAffine S] (p : Y ⟶ Z)
    [IsFinite p.hom] [Unramified p.hom] [Surjective p.hom] :
    Function.Bijective (fromBase (SFT.anFunctor s) R a p) := by
  obtain ⟨V, q, he, hs, h⟩ := HasClosedPieces.exists_sft_cover p
  let P := canonical p q
  let Q := canonical q p
  have hP := bijective_fromFirst P s R a
  have hQ := bijective_from_chart s R a h Q
  have hq := DoubleCech.bijective_fromBase s R a q
  have e : ⇑(fromBase (SFT.anFunctor s) R a p) =
      (transfer P Q (SFT.anFunctor s) R a hP hQ) ∘ fromBase (SFT.anFunctor s) R a q :=
    funext fun x => (transfer_fromBase P Q (SFT.anFunctor s) R a hP hQ x).symm
  rw [e]
  exact (transfer P Q (SFT.anFunctor s) R a hP hQ).bijective.comp hq

variable [IsAffine S] (p : Arrow (SFT S))
    [IsFinite p.hom.hom] [Unramified p.hom.hom] [Surjective p.hom.hom]

/-- The actual geometric augmentation is bijective, without a choice
of chart or a splitting assumption in the statement. -/
theorem bijective_comparison :
    Function.Bijective (comparisonS (SFT.anFunctor s) R a p.augmentedCechNerve) :=
  bijective_fromBase s R a p.hom

/-- Descent as an equivalence of rational or general singular groups. -/
def cechEquiv :
    cohom R (p.right.pt s) a ≃ₗ[R] HB s R p.cechNerve a :=
  LinearEquiv.ofBijective (comparisonS _ _ _ _) (bijective_comparison s R a p)

@[simp] theorem cechEquiv_apply (x : cohom R (p.right.pt s) a) :
    cechEquiv s R a p x = comparisonS (SFT.anFunctor s) R a p.augmentedCechNerve x := rfl

end StackMHS.Boundary.FiniteClosedDescent
