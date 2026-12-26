module

public import StackMHS.Betti.FiniteTransferComplement

/-!
# Pointed splitting covers for proper étale morphisms

At any fixed analytic point x a further proper étale cover, with a point
above x, trivializes the fibers of the given morphism. Induct on the
number of sheets at x. Removing the chosen point of the fiber reduces
this number by one. If the fiber is empty, restrict to the open and
closed complement of the image. No constant-degree hypothesis is used.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace StackMHS.Betti.FiniteTransfer

variable {S : Scheme.{0}} (s : S.pt ℂ) {E X : SFT S} (p : E ⟶ X)

/-- A finite family of sections over a proper étale base change,
enumerating every analytic fiber of the base change once. -/
structure Frame where
  base : SFT S
  g : base ⟶ X
  proper : IsProper g.hom
  etale : Etale g.hom
  size : ℕ
  u : Fin size → (base ⟶ E)
  over : ∀ i, u i ≫ p = g
  enumerates : ∀ (b : base.pt s) (e : E.pt s), p.pt e = g.pt b → ∃! i, (u i).pt b = e

attribute [instance] Frame.proper Frame.etale

variable [IsProper p.hom] [Etale p.hom]

omit [Etale p.hom] in
theorem mem_range_pt (x : X.pt s) :
    x ∈ Set.range p.pt ↔ x.val.support ∈ Set.range p.hom := by
  constructor
  · rintro ⟨y, rfl⟩
    exact ⟨y.val.support, (Scheme.pt.support_pt _ _).symm⟩
  · rintro ⟨y,hy⟩
    have h : x.val ∈ Set.range p.hom.imageι.pt := by
      rw [Scheme.Hom.range_pt_support]
      exact ⟨p.hom.toImage y, by rw [← Scheme.Hom.comp_apply, Scheme.Hom.toImage_imageι, hy]⟩
    obtain ⟨z,hz⟩ := h
    have : IsProper (p.hom.toImage ≫ p.hom.imageι) := by rw [Scheme.Hom.toImage_imageι]; infer_instance
    have : IsProper p.hom.toImage := IsProper.of_comp _ p.hom.imageι
    obtain ⟨a,ha⟩ := Descent.SchemeDescent.surjective_pt p.hom.toImage z
    have he : p.hom.pt a = x.val := by
      rw [← p.hom.toImage_imageι, Scheme.pt.pt_comp, ha, hz]
    exact ⟨⟨a, by rw [← p.pt_over, he]; exact x.property⟩, Subtype.ext he⟩

variable [IsLocallyNoetherian S]

/-- A frame containing x when the original fiber at x is empty. -/
theorem empty_frame (x : X.pt s) (hx : x ∉ Set.range p.pt) :
    ∃ A : Frame s p, x ∈ Set.range A.g.pt := by
  let U : X.X.Opens := ⟨(Set.range p.hom)ᶜ, p.hom.isClosedMap.isClosed_range.isOpen_compl⟩
  let g := X.openImm U
  have : IsClosedImmersion g.hom := by
    refine IsClosedImmersion.of_isPreimmersion _ ?_
    rw [SFT.openImm_hom, Scheme.Opens.range_ι]
    exact p.hom.isOpenMap.isOpen_range.isClosed_compl
  have he (b : (X.openSub U).pt s) (e : E.pt s) (h : p.pt e = g.pt b) : False := by
    have h₁ := (g.mem_range_analytic_pt (g.pt b)).mp ⟨b,rfl⟩
    rw [SFT.openImm_hom, Scheme.Opens.range_ι] at h₁
    exact h₁ ((mem_range_pt s p _).mp ⟨e,h⟩)
  let A : Frame s p :=
    ⟨_, g, inferInstance, inferInstance, 0, Fin.elim0, fun i => i.elim0,
      fun b e h => (he b e h).elim⟩
  refine ⟨A, (g.mem_range_analytic_pt x).mpr ?_⟩
  rw [SFT.openImm_hom, Scheme.Opens.range_ι]
  exact fun h => hx ((mem_range_pt s p x).mpr h)

/-- Prepend the formerly selected point to a frame for the other sheets. -/
def prepend (A : Frame s (selected p)) : Frame s p where
  base := A.base
  g := A.g ≫ p
  proper := by rw [SFT.comp_hom]; infer_instance
  etale := by rw [SFT.comp_hom]; infer_instance
  size := A.size + 1
  u := Fin.cons A.g (fun i => A.u i ≫ other p)
  over := by
    intro i
    cases i using Fin.cases with
    | zero => rfl
    | succ i =>
      rw [Fin.cons_succ, Category.assoc, ← selected_comp, ← Category.assoc, A.over]
  enumerates := by
    intro b e he
    have ha (i : Fin A.size) : (selected p).pt ((A.u i).pt b) = A.g.pt b := by
      rw [← SFT.pt_comp, A.over]
    by_cases h : A.g.pt b = e
    · refine ⟨0, h, ?_⟩
      intro j hj
      cases j using Fin.cases with
      | zero => rfl
      | succ j =>
        simp only [Fin.cons_succ, SFT.pt_comp] at hj
        exact (selected_ne_other s p _ (((ha j).trans h).trans hj.symm)).elim
    · obtain ⟨z, ⟨hz, hz'⟩, hu⟩ := pair_lift s p (A.g.pt b) e he.symm h
      obtain ⟨i, hi, hi'⟩ := A.enumerates b z hz
      refine ⟨i.succ, by simp only [Fin.cons_succ, SFT.pt_comp, hi, hz'], ?_⟩
      intro j hj
      cases j using Fin.cases with
      | zero => exact (h hj).elim
      | succ j =>
        rw [Fin.cons_succ, SFT.pt_comp] at hj
        exact congrArg Fin.succ (hi' j (hu _ ⟨ha j,hj⟩))

/-- A splitting cover through every analytic point. -/
theorem exists_frame (x : X.pt s) : ∃ A : Frame s p, x ∈ Set.range A.g.pt := by
  generalize hn : Nat.card (fiber s p x) = n
  induction n generalizing E X with
  | zero =>
    apply empty_frame
    rintro ⟨y,hy⟩
    have : Nonempty (fiber s p x) := ⟨⟨y,hy⟩⟩
    exact Nat.card_pos.ne' hn
  | succ n ih =>
    have hn' : 0 < Nat.card (fiber s p x) := by omega
    obtain ⟨y,hy⟩ := (Nat.card_pos_iff.mp hn').1.some
    obtain ⟨A,b,hb⟩ := ih (selected p) y (by rw [card_selected, hy, hn, Nat.succ_sub_one])
    exact ⟨prepend s p A, b, by change (A.g ≫ p).pt b = x; rw [SFT.pt_comp, hb, hy]⟩

end StackMHS.Betti.FiniteTransfer
