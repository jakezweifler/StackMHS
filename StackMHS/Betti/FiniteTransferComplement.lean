module

public import StackMHS.Betti.FiniteTransferScheme
public import StackMHS.Betti.Point.Sub
public import StackMHS.Betti.An.SFT
public import Mathlib.AlgebraicGeometry.Morphisms.Etale

/-!
# Removing a sheet of a proper étale cover

After base change along the cover itself, the diagonal is an open and
closed section. The complement is again proper étale. Over an analytic
point of the new base its fiber is the old fiber minus the chosen point.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace StackMHS.Betti.FiniteTransfer

variable {S : Scheme.{0}} (s : S.pt ℂ)
    {E X : SFT S} (p : E ⟶ X)

/-- Self-fiber product in the explicit model with scheme diagonal. -/
abbrev pair : SFT S := ⟨pullback p.hom p.hom, pullback.fst _ _ ≫ E.π⟩

def fst : pair p ⟶ E := ⟨pullback.fst _ _, rfl⟩

def snd : pair p ⟶ E :=
  ⟨pullback.snd _ _, by
    change pullback.snd _ _ ≫ E.π = pullback.fst _ _ ≫ E.π
    rw [← p.over, pullback.condition_assoc]⟩

theorem pair_square : IsPullback (fst p) (snd p) p p :=
  SFT.isPullback_of_hom (IsPullback.of_hasPullback p.hom p.hom)

def diag : E ⟶ pair p :=
  ⟨pullback.diagonal p.hom, by
    change pullback.diagonal p.hom ≫ pullback.fst _ _ ≫ _ = _
    rw [pullback.diagonal_fst_assoc]⟩

@[simp] theorem diag_fst : diag p ≫ fst p = 𝟙 _ := SFT.Hom.ext (pullback.diagonal_fst _)
@[simp] theorem diag_snd : diag p ≫ snd p = 𝟙 _ := SFT.Hom.ext (pullback.diagonal_snd _)

variable [IsProper p.hom] [Etale p.hom]

instance diag_open : IsOpenImmersion (diag p).hom :=
  inferInstanceAs (IsOpenImmersion (pullback.diagonal p.hom))

instance diag_closed : IsClosedImmersion (diag p).hom :=
  inferInstanceAs (IsClosedImmersion (pullback.diagonal p.hom))

/-- Open complement of the diagonal. -/
def away : (pair p).X.Opens :=
  ⟨(Set.range (diag p).hom)ᶜ, (diag p).hom.isClosedEmbedding.isClosed_range.isOpen_compl⟩

variable [IsLocallyNoetherian S]

abbrev rest : SFT S := (pair p).openSub (away p)

abbrev incl : rest p ⟶ pair p := (pair p).openImm (away p)

instance incl_closed : IsClosedImmersion (incl p).hom := by
  refine IsClosedImmersion.of_isPreimmersion _ ?_
  rw [SFT.openImm_hom, Scheme.Opens.range_ι]
  exact (diag p).hom.isOpenEmbedding.isOpen_range.isClosed_compl

/-- Projection to the selected point of the original fiber. -/
abbrev selected : rest p ⟶ E := incl p ≫ fst p

/-- Projection to a distinct point of the original fiber. -/
abbrev other : rest p ⟶ E := incl p ≫ snd p

instance selected_proper : IsProper (selected p).hom := by
  have : IsProper (fst p).hom := inferInstanceAs (IsProper (pullback.fst p.hom p.hom))
  rw [SFT.comp_hom]
  infer_instance

instance selected_etale : Etale (selected p).hom := by
  have : Etale (fst p).hom := inferInstanceAs (Etale (pullback.fst p.hom p.hom))
  rw [SFT.comp_hom]
  infer_instance

omit [Etale p.hom] in
@[reassoc] theorem selected_comp : selected p ≫ p = other p ≫ p := by
  rw [selected, other, Category.assoc, Category.assoc, (pair_square p).w]

theorem selected_ne_other (x : (rest p).pt s) : (selected p).pt x ≠ (other p).pt x := by
  intro he
  let z := (incl p).pt x
  have h : z ∈ Set.range (diag p).pt := by
    let y := (fst p).pt z
    refine ⟨y, (cart s (pair_square p) y y rfl).unique ?_ ?_⟩
    · change (fst p).pt ((diag p).pt y) = y ∧ (snd p).pt ((diag p).pt y) = y
      constructor
      · rw [← SFT.pt_comp, diag_fst, SFT.pt_id]
      · rw [← SFT.pt_comp, diag_snd, SFT.pt_id]
    · exact ⟨rfl, he.symm⟩
  have hz := ((incl p).mem_range_analytic_pt z).mp ⟨x, rfl⟩
  rw [SFT.openImm_hom, Scheme.Opens.range_ι] at hz
  exact hz (((diag p).mem_range_analytic_pt z).mp h)

theorem pair_lift (y z : E.pt s) (hy : p.pt y = p.pt z) (hne : y ≠ z) :
    ∃! x : (rest p).pt s, (selected p).pt x = y ∧ (other p).pt x = z := by
  obtain ⟨a, ⟨ha, hb⟩, unique⟩ := cart s (pair_square p) z y hy
  have h : a ∈ Set.range (incl p).pt := by
    rw [SFT.Hom.mem_range_analytic_pt, SFT.openImm_hom, Scheme.Opens.range_ι]
    change a.val.support ∉ Set.range (diag p).hom
    rw [← SFT.Hom.mem_range_analytic_pt]
    rintro ⟨e,rfl⟩
    change (fst p).pt ((diag p).pt e) = y at ha
    change (snd p).pt ((diag p).pt e) = z at hb
    rw [← SFT.pt_comp, diag_fst, SFT.pt_id] at ha
    rw [← SFT.pt_comp, diag_snd, SFT.pt_id] at hb
    exact hne (ha.symm.trans hb)
  obtain ⟨x,rfl⟩ := h
  exact ⟨x, ⟨ha,hb⟩, fun x' hx => ((incl p).isOpenEmbedding_pt s).injective (unique _ hx)⟩

/-- Fiber of a morphism on analytic points. -/
abbrev fiber (x : X.pt s) := { y : E.pt s // p.pt y = x }

instance finite_fiber (x : X.pt s) : Finite (fiber s p x) :=
  ((cover s p).finite x).to_subtype

def restEquiv (y : E.pt s) :
    fiber s (selected p) y ≃ {z : fiber s p (p.pt y) // z ≠ ⟨y,rfl⟩} := by
  let v : fiber s (selected p) y → {z : fiber s p (p.pt y) // z ≠ ⟨y,rfl⟩} :=
    fun x => ⟨⟨(other p).pt x.val, by
      rw [← SFT.pt_comp, ← selected_comp, SFT.pt_comp, x.property]⟩, by
        intro h
        exact selected_ne_other s p _ (x.property.trans (congrArg Subtype.val h).symm)⟩
  refine Equiv.ofBijective v ⟨?_, ?_⟩
  · intro a b hab
    have he : (other p).pt a.val = (other p).pt b.val :=
      congrArg (fun t => t.val.val) hab
    have hm : p.pt y = p.pt ((other p).pt a.val) := (v a).val.property.symm
    have hn : y ≠ (other p).pt a.val :=
      fun h => selected_ne_other s p _ (a.property.trans h)
    exact Subtype.ext ((pair_lift s p y _ hm hn).unique
      ⟨a.property, rfl⟩ ⟨b.property, he.symm⟩)
  · intro z
    obtain ⟨x, ⟨hx, hz⟩, _⟩ := pair_lift s p y z.val.val z.val.property.symm
      (fun h => z.property (Subtype.ext h.symm))
    exact ⟨⟨x,hx⟩, Subtype.ext (Subtype.ext hz)⟩

theorem card_selected (y : E.pt s) :
    Nat.card (fiber s (selected p) y) = Nat.card (fiber s p (p.pt y)) - 1 := by
  classical
  let := Fintype.ofFinite (fiber s p (p.pt y))
  rw [Nat.card_congr (restEquiv s p y), Nat.card_eq_fintype_card, Nat.card_eq_fintype_card,
    Fintype.card_subtype_compl, Fintype.card_subtype_eq]

end StackMHS.Betti.FiniteTransfer
