module

public import StackMHS.Betti.FiniteTransferFrame
public import StackMHS.Boundary.OrderedStalkGeometry

/-!
# Ordered tuples of sheets of a proper étale morphism

Every ordered distinct space is proper étale over the base and so is each
of its coordinate maps to the covering space. On analytic points, the
fibre parametrizes injections into the original fibre.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory Limits
open StackMHS.Boundary Ordered

namespace StackMHS.Betti.FiniteTransfer

variable {S : Scheme.{0}} (s : S.pt ℂ) {E X : SFT S} (p : E ⟶ X)

/-- Analytic points of the fibre correspond to geometric lifts over ℂ. -/
def fiberLabels (x : X.pt s) : fiber s p x ≃ OrderedStalk.labels p.hom x.val.hom where
  toFun y := ⟨y.val.val.hom, congrArg (fun z => z.val.hom) y.property⟩
  invFun y := ⟨⟨⟨y.val⟩, by
    have he : p.hom.pt (⟨y.val⟩ : E.X.pt ℂ) = x.val := Scheme.pt.ext y.property
    rw [← p.pt_over, he]
    exact x.property⟩, Subtype.ext (Scheme.pt.ext y.property)⟩
  left_inv y := rfl
  right_inv y := rfl

variable [IsProper p.hom] [Etale p.hom]

omit [Etale p.hom] in
private theorem proper_power (n : ℕ) : IsProper (fibrePowerProj p.hom n) := by
  induction n with
  | zero => exact inferInstanceAs (IsProper (𝟙 X.X))
  | succ n ih =>
    rw [fibrePowerProj_succ]
    infer_instance

omit [IsProper p.hom] in
private theorem etale_power (n : ℕ) : Etale (fibrePowerProj p.hom n) := by
  induction n with
  | zero => exact inferInstanceAs (Etale (𝟙 X.X))
  | succ n ih =>
    rw [fibrePowerProj_succ]
    infer_instance

theorem proper_tuplePoint (n : ℕ) : IsProper (point p.hom n) := by
  have : IsClosedImmersion (distinctOpen p.hom n).ι := by
    apply IsClosedImmersion.of_isPreimmersion
    rw [Scheme.Opens.range_ι]
    exact isClosed_fibrePowerDistinctLocus p.hom n
  have := proper_power p n
  unfold point
  infer_instance

/-- The space of ordered distinct tuples of sheets. -/
def tupleSpace (n : ℕ) : SFT S :=
  have := proper_tuplePoint p n
  have : IsSFT (point p.hom n) := {}
  ⟨(distinctOpen p.hom n).toScheme, point p.hom n ≫ X.π⟩

/-- Projection of a tuple to the common image of its entries. -/
def tupleBase (n : ℕ) : tupleSpace p n ⟶ X := ⟨point p.hom n, rfl⟩

instance proper_tupleBase (n : ℕ) : IsProper (tupleBase p n).hom :=
  proper_tuplePoint p n

instance etale_tupleBase (n : ℕ) : Etale (tupleBase p n).hom := by
  have := etale_power p n
  change Etale ((distinctOpen p.hom n).ι ≫ fibrePowerProj p.hom n)
  infer_instance

/-- Evaluation at a given index. -/
def tupleEntry {n : ℕ} (i : Fin n) : tupleSpace p n ⟶ E :=
  ⟨(distinctOpen p.hom n).ι ≫ fibrePowerLeg p.hom n i, by
    change ((distinctOpen p.hom n).ι ≫ fibrePowerLeg p.hom n i) ≫ E.π = point p.hom n ≫ X.π
    rw [← p.over, ← Category.assoc _ p.hom, Category.assoc (distinctOpen p.hom n).ι,
      fibrePowerLeg_comp]⟩

@[reassoc (attr := simp)]
theorem tupleEntry_over {n : ℕ} (i : Fin n) : tupleEntry p i ≫ p = tupleBase p n := by
  apply SFT.Hom.ext
  change ((distinctOpen p.hom n).ι ≫ fibrePowerLeg p.hom n i) ≫ p.hom = point p.hom n
  rw [Category.assoc, fibrePowerLeg_comp]

instance proper_tupleEntry {n : ℕ} (i : Fin n) : IsProper (tupleEntry p i).hom := by
  have : IsProper ((tupleEntry p i).hom ≫ p.hom) := by
    rw [← SFT.comp_hom, tupleEntry_over]
    infer_instance
  exact IsProper.of_comp _ p.hom

instance etale_tupleEntry {n : ℕ} (i : Fin n) : Etale (tupleEntry p i).hom := by
  have : Etale ((tupleEntry p i).hom ≫ p.hom) := by
    rw [← SFT.comp_hom, tupleEntry_over]
    infer_instance
  exact Etale.of_comp _ p.hom

/-- Ordered distinct analytic tuples identify with injections of the indexing set. -/
def tupleEquiv (n : ℕ) (x : X.pt s) :
    fiber s (tupleBase p n) x ≃ (Fin n ↪ fiber s p x) :=
  (fiberLabels s (tupleBase p n) x).trans
    ((OrderedStalk.embeddingEquiv p.hom x.val.hom n).trans
      (Equiv.embeddingCongr (Equiv.refl _) (fiberLabels s p x).symm))

@[simp] theorem tupleEquiv_apply (n : ℕ) (x : X.pt s) (b : fiber s (tupleBase p n) x)
    (i : Fin n) : (tupleEquiv s p n x b i).val = (tupleEntry p i).pt b.val := rfl

end StackMHS.Betti.FiniteTransfer
