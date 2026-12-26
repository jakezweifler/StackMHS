module

public import StackMHS.Boundary.FiniteClosed
public import StackMHS.Betti.Point.Limits
public import StackMHS.Betti.Excision
public import StackMHS.Geometry.QuasiProjectiveCoproduct

/-!
# A finite family of closed immersions as a Čech cover

Form the coproduct of a finite family of closed subschemes. Every singular
simplex of the coproduct lies in a single summand, by connectedness.
Consequently the pullback along the resulting arrow has acyclic kernel.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry OAI.NumberTheory.Transcendence
open OAI.NumberTheory.Transcendence.Betti

namespace StackMHS.Boundary

/-- A finite closed cover over a general base. Neither smoothness nor a
local-section hypothesis is part of the data. -/
structure ClosedFamily {S : Scheme.{0}} (Z : SFT S) (ι : Type) where
  piece : ι → SFT S
  inc : ∀ i, piece i ⟶ Z
  [closed : ∀ i, IsClosedImmersion (inc i).hom]
  cover : ∀ z : Z.X, ∃ i, z ∈ Set.range (inc i).hom

attribute [instance] ClosedFamily.closed

namespace ClosedFamily

open ClosedCover

variable {S : Scheme.{0}} {Z : SFT S} {ι : Type} [Finite ι] (D : ClosedFamily Z ι)

/-- The actual morphism whose Čech nerve we will use. -/
abbrev arrow : Arrow (SFT S) := Arrow.mk (Sigma.desc D.inc)

/-- Inclusion of a summand. -/
abbrev summand (k : ι) : D.piece k ⟶ D.arrow.left := Sigma.ι D.piece k

@[simp] theorem summand_arrow (k : ι) : D.summand k ≫ D.arrow.hom = D.inc k :=
  Sigma.ι_comp_desc D.inc k

instance summand_open (k : ι) : IsOpenImmersion (D.summand k).hom :=
  SFTSum.inclusion_open D.piece k

instance summand_closed (k : ι) : IsClosedImmersion (D.summand k).hom :=
  SFTSum.inclusion_closed D.piece k

theorem summand_cover (x : D.arrow.left.X) : ∃ k, x ∈ Set.range (D.summand k).hom :=
  SFTSum.inclusion_cover D.piece x

/-- The coproduct arrow is surjective on the underlying scheme topological spaces. -/
instance surjective : Surjective D.arrow.hom.hom := by
  constructor
  intro z
  obtain ⟨k, x, rfl⟩ := D.cover z
  refine ⟨(D.summand k).hom x, ?_⟩
  change (D.summand k ≫ D.arrow.hom).hom x = _
  rw [D.summand_arrow]

variable (s : S.pt ℂ) {A : Type} [AddCommGroup A] {i j : ℤ}

/-- Every simplex is supported in a single summand, including 0-simplices. -/
theorem simplex_summand {n : ℕ} (t : C(simplex n, D.arrow.left.pt s)) :
    ∃ k : ι, ∀ x, (t x).val.support ∈ Set.range (D.summand k).hom := by
  let a := (D.arrow.left.π.anSupport s).comp t
  obtain ⟨k, hk⟩ := D.summand_cover (a (vertex 0))
  have hc : IsClopen (Set.range (D.summand k).hom) :=
    ⟨(D.summand k).hom.isClosedEmbedding.isClosed_range,
      (D.summand k).hom.isOpenEmbedding.isOpen_range⟩
  have ht : a ⁻¹' Set.range (D.summand k).hom = Set.univ :=
    (hc.preimage a.continuous).eq_univ ⟨vertex 0, hk⟩
  exact ⟨k, fun x => ht.ge (Set.mem_univ x)⟩

/-- A cochain vanishes on a finite disjoint union if it vanishes on the summands. -/
theorem cochain_zero (x : (complex s A D.arrow.left).E i)
    (h : ∀ k, (res s A (D.summand k)).f i x = 0) : x = 0 := by
  cases i with
  | negSucc _ => exact Subsingleton.elim _ _
  | ofNat n =>
    refine Betti.eval_ext n rfl fun t => ?_
    obtain ⟨k, hk⟩ := D.simplex_summand s t
    exact (vanish_iff s _ n x).mp ((res_zero_iff _).mp (h k)) t hk

theorem res_comp (k : ι) (x : (complex s A Z).E i) :
    (res s A (D.summand k)).f i ((res s A D.arrow.hom).f i x) = (res s A (D.inc k)).f i x := by
  change ((res s A (D.summand k)).comp (res s A D.arrow.hom)).f i x = _
  rw [res, res, ← pull_comp, ← SFT.comp_an, D.summand_arrow]

/-- Vanishing upstairs is precisely simultaneous vanishing on the pieces. -/
theorem res_zero (x : (complex s A Z).E i) :
    (res s A D.arrow.hom).f i x = 0 ↔ ∀ k, (res s A (D.inc k)).f i x = 0 := by
  constructor
  · intro h k
    rw [← D.res_comp s k x, h, map_zero]
  · intro h
    exact D.cochain_zero s _ (fun k => (D.res_comp s k x).trans (h k))

/-- The restriction kernel for the single closed-cover arrow is acyclic,
with the excision input already discharged. -/
theorem primitive (e : i + 1 = j) (x : (complex s A Z).E j) (hx : (complex s A Z).Cycle x)
    (hz : (res s A D.arrow.hom).f j x = 0) :
    ∃ y : (complex s A Z).E i, (complex s A Z).d e y = x ∧ (res s A D.arrow.hom).f i y = 0 := by
  obtain ⟨y, hy, hv⟩ := ClosedCover.primitive s D.inc D.cover e x hx ((D.res_zero s x).mp hz)
  exact ⟨y, hy, (D.res_zero s y).mpr hv⟩

end ClosedFamily

end StackMHS.Boundary
