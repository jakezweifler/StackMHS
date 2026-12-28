module

public import StackMHS.Hodge.FiniteTransferGroupoidProjector

/-!
# The groupoid Reynolds splitting in every integer degree

In nonnegative degrees this is the splitting given by the finite
étale transfer and the vertex edge map. Below zero both groups vanish,
since their weight bounds are incompatible. The formula for the
projector uses the actual pullback and transfer in every degree.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open Stacks.Groupoids StackMHS.Betti StackMHS.Descent.Groupoid

namespace StackMHS.GroupoidBetti

private theorem zero_of_bounds (X : MHSCat.{0}) (i : ℤ) (hi : i < 0)
    (h : X.str.W (-1) = ⊥ ∧ X.str.W (2*i) = ⊤) : IsZero X := by
  have htb : (⊤ : Submodule ℚ X) ≤ ⊥ :=
    h.2.ge.trans ((X.str.monoW (by omega)).trans h.1.le)
  have hz (x : X) : x = 0 := by
    have h0 : x ∈ (⊥ : Submodule ℚ X) := htb Submodule.mem_top
    rwa [Submodule.mem_bot] at h0
  exact MHSCat.isZero_iff_subsingleton.mpr ⟨fun x y => (hz x).trans (hz y).symm⟩

variable {K : Type} [Field K] (s : K →+* ℂ)
    (G : GroupoidScheme (Sp K)) [IsSFT G.objects.hom] [IsSFT G.arrows.hom]

theorem isZero_of_neg (i : ℤ) (hi : i < 0) : IsZero (cohomology s i G) :=
  zero_of_bounds _ i hi (weights s i G)

omit [IsSFT G.arrows.hom] in
private theorem objects_isZero_of_neg (i : ℤ) (hi : i < 0) :
    IsZero ((schemeCohomology s i).obj (op (objects G))) :=
  zero_of_bounds _ i hi (scheme_weights s i (objects G))

/-- Restriction to the scheme of objects in all integer degrees. -/
def objectRestrictionInt : ∀ i : ℤ,
    cohomology s i G ⟶ (schemeCohomology s i).obj (op (objects G))
  | .ofNat n => objectRestriction s G n
  | .negSucc _ => 0

@[simp] theorem objectRestrictionInt_natCast (n : ℕ) :
    objectRestrictionInt s G n = objectRestriction s G n := rfl

@[reassoc] theorem objectRestrictionInt_natural {G H : GroupoidScheme (Sp K)}
    [IsSFT G.objects.hom] [IsSFT G.arrows.hom] [IsSFT H.objects.hom] [IsSFT H.arrows.hom]
    (i : ℤ) (f : GroupoidScheme.Hom G H) :
    pull s i f ≫ objectRestrictionInt s G i =
      objectRestrictionInt s H i ≫ (schemeCohomology s i).map (mapOver f.mapObjects).op := by
  cases i with
  | ofNat n => exact objectRestriction_natural s n f
  | negSucc n => exact (isZero_of_neg s H _ (by omega)).eq_of_src _ _

variable [IsProper (source G).hom] [Etale (source G).hom]

/-- The retraction given by transfer, or the unique zero map below degree zero. -/
def objectRetractionInt : ∀ i : ℤ,
    (schemeCohomology s i).obj (op (objects G)) ⟶ cohomology s i G
  | .ofNat n => objectRetraction s G n
  | .negSucc _ => 0

@[simp] theorem objectRetractionInt_natCast (n : ℕ) :
    objectRetractionInt s G n = objectRetraction s G n := rfl

abbrev sourceTransferInt (i : ℤ) :
    (schemeCohomology s i).obj (op (arrows G)) ⟶ (schemeCohomology s i).obj (op (objects G)) :=
  FiniteTransfer.morphism s (source G) i

/-- The ordinary Reynolds average on the cohomology of the object scheme. -/
abbrev reynoldsInt (i : ℤ) :=
  (schemeCohomology s i).map (target G).op ≫ sourceTransferInt s G i

@[simp] theorem reynoldsInt_natCast (n : ℕ) : reynoldsInt s G n = reynolds s G n := rfl

variable (i : ℤ)

@[reassoc (attr := simp)] theorem objectRestrictionInt_retraction :
    objectRestrictionInt s G i ≫ objectRetractionInt s G i = 𝟙 _ := by
  cases i with
  | ofNat n => exact objectRestriction_retraction s G n
  | negSucc n => exact (isZero_of_neg s G _ (by omega)).eq_of_src _ _

@[reassoc] theorem objectRetractionInt_restriction :
    objectRetractionInt s G i ≫ objectRestrictionInt s G i = reynoldsInt s G i := by
  cases i with
  | ofNat n => exact objectRetraction_restriction s G n
  | negSucc n => exact (objects_isZero_of_neg s G _ (by omega)).eq_of_src _ _

@[reassoc (attr := simp)] theorem reynoldsInt_idempotent :
    reynoldsInt s G i ≫ reynoldsInt s G i = reynoldsInt s G i := by
  rw [← objectRetractionInt_restriction, Category.assoc, objectRestrictionInt_retraction_assoc]

def objectSplittingInt : SplitMono (objectRestrictionInt s G i) :=
  ⟨objectRetractionInt s G i, objectRestrictionInt_retraction s G i⟩

section Naturality

variable {G} {H : GroupoidScheme (Sp K)} [IsSFT H.objects.hom] [IsSFT H.arrows.hom]
    [IsProper (source H).hom] [Etale (source H).hom] (f : GroupoidScheme.Hom G H)
    (hf : IsPullback (mapOver f.mapArrows) (source G) (source H) (mapOver f.mapObjects))

include hf

@[reassoc] theorem reynoldsInt_natural :
    (schemeCohomology s i).map (mapOver f.mapObjects).op ≫ reynoldsInt s G i =
      reynoldsInt s H i ≫ (schemeCohomology s i).map (mapOver f.mapObjects).op := by
  cases i with
  | ofNat n => exact reynolds_natural s n f hf
  | negSucc n => exact (objects_isZero_of_neg s H _ (by omega)).eq_of_src _ _

@[reassoc] theorem objectRetractionInt_natural :
    (schemeCohomology s i).map (mapOver f.mapObjects).op ≫ objectRetractionInt s G i =
      objectRetractionInt s H i ≫ pull s i f := by
  cases i with
  | ofNat n => exact objectRetraction_natural s n f hf
  | negSucc n => exact (objects_isZero_of_neg s H _ (by omega)).eq_of_src _ _

end Naturality

end StackMHS.GroupoidBetti
