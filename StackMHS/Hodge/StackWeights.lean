module

public import StackMHS.Hodge.StackQuotient
public import StackMHS.Hodge.FiniteTransferGroupoidProjector

/-!
# Computing weights using a presentation

Work with an algebraic stack X and a scheme groupoid G identified with
it in the localization. This includes every scheme model of X and the
defining groupoid of an fppf quotient. A proper étale source makes
Hⁿ(X) a direct summand of the MHS on the scheme of objects. This
gives lower weights for smooth quasi-projective objects. A separate
upper bound for proper presentations does not require étaleness.
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Opposite Stacks.Groupoids
open StackMHS.Betti StackMHS.Descent.Groupoid StackMHS.GroupoidBetti

universe v w

namespace StackMHS.MHSCat

variable {L N : MHSCat.{v}} (f : L ⟶ N) [Mono f] {m : ℤ}

include f

/-- A subobject inherits a lower weight bound. -/
theorem weight_bot_of_mono (h : N.str.W m = ⊥) : L.str.W m = ⊥ := by
  apply Submodule.map_injective_of_injective ((mono_iff_injective f).mp inferInstance)
  rw [(hom f).strictW, h, inf_bot_eq, Submodule.map_bot]

/-- A subobject inherits an upper weight bound by strictness. -/
theorem weight_top_of_mono (h : N.str.W m = ⊤) : L.str.W m = ⊤ := by
  apply Submodule.map_injective_of_injective ((mono_iff_injective f).mp inferInstance)
  rw [(hom f).strictW, h, inf_top_eq, Submodule.map_top]

end StackMHS.MHSCat

namespace StackMHS.SFTStack

variable {K : Type} [Field K] {B : BigFppfSite.{0}} {hS : B.Contains (Sp K)}
    (s : K →+* ℂ) (X : SFTStack.{w} B (Sp K) hS)
    {G : GroupoidScheme (Sp K)} [IsSFT G.objects.hom] [IsSFT G.arrows.hom]
    (u : (Presentation.project _).obj (Presentation.of G) ≅ toPresentation.obj X)

/-- Compute with an arbitrary presentation, e.g. `fromModel X D` or `quotientIso`. -/
def compute (i : ℤ) : H s i X ≅ cohomology s i G :=
  (Presentation.localized s i).mapIso u.op

/-- In degree zero the MHS has type (0,0) on invariant functions on components. -/
def computeZero :
    H s 0 X ≅ MHSCat.of (MHS.tateSpace (invariants s G) 0) :=
  compute s X u 0 ≪≫ zeroIso s G

/-- Bottom weight by the ordinary complex of functions on components. -/
def computeBottom [Smooth (objects G).π] [Smooth (source G).hom]
    [IsQuasiProjective (objects G).π] [IsQuasiProjective (arrows G).π] (n : ℕ) :
    (components s G).homology n ≃ₗ[ℚ] (H s n X).str.W 0 :=
  (weightZero s G n).trans
    ((MHSCat.weight 0 ⋙ MHSCat.forget).mapIso (compute s X u n).symm).toLinearEquiv

include u in
/-- Proper objects and source suffice for the upper bound. -/
theorem properPresentation_upper [IsProper (objects G).π] [IsProper (source G).hom]
    (i : ℤ) : (H s i X).str.W i = ⊤ :=
  MHSCat.weight_top_of_iso (compute s X u i) (proper_upper s G i)

/-- Restriction of degree n to the object scheme of the given presentation. -/
def restrict (n : ℕ) :
    H s n X ⟶ (schemeCohomology s n).obj (op (objects G)) :=
  (compute s X u n).hom ≫ objectRestriction s G n

variable [IsProper (source G).hom] [Etale (source G).hom] (n : ℕ)

/-- Retraction built by normalized transfer along the source. -/
def retract :
    (schemeCohomology s n).obj (op (objects G)) ⟶ H s n X :=
  objectRetraction s G n ≫ (compute s X u n).inv

@[reassoc (attr := simp)] theorem restrict_retract :
    restrict s X u n ≫ retract s X u n = 𝟙 _ := by
  rw [restrict, retract, Category.assoc, objectRestriction_retraction_assoc, Iso.hom_inv_id]

@[reassoc] theorem retract_restrict :
    retract s X u n ≫ restrict s X u n = reynolds s G n := by
  rw [restrict, retract, Category.assoc, Iso.inv_hom_id_assoc, objectRetraction_restriction]

def splitting : SplitMono (restrict s X u n) :=
  ⟨retract s X u n, restrict_retract s X u n⟩

/-- Restriction splits in every degree even after applying a weight step. -/
def weightSplitting (m : ℤ) : SplitMono ((MHSCat.weight m).map (restrict s X u n)) :=
  ⟨(MHSCat.weight m).map (retract s X u n), by
    rw [← Functor.map_comp, restrict_retract, CategoryTheory.Functor.map_id]⟩

/-- The same explicit projection splits each graded piece. -/
def gradedSplitting (m : ℤ) : SplitMono ((MHSCat.grWeight m).map (restrict s X u n)) :=
  ⟨(MHSCat.grWeight m).map (retract s X u n), by
    rw [← Functor.map_comp, restrict_retract, CategoryTheory.Functor.map_id]⟩

include u in
/-- Smooth quasi-projective objects and finite étale source give weights ≥ n. -/
theorem smoothPresentation_lower [Smooth (objects G).π] [IsQuasiProjective (objects G).π]
    (m : ℤ) (hm : m < n) : (H s n X).str.W m = ⊥ := by
  have mono : Mono (restrict s X u n) := by
    have : IsSplitMono (restrict s X u n) := ⟨⟨splitting s X u n⟩⟩
    infer_instance
  exact MHSCat.weight_bot_of_mono (restrict s X u n) (scheme_smooth_lower s n (objects G) m hm)

include u in
/-- Smooth projective objects and finite étale source imply purity. -/
theorem smoothPresentation_pure [Smooth (objects G).π] [IsProjective (objects G).π] :
    (H s n X).str.IsPure n :=
  MHSCat.isPure_of_iso (compute s X u n).symm (finiteEtale_smooth_projective s G n)

end StackMHS.SFTStack
