module

public import StackMHS.Hodge.QuotientNatural

/-!
# Changing the group of a finite quotient

For φ : G → J and a finite J-action on X, pullback along
[X/G] → [X/J] is a split monomorphism in mixed Hodge structures.
The retraction uses rational averaging over J and requires no choice
of coset representatives. Surjective φ induces an isomorphism.
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry
open StackMHS.Betti StackMHS.SFTStack
open scoped StackMHS.Betti

universe w

namespace StackMHS.FiniteAction

variable {B : BigFppfSite.{0}} {K G J : Type} [Field K] [Group G] [Finite G]
    [Group J] [Finite J] (s : K →+* ℂ) (i : ℤ) (hS : B.Contains (Sp K))
    {X : SchFT K} (hX : B.Contains X.X) (a : G →* End X)

/-- Average pulled-back classes over the group. -/
def average : MHS.Hom (singularMHS s i X) (singularMHS s i X) :=
  (singularMHS s i X).invariantProjector (fun g : G => singularPull s i (a g⁻¹).asHom)

theorem average_linear :
    (average s i a).toLinearMap = rationalAverage (singularAction s i a) :=
  (singularMHS s i X).invariantProjector_toLinearMap (singularAction s i a)
    (fun g : G => singularPull s i (a g⁻¹).asHom) (fun _ => rfl)

/-- The normalized transfer from the scheme to its finite quotient. -/
def stackAverage : MHSCat.of (singularMHS s i X) ⟶ H s i (stack.{w} hS hX a) :=
  MHSCat.ofHom ((average s i a).liftSub (singularAction_isSub s i a)
    (by rw [average_linear, rationalAverage_range])) ≫ (stackInvariants s i hS hX a).inv

@[reassoc] theorem stackAverage_restriction :
    stackAverage.{w} s i hS hX a ≫ stackRestriction.{w} s i hS hX a =
      MHSCat.ofHom (average s i a) := by
  change (_ ≫ (stackInvariants.{w} s i hS hX a).inv) ≫
    (stackInvariants.{w} s i hS hX a).hom ≫
      MHSCat.ofHom (singularAction_isSub s i a).inclusion = _
  rw [Category.assoc, Iso.inv_hom_id_assoc]
  rfl

/-- A class in the image of the quotient is invariant, and conversely. -/
theorem stackRestriction_range :
    LinearMap.range (MHSCat.hom (stackRestriction.{w} s i hS hX a)).toLinearMap =
      (singularAction s i a).invariants := by
  have hb := (MHSCat.isIso_iff_bijective (stackInvariants.{w} s i hS hX a).hom).mp
    (by infer_instance)
  change LinearMap.range ((singularAction s i a).invariants.subtype.comp
    (MHSCat.hom (stackInvariants.{w} s i hS hX a).hom).toLinearMap) = _
  rw [LinearMap.range_comp, LinearMap.range_eq_top.mpr hb.surjective, Submodule.map_top,
    Submodule.range_subtype]

@[reassoc (attr := simp)] theorem stackRestriction_average :
    stackRestriction.{w} s i hS hX a ≫ stackAverage.{w} s i hS hX a = 𝟙 _ := by
  apply (cancel_mono (stackRestriction.{w} s i hS hX a)).mp
  rw [Category.assoc, stackAverage_restriction, Category.id_comp]
  apply MHSCat.hom_ext
  apply LinearMap.ext
  intro x
  let f := (MHSCat.hom (stackRestriction.{w} s i hS hX a)).toLinearMap
  change (average s i a).toLinearMap (f x) = f x
  rw [average_linear]
  exact rationalAverage_fixed _ _ ((stackRestriction_range.{w} s i hS hX a).le
    (LinearMap.mem_range_self f x))

variable (b : J →* End X) (φ : G →* J)

/-- Pullback along the quotient morphism induced by φ and the identity of X. -/
def changeGroup : H s i (stack.{w} hS hX b) ⟶ H s i (stack.{w} hS hX (b.comp φ)) :=
  (ordinary s i).map (stackMap.{w} hS hX hX (b.comp φ) b φ (𝟙 X)
    (fun _ => (Category.comp_id _).trans (Category.id_comp _).symm)).op

@[reassoc] theorem changeGroup_restriction :
    changeGroup.{w} s i hS hX b φ ≫ stackRestriction.{w} s i hS hX (b.comp φ) =
      stackRestriction.{w} s i hS hX b := by
  rw [changeGroup, stackRestriction_natural, singularPull_id]
  exact Category.comp_id _

/-- Pullback splits by averaging on the common scheme. -/
def changeGroupSplit : SplitMono (changeGroup.{w} s i hS hX b φ) where
  retraction := stackRestriction.{w} s i hS hX (b.comp φ) ≫ stackAverage.{w} s i hS hX b
  id := by rw [← Category.assoc, changeGroup_restriction, stackRestriction_average]

/-- A surjection of finite groups changes stabilizers but leaves rational cohomology unchanged. -/
theorem changeGroup_isIso (hφ : Function.Surjective φ) :
    IsIso (changeGroup.{w} s i hS hX b φ) := by
  let f := changeGroup.{w} s i hS hX b φ
  have : IsSplitMono f := ⟨⟨changeGroupSplit.{w} s i hS hX b φ⟩⟩
  apply MHSCat.isIso_of_bijective
  refine ⟨(MHSCat.mono_iff_injective f).mp inferInstance, fun y => ?_⟩
  let r := stackRestriction.{w} s i hS hX (b.comp φ)
  have hy := (stackRestriction_range.{w} s i hS hX (b.comp φ)).le
    (LinearMap.mem_range_self (MHSCat.hom r).toLinearMap y)
  have h : (MHSCat.hom r).toLinearMap y ∈ (singularAction s i b).invariants := by
    rw [singularAction_mem]
    intro j
    obtain ⟨g, rfl⟩ := hφ j
    exact (singularAction_mem s i (b.comp φ) _).mp hy g
  obtain ⟨x, hx⟩ := (stackRestriction_range.{w} s i hS hX b).ge h
  refine ⟨x, (MHSCat.mono_iff_injective r).mp inferInstance ?_⟩
  exact (congrArg (fun t => MHSCat.hom t x)
    (changeGroup_restriction.{w} s i hS hX b φ)).trans hx

/-- Functoriality for the identity homomorphism of the acting group. -/
@[simp] theorem changeGroup_id :
    changeGroup.{w} s i hS hX b (MonoidHom.id J) = 𝟙 (H s i (stack.{w} hS hX b)) := by
  apply (cancel_mono (stackRestriction.{w} s i hS hX b)).mp
  rw [Category.id_comp]
  exact changeGroup_restriction.{w} s i hS hX b (MonoidHom.id J)

/-- Pullback is transitive along any tower of finite groups. -/
theorem changeGroup_comp {L : Type} [Group L] [Finite L] (ψ : L →* G) :
    changeGroup.{w} s i hS hX b φ ≫ changeGroup.{w} s i hS hX (b.comp φ) ψ =
      changeGroup.{w} s i hS hX b (φ.comp ψ) := by
  apply (cancel_mono (stackRestriction.{w} s i hS hX ((b.comp φ).comp ψ))).mp
  rw [Category.assoc, changeGroup_restriction, changeGroup_restriction]
  exact (changeGroup_restriction.{w} s i hS hX b (φ.comp ψ)).symm

end StackMHS.FiniteAction
