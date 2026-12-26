module

public import StackMHS.Hodge.FiniteQuotient

/-!
# Classifying stacks of finite groups

With rational coefficients and constant finite G, the MHS on H⁰(BG)
is ℚ(0) and the remaining groups vanish. More generally, the same
calculation holds for a quotient of any analytically contractible scheme.
In degree zero, path-connectedness suffices.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open OAI.NumberTheory.Transcendence.Betti
open StackMHS.Betti StackMHS.SFTStack
open scoped StackMHS.Betti

universe w

namespace StackMHS.FiniteAction

variable {B : BigFppfSite.{0}} {K G : Type} [Field K] [Group G] [Finite G]
    (s : K →+* ℂ) (hS : B.Contains (Sp K)) {X : SchFT K}
    (hX : B.Contains X.X) (a : G →* End X)

/-- In degree zero every cohomology class on a path-connected scheme
is invariant. The proof uses pullback of constant singular classes. -/
def connectedInvariants [PathConnectedSpace (X.pt (Sp.pt s))] :
    MHSCat.of (singularInvariants s 0 a) ≅ MHSCat.of (singularMHS s 0 X) := by
  let j := MHSCat.ofHom (singularAction_isSub s 0 a).inclusion
  have : IsIso j := by
    apply MHSCat.isIso_of_bijective
    refine ⟨fun x y h => Subtype.ext h, ?_⟩
    intro x
    refine ⟨⟨x, (singularAction_mem s 0 a x).mpr ?_⟩, rfl⟩
    intro g
    obtain ⟨q, rfl⟩ := (constEquiv (X.pt (Sp.pt s)) ℚ ℚ).surjective x
    exact pullH_constClass ℚ ((a g).asHom.an (Sp.pt s)) q
  exact asIso j

/-- The isomorphism uses evaluation of a constant function. -/
def singularConnected (X : SchFT K) [PathConnectedSpace (X.pt (Sp.pt s))] :
    MHSCat.of (singularMHS s 0 X) ≅ MHSCat.of (MHS.tate 0) := by
  rw [singularMHS_zero]
  exact
    { hom := MHSCat.ofHom (constantValue _)
      inv := MHSCat.ofHom (constants _)
      hom_inv_id := constants_constantValue _
      inv_hom_id := constantValue_constants _ }

/-- H⁰([X/G]) = ℚ(0) for X path-connected on analytic points. -/
def stackConnected [PathConnectedSpace (X.pt (Sp.pt s))] :
    H s 0 (stack.{w} hS hX a) ≅ MHSCat.of (MHS.tate 0) :=
  stackInvariants s 0 hS hX a ≪≫ connectedInvariants s a ≪≫ singularConnected s X

/-- Every nonzero degree vanishes on the quotient of a contractible scheme. -/
theorem stack_vanish [ContractibleSpace (X.pt (Sp.pt s))] {i : ℤ} (hi : i ≠ 0) :
    IsZero (H s i (stack.{w} hS hX a)) := by
  have hs := cohom_subsingleton_contractible (X := X.pt (Sp.pt s)) (A := ℚ) hi
  have hz : IsZero (MHSCat.of (singularInvariants s i a)) :=
    MHSCat.isZero_iff_subsingleton.mpr
      (inferInstanceAs (Subsingleton (singularAction s i a).invariants))
  exact hz.of_iso (stackInvariants s i hS hX a)

variable (G) in
/-- The quotient of the base point by the trivial action of a finite group G. -/
def classifying : SFTStack.{w} B (Sp K) hS :=
  stack.{w} (X := ⟨Sp K, 𝟙 _⟩) hS hS (1 : G →* End _)

theorem point_contractible :
    ContractibleSpace ((⟨Sp K, 𝟙 _⟩ : SchFT K).pt (Sp.pt s)) := by
  change ContractibleSpace (Scheme.Hom.fiberPt (𝟙 (Sp K)) (Sp.pt s))
  have : Nonempty (Scheme.Hom.fiberPt (𝟙 (Sp K)) (Sp.pt s)) :=
    ⟨⟨Sp.pt s, Scheme.pt.pt_id _⟩⟩
  have : Subsingleton (Scheme.Hom.fiberPt (𝟙 (Sp K)) (Sp.pt s)) := by
    constructor
    rintro ⟨x, hx⟩ ⟨y, hy⟩
    apply Subtype.ext
    simp only [Scheme.pt.pt_id] at hx hy
    exact hx.trans hy.symm
  infer_instance

variable (G)

/-- Classifying stack of a finite group, in degree zero. -/
def classifyingZero :
    H s 0 (classifying.{w} G hS) ≅ MHSCat.of (MHS.tate 0) := by
  have := point_contractible s
  exact stackConnected (X := ⟨Sp K, 𝟙 _⟩) s hS hS (1 : G →* End _)

/-- Classifying stack of a finite group, in every other degree. -/
theorem classifying_vanish {i : ℤ} (hi : i ≠ 0) :
    IsZero (H s i (classifying.{w} G hS)) := by
  have := point_contractible s
  exact stack_vanish.{w} (i := i) (X := ⟨Sp K, 𝟙 _⟩) s hS hS (1 : G →* End _) hi

end StackMHS.FiniteAction
