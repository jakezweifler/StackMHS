module

public import StackMHS.Betti.DenseComparison
public import StackMHS.Hodge.FiniteTransfer
public import StackMHS.Betti.An.Set
public import StackMHS.Betti.Singular.Cup

/-!
# Multiplication by a degree-zero class

A locally constant rational class on a separated finite-type complex
scheme is constant on every algebraic connected component. Restricting
to these clopen subschemes jointly detects morphisms in mixed Hodge
structures, so multiplication by the class is a Hodge endomorphism.
-/

@[expose] public noncomputable section

open Set AlgebraicGeometry CategoryTheory
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Betti
open scoped StackMHS.Betti

namespace StackMHS.Betti.SchemeScalar

local notation "s" => RingHom.id ℂ
local notation "b" => Sp.pt s

variable (X : SchFT ℂ)

theorem finiteComponents : Finite (ConnectedComponents X.X) :=
  Finite.of_surjective _ (complexComponents X).surjective

theorem closed (c : ConnectedComponents X.X) :
    IsClosed (ConnectedComponents.mk ⁻¹' {c}) := by
  obtain ⟨x,rfl⟩ := ConnectedComponents.surjective_coe c
  rw [connectedComponents_preimage_singleton]
  exact isClosed_connectedComponent

def part (c : ConnectedComponents X.X) : X.X.Opens :=
  ⟨ConnectedComponents.mk ⁻¹' {c}, by
    have := finiteComponents X
    rw [← isClosed_compl_iff, ← preimage_compl]
    simpa only [← preimage_iUnion₂, biUnion_of_singleton] using
      ((Set.toFinite ({c}ᶜ)).isClosed_biUnion fun d _ => closed X d)⟩

abbrev inc (c : ConnectedComponents X.X) := X.openImm (part X c)

instance (c : ConnectedComponents X.X) : IsClosedImmersion (inc X c).hom := by
  refine IsClosedImmersion.of_isPreimmersion _ ?_
  rw [inc, SFT.openImm_hom, Scheme.Opens.range_ι]
  exact closed X c

theorem mem (c : ConnectedComponents X.X) (x : X.pt b) :
    x ∈ range ((inc X c).an b) ↔ ConnectedComponents.mk x.val.support = c := by
  change x ∈ range (inc X c).pt ↔ _
  rw [(inc X c).mem_range_analytic_pt, inc, SFT.openImm_hom, Scheme.Opens.range_ι]
  rfl

def coeff (z : cohom ℚ (X.pt b) 0) (c : ConnectedComponents X.X) : ℚ :=
  valueEquiv z ((complexComponents X).symm c)

theorem constant (z : cohom ℚ (X.pt b) 0) (c : ConnectedComponents X.X) :
    pullH ℚ ((inc X c).an b) 0 z = constClass _ (coeff X z c) := by
  apply value_ext
  intro y
  rw [pullH_apply, value_pull, value_constClass, coeff]
  have h := (mem X c ((inc X c).an b y)).mp (mem_range_self _)
  have e : (complexComponents X).symm c = ZerothHomotopy.mk ((inc X c).an b y) :=
    (complexComponents X).symm_apply_eq.mpr h.symm
  rw [e, valueEquiv_mk]

variable (i : ℤ)

theorem detect (x : cohom ℚ (X.pt b) i)
    (hx : ∀ c, pullH ℚ ((inc X c).an b) i x = 0) : x = 0 :=
  have := finiteComponents X
  FiniteCover.joint_injective (fun c => (inc X c).an b)
    (fun c => FiniteTransfer.cover b (inc X c)) (fun y => ⟨_,(mem X _ y).mpr rfl⟩) x hx

def multiply (z : cohom ℚ (X.pt b) 0) :
    MHS.Hom (schemeMHS s i X) (schemeMHS s i X) :=
  have := finiteComponents X
  MHS.Hom.ofJoint (Y := fun c : ConnectedComponents X.X => (schemeCohomology s i).obj (Opposite.op (X.openSub (part X c))))
    (cupH (zero_add i) z) (fun c => schemePull s i (inc X c))
    (fun c => coeff X z c • schemePull s i (inc X c)) (by
      intro c x
      change pullH ℚ ((inc X c).an b) i (cupH (zero_add i) z x) =
        coeff X z c • pullH ℚ ((inc X c).an b) i x
      rw [pullH_cupH, constant, constClass_cupH]) (detect X i)

theorem multiply_apply (z : cohom ℚ (X.pt b) 0) (x : cohom ℚ (X.pt b) i) :
    multiply X i z x = cupH (zero_add i) z x := rfl

end StackMHS.Betti.SchemeScalar
