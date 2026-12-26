import StackMHS.Hodge.ExactFunctor
import StackMHS.Hodge.Tate

/-! Re-run with `lake env lean tests/Category.lean`. -/

open StackMHS CategoryTheory CategoryTheory.Limits

#check @MHSCat.abelian
#check @MHSCat.kernelIsLimit
#check @MHSCat.cokernelIsColimit
#check @MHSCat.exact_iff
#check @MHSCat.shortExact_iff
#check @MHSCat.weight_shortExact
#check @MHSCat.grWeight_shortExact
#check @MHSCat.hodge_shortExact
#print axioms MHSCat.abelian
#print axioms MHSCat.binaryBiconeIsBilimit
#print axioms MHSCat.kernelIsLimit
#print axioms MHSCat.cokernelIsColimit
#print axioms MHSCat.coimageImageComparison_isIso
#print axioms MHSCat.shortExact_iff
#print axioms MHSCat.substructure_shortExact
#print axioms MHSCat.weightSequence_shortExact
#print axioms MHSCat.weightExact
#print axioms MHSCat.grWeightExact
#print axioms MHSCat.hodgeExact

universe u

example : Abelian MHSCat.{u} := inferInstance
example : Linear ℚ MHSCat.{u} := inferInstance
example : PreservesFiniteLimits MHSCat.forget.{u} := inferInstance
example : PreservesFiniteColimits MHSCat.forget.{u} := inferInstance
example (X Y : MHSCat.{u}) : FiniteDimensional ℚ (X ⟶ Y) := inferInstance

noncomputable section

namespace TateSum

open StackMHS.MHS StackMHS.MHSCat

abbrev A := tate 0
abbrev B := tate (-1)
abbrev P := A.prod B

/-- A split extension with two different nonzero weight grades. -/
def split : ShortComplex MHSCat.{0} :=
  ShortComplex.mk (ofHom (A.inl B)) (ofHom (A.snd B)) rfl

theorem shortExact : split.ShortExact := by
  refine (shortExact_iff _).mpr ⟨?_, ?_, ?_⟩
  · intro x y h
    exact congrArg Prod.fst h
  · rintro ⟨x, y⟩
    change y = 0 ↔ ∃ z : ℚ, (z, (0 : ℚ)) = (x, y)
    simp [eq_comm]
  · intro y
    exact ⟨(0, y), rfl⟩

example : (split.map (weight 0)).ShortExact := weight_shortExact _ _ shortExact

example : (split.map (grWeight 2)).ShortExact := grWeight_shortExact _ _ shortExact

example : (split.map (hodge 1)).ShortExact := hodge_shortExact _ _ shortExact

example : ((grWeight 2).obj (of P)).str.IsPure 2 := grWeight_pure _ _

example : ((grWeight 2).map split.g) ≠ 0 := by
  let x : P.W 2 := ⟨(0, 1), by simp [P, A, B]⟩
  intro h
  have hx := congrArg (fun f => (hom f).toLinearMap ((Filtered.previous P.W 2).mkQ x)) h
  change (Filtered.previous B.W 2).mkQ ((A.snd B).weightMap 2 x) = 0 at hx
  rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at hx
  change (1 : ℚ) ∈ B.W (2 - 1) at hx
  norm_num [B] at hx

example (f : of B ⟶ of A) : f = 0 :=
  hom_ext ((hom f).tate_eq_zero_of_ne (by decide : (-1 : ℤ) ≠ 0))

end TateSum
