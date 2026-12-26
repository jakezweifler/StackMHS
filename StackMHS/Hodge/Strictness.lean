module

public import StackMHS.Hodge.Deligne.Strict
public import StackMHS.Hodge.Morphism
public import StackMHS.Hodge.WeightDescent
public import StackMHS.Hodge.FilteredExact

/-!
# Strictness of morphisms of rational mixed Hodge structures

Deligne, *Théorie de Hodge II*, Theorem 2.3.5 (iii). Apply the splitting theorem
to the complexified map and descend the image equality for weights. Neither a
rational splitting nor a choice of basis is part of the construction.
-/

public section

open OAI.NumberTheory.Transcendence.Groups

namespace StackMHS.MHS.Hom

variable {U V : Type*} [AddCommGroup U] [Module ℚ U] [FiniteDimensional ℚ U]
  [AddCommGroup V] [Module ℚ V] [FiniteDimensional ℚ V]
  {M : MHS U} {N : MHS V} (f : Hom M N)

/-- The conjugate condition is automatic by rationality of the original map. -/
theorem tripleMap :
    TripleMap M.Wℂ M.F M.G N.Wℂ N.F N.G (f.toLinearMap.baseChange ℂ) :=
  ⟨f.mapWℂ, f.mapF, f.mapG⟩

/-- Strictness for complexified weights. -/
theorem strictWℂ (n : ℤ) :
    (M.Wℂ n).map (f.toLinearMap.baseChange ℂ) =
      LinearMap.range (f.toLinearMap.baseChange ℂ) ⊓ N.Wℂ n :=
  f.tripleMap.strictW M.opposed N.opposed n

/-- Every rational mixed Hodge morphism is strict for the rational weights. -/
theorem strictW (n : ℤ) :
    (M.W n).map f.toLinearMap = LinearMap.range f.toLinearMap ⊓ N.W n :=
  strict_of_complexification f.toLinearMap _ _ (f.strictWℂ n)

/-- Every rational mixed Hodge morphism is strict for the Hodge filtration. -/
theorem strictF (p : ℤ) :
    (M.F p).map (f.toLinearMap.baseChange ℂ) =
      LinearMap.range (f.toLinearMap.baseChange ℂ) ⊓ N.F p :=
  f.tripleMap.strictF M.opposed N.opposed p

/-- Strictness for the conjugate Hodge filtration. -/
theorem strictG (q : ℤ) :
    (M.G q).map (f.toLinearMap.baseChange ℂ) =
      LinearMap.range (f.toLinearMap.baseChange ℂ) ⊓ N.G q :=
  f.tripleMap.strictG M.opposed N.opposed q

/-- Simultaneous strictness for the weight and Hodge filtrations. -/
theorem strictWF (n p : ℤ) :
    (M.Wℂ n ⊓ M.F p).map (f.toLinearMap.baseChange ℂ) =
      LinearMap.range (f.toLinearMap.baseChange ℂ) ⊓ (N.Wℂ n ⊓ N.F p) :=
  f.tripleMap.strictWF M.opposed N.opposed n p

theorem isStrictW : Filtered.IsStrict M.W N.W f.toLinearMap := f.strictW

theorem isStrictF : Filtered.IsStrict M.F N.F (f.toLinearMap.baseChange ℂ) := f.strictF

end StackMHS.MHS.Hom
