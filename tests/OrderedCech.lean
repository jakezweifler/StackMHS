module

import StackMHS.Boundary.OrderedCech
import StackMHS.Boundary.OrderedFull

open AlgebraicGeometry CategoryTheory StackMHS.Boundary.Ordered

#check powerExtSucc
#check sft_fibrePowerProj
#check cechPowerIso
#check cechPowerIso_leg
#check cechPowerIso_proj
#check cechPowerIso_map
#check cechPowerIso_baseChange

#print axioms powerExtSucc
#print axioms sft_fibrePowerProj
#print axioms cechPowerIso
#print axioms cechPowerIso_leg
#print axioms cechPowerIso_proj
#print axioms cechPowerIso_map
#print axioms cechPowerIso_baseChange

universe u

variable {S X : Scheme.{u}} {B D : SFT S} (p : B ⟶ D) (j : D.X ⟶ X) [Mono j]

/-- After taking components the Čech operators are the ordinary tuple pullbacks. -/
example {i i' : SimplexCategoryᵒᵖ} (f : i ⟶ i')
    (x : ConnectedComponents ((Arrow.mk p).cechNerve.obj i).X) :
    componentEquiv (cechPowerIso p j i')
        (((Arrow.mk p).cechNerve.map f).hom.continuous.connectedComponentsMap x) =
      (fullPower (p.hom ≫ j)).pull f.unop.toOrderHom (componentEquiv (cechPowerIso p j i) x) := by
  obtain ⟨z, rfl⟩ := ConnectedComponents.surjective_coe x
  exact congrArg (fun g => ConnectedComponents.mk (g z)) (cechPowerIso_map p j f)
