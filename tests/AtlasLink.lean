module

import StackMHS.Hodge.AtlasIndependence
import StackMHS.Geometry.AtlasShrink

open StackMHS StackMHS.Descent.AtlasPoints

#check @Link.modelIso
#check @PresentedStack.chartIso
#check @PresentedStack.chartIso_apply
#print axioms Link.firstIso
#print axioms Link.secondIso
#print axioms Link.modelIso
#print axioms PresentedStack.chartIso
#print axioms PresentedStack.chartIso_spec
#print axioms PresentedStack.chartIso_apply

#check @AtlasShrink.exists_sft
#check @PresentedStack.chartIso_eq
#check @PresentedStack.chartIso_trans
#print axioms AtlasShrink.exists_sft
#print axioms PresentedStack.chartIso_eq
#print axioms PresentedStack.chartIso_self
#print axioms PresentedStack.chartIso_symm
#print axioms PresentedStack.chartIso_trans
