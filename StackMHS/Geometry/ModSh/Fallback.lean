/-
Adapted from OpenAI, openai/math, Apache License 2.0.
Revision 25d68c071b4859f800ddbe07a3d51f37830104d2.
Source lean/OAI/NumberTheory/Transcendence/Geo/ModSh/Fallback.lean.
StackMHS port to Lean 4.36.0. Updated sibling imports.
-/
module

public import StackMHS.Geometry.ModSh.Sections

/-!
# Low-priority fallback instances for sheaf constructors

Typeclass synthesis may (for instance) fail to find the instance for
`CommRing (RingSh.stalk ?R p)` on `ModSh.stalk (RingSh.self R) p`, even
though the latter reduces to the former with the evident `?R = R`. This
can arise when `R` is an `implicit_reducible` definition and reduces to
a constructor during unification at instance transparency. The low-priority
fallbacks here re-register instances with syntactic variants of the
projection paths, so that unification gets a chance to learn the structure
parameters before reducing projections.
-/

@[expose] public section

namespace OAI.NumberTheory.Transcendence

variable {S : Site}

namespace RingSh.ProjectionFallback

variable (R : RingSh S)

@[reducible]
instance (priority := 10) (p : S.pt) : CommRing (R.self.stalk p) := R.instCommRing p
instance (priority := 10) : R.self.sheets.Additive := inferInstance
instance (priority := 10) : R.self.sheets.HasMul := inferInstance

@[reducible]
instance (priority := 10) (p : S.pt) : CommRing (R.toAbSh.stalk p) := R.instCommRing p
instance (priority := 10) : R.toAbSh.sheets.Additive := inferInstance
instance (priority := 10) : R.toAbSh.sheets.HasMul := inferInstance

end RingSh.ProjectionFallback

namespace ModSh.ProjectionFallback

variable {R : RingSh S} (M : ModSh R)

@[reducible]
instance (priority := 10) (p : S.pt) : AddCommGroup (M.toAbSh.stalk p) := M.instAddCommGroup p
@[reducible]
instance (priority := 10) (p : S.pt) : Module (R p) (M.toAbSh.stalk p) := M.instModule p
instance (priority := 10) : M.toAbSh.sheets.Additive := inferInstance
instance (priority := 10) : R.sheets.HasSMul M.toAbSh.sheets := inferInstance

end ModSh.ProjectionFallback

end OAI.NumberTheory.Transcendence
