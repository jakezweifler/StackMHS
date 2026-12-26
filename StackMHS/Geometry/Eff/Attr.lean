/-
Adapted from OpenAI, openai/math, Apache License 2.0.
Revision 25d68c071b4859f800ddbe07a3d51f37830104d2.
Source lean/OAI/NumberTheory/Transcendence/Eff/Attr.lean.
StackMHS port to Lean 4.36.0. Updated sibling imports.
-/
module

public import StackMHS.Geometry.Eff.Rules
public meta import Lean.ScopedEnvExtension

/-! # `[effect]`: rule database for eff -/

public meta section

namespace OAI.NumberTheory.Transcendence.Effective.Tactic

open Lean Meta

initialize
  registerTraceClass `Eff
  registerTraceClass `EffMatch

initialize ruleExt : SimpleScopedEnvExtension Entry RuleTree ←
  registerSimpleScopedEnvExtension {
    initial := {}
    addEntry := addRules
  }

def getRules : MetaM RuleTree :=
  return ruleExt.getState (← getEnv)

private def compileDecl (name : Name) (localAttr : Bool) (priority : Nat) : MetaM Entry := do
  let info ← getAsyncConstInfo name
  let sig := info.sig.get
  let rules ← compileRules
    { origin := .attributeRule name localAttr, priority, levels := sig.levelParams }
    sig.type (mkConst name (sig.levelParams.map Level.param))
  if rules.isEmpty then
    throwError "no indexable eff conclusions"
  return rules

private def addEffect (name : Name) (stx : Syntax) (kind : AttributeKind) : AttrM Unit := do
  let localAttr := kind == .local
  if !localAttr && ((← getEnv).getModuleIdxFor? name).isSome then
    throwAttrDeclInImportedModule `effect name
  ensureAttrDeclIsPublic `effect name kind
  let prio ← Attribute.Builtin.getPrio stx
  let exporting := !localAttr || (← getEnv).isExporting
  let rules ← withExporting (isExporting := exporting) <|
    (compileDecl name localAttr prio).run'
  ruleExt.add rules kind

initialize
  registerBuiltinAttribute {
    name := `effect
    descr := "Rule for eff"
    applicationTime := .afterCompilation
    add := addEffect
  }

end OAI.NumberTheory.Transcendence.Effective.Tactic
