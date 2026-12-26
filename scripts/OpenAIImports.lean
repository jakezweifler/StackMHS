import Lean.Elab.ParseImportsFast

/-!
Read the headers of a local openai/math source tree without loading any oleans.
The command takes a Lean source root and a list of modules relative to
`OAI.NumberTheory.Transcendence`. See docs/OpenAI.md for the proof roots.
-/

open Lean

namespace Upstream

def base := "OAI.NumberTheory.Transcendence."

def shortName (s : String) : String := (s.dropPrefix base).toString

/-- Depth-first postorder, writing each upstream module once, after its prerequisites. -/
partial def visit (root : System.FilePath) (seen : IO.Ref (Std.HashSet String))
    (name : String) : IO Unit := do
  if !(name.startsWith "OAI.") || (← seen.get).contains name then return
  seen.modify (·.insert name)
  let path := root / (name.replace "." "/" ++ ".lean")
  let hdr ← Lean.parseImports' (← IO.FS.readFile path) path.toString
  let deps := (hdr.imports.map (·.module.toString)).toList.filter (· != "Init")
  for dep in deps do visit root seen dep
  IO.println (shortName name ++ "\t" ++ String.intercalate " " (deps.map shortName))

end Upstream

def main (args : List String) : IO Unit := do
  let root :: first :: rest := args
    | throw (IO.userError "Usage: lean --run scripts/OpenAIImports.lean LEAN_ROOT MODULE ...")
  let seen ← IO.mkRef ({} : Std.HashSet String)
  IO.println "module\tdirect_imports"
  for name in first :: rest do
    Upstream.visit root seen (Upstream.base ++ name)
