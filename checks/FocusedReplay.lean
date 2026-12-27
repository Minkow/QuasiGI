import Replay
import Lean.Util.CollectAxioms

/-!
Replay one theorem from its module. Project files are read as data.
Starting with the target, retain every referenced type and value, whole
inductive blocks, and every copy of a referenced project theorem.
This optional inspection does not replace either complete audit.
-/
open Lean
namespace Focus

private def project (n : Name) : Bool :=
  (`Quasigroup).isPrefixOf n || (`Supplement).isPrefixOf n || (`OrderRoute).isPrefixOf n

private abbrev Copies := Std.HashMap Name (Array (Name × ConstantInfo))

/-- Keep source modules separate from the external kernel environment. -/
private def readProject (root : Name) : IO (Copies × Nat × Environment) := do
  let mut pending := #[root]
  let mut seen : NameSet := {}
  let mut deps : NameSet := {}
  let mut copies : Copies := {}
  while !pending.isEmpty do
    let name := pending.back!
    pending := pending.pop
    if seen.contains name then continue
    seen := seen.insert name
    let (info, _) ← readModuleData (← findOLean name)
    for dep in info.imports do
      if project dep.module then pending := pending.push dep.module
      else deps := deps.insert dep.module
    for c in info.constants do
      let prev := copies.getD c.name #[]
      copies := copies.insert c.name (prev.push (name,c))
  let imports := deps.toList.toArray.map fun n => ({module := n} : Import)
  let env ← importModules imports {} 0
  for n in env.header.moduleNames do
    if project n then throw <| IO.userError s!"Unexpected project import {n}"
  return (copies,seen.toList.length,env)

private def run (root goal : Name) (details : Bool) : IO Unit := do
  unless project root do throw <| IO.userError s!"Not a project module {root}"
  initSearchPath (← findSysroot)
  let (copies,count,env) ← readProject root
  let some #[(source,.thmInfo _)] := copies[goal]?
    | throw <| IO.userError s!"Missing or nonunique project theorem {goal}"
  unless source == root && !env.contains goal do
    throw <| IO.userError s!"Expected {goal} in {root}, found in {source}"
  let mut pending := #[goal]
  let mut seen : NameSet := {}
  let mut external : NameSet := {}
  let mut active : NameSet := {}
  let mut decls : Inventory := {}
  let mut repeated := 0
  while !pending.isEmpty do
    let n := pending.back!
    pending := pending.pop
    if seen.contains n then continue
    seen := seen.insert n
    if env.contains n then external := external.insert n
    let some cs := copies[n]? | do
      unless env.contains n do throw <| IO.userError s!"Missing dependency {n}"
      continue
    for (m,c) in cs do
      active := active.insert m
      if c.isAxiom || c.isUnsafe || c.isPartial then
        throw <| IO.userError s!"Cannot replay {n}"
      for x in c.getUsedConstantsAsSet do pending := pending.push x
      if let .inductInfo i := c then pending := pending ++ i.all.toArray
      if let some prev := decls[n]? <|> env.find? n then
        let .thmInfo t := c | throw <| IO.userError s!"Repeated non-theorem {n}"
        unless (prev matches .thmInfo _) && prev.type == c.type &&
            prev.levelParams == c.levelParams do
          throw <| IO.userError s!"Incompatible repeated theorem {n}"
        let fresh := Name.num `RepeatedProof repeated
        if copies.contains fresh || env.contains fresh then throw <| IO.userError s!"Used {fresh}"
        decls := decls.insert fresh (.thmInfo { t with name := fresh, all := [fresh] })
        repeated := repeated + 1
      else
        decls := decls.insert n c
  let task : CollectAxioms.M Unit := external.toList.forM CollectAxioms.collect
  let (_,audit) := (task.run env).run {}
  for ax in audit.axioms do
    unless [`propext,`Classical.choice,`Quot.sound].contains ax do
      throw <| IO.userError s!"Unexpected external axiom {ax}"
  IO.println s!"Axioms {(audit.axioms.qsort fun a b => a.toString < b.toString).toList}"
  if details then
    for m in active.toList do IO.println s!"SOURCE {m}"
  unless decls.contains goal do throw <| IO.userError s!"Missing root {goal}"
  recheck env decls
  IO.println s!"FOCUS PASS {goal}"
  IO.println s!"Replayed {decls.size} declarations (repeated theorem copies: {repeated})"
  IO.println s!"{active.toList.length} contributing modules out of {count} read"

def check : IO Unit := do
  let some entry ← IO.getEnv "QISO_FOCUS" | throw <| IO.userError "Set QISO_FOCUS"
  let [root,goal] := entry.splitOn " "
    | throw <| IO.userError "QISO_FOCUS expects a module and a fully qualified theorem"
  run root.toName goal.toName ((← IO.getEnv "QISO_SOURCES") == some "1")

#eval check

end Focus
