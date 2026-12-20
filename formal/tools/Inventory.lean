import Lean

/-! Offline inventory over the full dependency closure of every declaration
in the selected local source modules, including private declarations.
This program is run separately and is never imported by the proof. -/
open Lean

def main (args : List String) : IO Unit := do
  let [target] := args | throw (IO.userError "Expected one Lean module name")
  initSearchPath (← findSysroot)
  let env ← importModules #[{module := target.toName}] {}
  let mut work : Array Name := #[]
  let mut seen : NameSet := {}
  let mut foundations : NameSet := {}
  let mut localCount := 0
  let mut publicCount := 0
  let mut localTheorems := 0
  let mut publicTheorems := 0
  for mod in env.header.moduleNames, data in env.header.moduleData do
    let own := `I41 |>.isPrefixOf mod
    let vendor := `FourCycles |>.isPrefixOf mod
    if own || vendor then
      if own then localCount := localCount + 1 else publicCount := publicCount + 1
      for ci in data.constants do
        if ci matches .thmInfo _ then
          if own then localTheorems := localTheorems + 1 else publicTheorems := publicTheorems + 1
        if !seen.contains ci.name then
          seen := seen.insert ci.name
          work := work.push ci.name
  let seeds := work.size
  if localCount == 0 || localTheorems == 0 then throw (IO.userError "Empty project inventory")
  if target == "I41.Local" && publicCount > 0 then
    throw (IO.userError "Unexpected single-nest dependency in local project")
  IO.println s!"Local modules {localCount}, theorem declarations {localTheorems}"
  IO.println s!"FourCycles modules {publicCount}, theorem declarations {publicTheorems}"
  IO.println s!"Starting declarations {seeds}"
  let mut visited := 0
  while let some n := work.back? do
    work := work.pop
    let some ci := env.find? n | throw (IO.userError s!"Unknown declaration {n}")
    visited := visited + 1
    if ci matches .axiomInfo _ then
      foundations := foundations.insert n
    for dep in ci.getUsedConstantsAsSet do
      if !seen.contains dep then
        seen := seen.insert dep
        work := work.push dep
  IO.println s!"Transitive declarations visited {visited}"
  for a in foundations do
    IO.println s!"Foundation {a}"
    unless [`propext, `Classical.choice, `Quot.sound].contains a do
      throw (IO.userError s!"Unexpected foundational dependency {a}")
  for a in [`propext, `Classical.choice, `Quot.sound] do
    unless foundations.contains a do
      throw (IO.userError s!"Incomplete dependency scan, missing {a}")
  IO.println "Whole-project inventory passed."
