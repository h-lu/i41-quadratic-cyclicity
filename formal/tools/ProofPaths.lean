import Lean

/-! Standalone analysis of elaborated proof terms. This utility never
appears in the proof import graph. It inspects the actual constants
reachable from each named theorem, including auxiliary declarations. -/
open Lean

private def renderNames (s : NameSet) : String :=
  String.intercalate " " (((s.toList.map toString).toArray.qsort (· < ·)).toList)

private def traceEntry (env : Environment) (target : Name) (allowPublic : Bool) : IO Unit := do
  unless (env.find? target).any fun ci => ci matches .thmInfo _ do
    throw (IO.userError s!"Missing theorem {target}")
  let mut todo : Array Name := #[target]
  let mut seen : NameSet := NameSet.insert {} target
  let mut own : NameSet := {}
  let mut publicModules : NameSet := {}
  let mut foundations : NameSet := {}
  let mut localCount := 0
  let mut publicCount := 0
  let mut count := 0
  while let some n := todo.back? do
    todo := todo.pop
    let some ci := env.find? n | throw (IO.userError s!"Unknown declaration {n}")
    count := count + 1
    if ci matches .axiomInfo _ then
      foundations := foundations.insert n
      unless [`propext,`Quot.sound,`Classical.choice].contains n do
        throw (IO.userError s!"Unexpected foundation {n} for {target}")
    if let some idx := env.getModuleIdxFor? n then
      let mod := env.header.moduleNames[idx.toNat]!
      if `I41 |>.isPrefixOf mod then
        localCount := localCount + 1
        own := own.insert mod
      if `FourCycles |>.isPrefixOf mod then
        publicCount := publicCount + 1
        publicModules := publicModules.insert mod
    else
      throw (IO.userError s!"No source module for {n} in {target}")
    for dep in ci.getUsedConstantsAsSet do
      unless seen.contains dep do
        seen := seen.insert dep
        todo := todo.push dep
  if (publicCount > 0) != allowPublic then
    throw (IO.userError s!"Unexpected dependency route for {target}")
  IO.println s!"Theorem {target}"
  IO.println s!"Declarations {count}, I41 {localCount}, FourCycles {publicCount}"
  IO.println s!"Modules I41 {own.toList.length}, FourCycles {publicModules.toList.length}"
  IO.println s!"Foundations {renderNames foundations}"
  let milestones := [`I41.Circuit.through_interval, `I41.Circuit.Through.physical,
    `I41.Count.full_count, `I41.Count.proposition_3_1, `I41.Count.proposition_3_1_orders,
    `I41.Finite.Marks.finite_passage, `I41.Finite.exists_ready, `I41.Capture.near_located,
    `I41.Capture.located_bound, `I41.Reduction.local_slice, `I41.Reduction.actual_upper,
    `I41.Reduction.exists_shared, `I41.Reduction.every_zero, `I41.upper_with_multiplicity,
    `I41.upper_direct, `I41.sharp, `I41.Lower.Chosen.signed_shots, `I41.Lower.ThreeShots.stability,
    `I41.Lower.signed_attainment, `I41.Lower.attain_family, `I41.Lower.Plan.Close.hausdorff,
    `I41.Marked.joined_tangent, `I41.Marked.equator_contact,
    `I41.Reduction.determinant, `I41.Reduction.jacobian_eq,
    `I41.Isolation.box, `I41.Isolation.rigid_section, `I41.meeting_iff_limit,
    `I41.nest_bound, `FourCycles.one_nest]
  let used := milestones.filter fun x => x != target && seen.contains x
  let summary := if used.isEmpty then "(none)" else String.intercalate " " (used.map toString)
  IO.println s!"Selected dependencies {summary}"
  IO.println s!"Local proof modules {renderNames own}"
  IO.println ""

def main (args : List String) : IO Unit := do
  let target :: entries := args | throw (IO.userError "Expected a module and one or more theorems")
  if entries.isEmpty then throw (IO.userError "No theorems provided")
  initSearchPath (← findSysroot)
  let env ← importModules #[{module := target.toName}] {}
  for entry in entries do
    let allowPublic := entry.startsWith "+"
    let name := (if allowPublic then (entry.drop 1).toString else entry).toName
    traceEntry env name allowPublic
  IO.println s!"Checked {entries.length} proof dependency routes."
