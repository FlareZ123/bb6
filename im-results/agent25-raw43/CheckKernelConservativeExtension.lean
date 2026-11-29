import Lean
open Lean

/-! Read-only exact kernel-data inclusion and global added-name disjointness.
The caller must independently authenticate both original source-accepted
closures and compare every other shared module's kernel data. This checker
never creates or accepts declarations. -/

private def fail (s : String) : IO α := throw (IO.userError s)
private def names (xs : Array Name) : NameSet := xs.foldl (fun s n => s.insert n) {}
private def allNames (d : ModuleData) : NameSet :=
  names (d.constNames ++ d.extraConstNames ++ d.constants.map (·.name))

unsafe def main (args : List String) : IO Unit := do
  let [oldPath, newPath, otherList] := args |
    fail "usage: CheckKernelConservativeExtension old.olean new.olean other-objects.txt"
  let (a, _) ← readModuleData oldPath
  let (b, _) ← readModuleData newPath
  unless !a.isModule && !b.isModule && a.imports == b.imports do
    fail "different module flag or import descriptors"
  let oldMap : Std.HashMap Name ConstantInfo := a.constants.foldl (fun m c => m.insert c.name c) {}
  let newMap : Std.HashMap Name ConstantInfo := b.constants.foldl (fun m c => m.insert c.name c) {}
  unless oldMap.size == a.constants.size && newMap.size == b.constants.size do
    fail "duplicate kernel constant name"
  for c in a.constants do
    unless newMap[c.name]? == some c do fail s!"removed or changed declaration: {c.name}"
  let newConstNames := names b.constNames
  let newExtra := names b.extraConstNames
  for n in a.constNames do
    unless newConstNames.contains n do fail s!"removed constant-name metadata: {n}"
  for n in a.extraConstNames do
    unless newExtra.contains n do fail s!"removed extra-name metadata: {n}"
  let oldNames := allNames a
  let mut added : NameSet := {}
  for n in b.constNames ++ b.extraConstNames ++ b.constants.map (·.name) do
    unless oldNames.contains n do added := added.insert n
  let mut nAdded := 0
  for c in b.constants do
    unless oldMap.contains c.name do
      nAdded := nAdded + 1
      if c.isUnsafe || c.isPartial || (c matches .axiomInfo _ | .quotInfo _) then
        fail s!"unsafe or axiomatic addition: {c.name}"
  let mut checked := 0
  for p in (← IO.FS.readFile otherList).splitOn "\n" do
    if p == "" then continue
    if p == oldPath || p == newPath then fail "extension object present in other-object list"
    let (d, _) ← readModuleData p
    for n in d.constNames ++ d.extraConstNames ++ d.constants.map (·.name) do
      if added.contains n then fail s!"new-name collision {n} in {p}"
    checked := checked + 1
  IO.println s!"PASS: preserved {a.constants.size} old kernel declarations, {nAdded} new kernel declarations, checked added-name disjointness in {checked} other objects"
