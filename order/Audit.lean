import OrderRoute
import Lean

/-!
The order-based build has its own input record. Check its field,
its uses in the final results and every imported project declaration.
-/
open Lean Elab Command

section
open QIso QIso.Supplement
universe u
example (o : SimpleOrders.Residual.{u}) : Inputs.{u} := ⟨o⟩
example (h : Inputs.{u}) : SimpleOrders.Residual.{u} := h.orders
example (h : Inputs.{u}) : KnownBoard.Laws.{u} 40 := h.laws
example {c : ℕ} (g : Tensor.Problem.ClassicalFacts.{u,u,u} c)
    (m : Factors.PrimitivePrice.{u}) (l : SimpleOrders.LogSquare.{u})
    (a : JointWeight.AutBound.{u} 16) (q : JointWeight.Choices.{u} 20) :
    KnownBoard.Laws.{u} c :=
  ⟨g,m,l,a,q⟩
end

/-- A dependency check on elaborated declarations. For a result we
follow its type and proof. For a search or reader we follow references
in values and stop at theorems, just as in the frozen axis check.
These are static references, including implicit arguments. -/
private def references (items : Std.HashMap Name ConstantInfo)
    (start : Name) (proofs : Bool) : NameSet := Id.run do
  let mut todo := #[start]
  let mut seen : NameSet := {}
  while !todo.isEmpty do
    let n := todo.back!
    todo := todo.pop
    if seen.contains n then continue
    let some decl := items[n]? | continue
    seen := seen.insert n
    let deps := if proofs then decl.getUsedConstantsAsSet else
      match decl with
      | .thmInfo _ => ({} : NameSet)
      | _ => match decl.value? true with
        | none => {}
        | some v => v.getUsedConstantsAsSet
    for m in deps do
      if items.contains m && !seen.contains m then todo := todo.push m
  return seen

private def checkPaths (items : Std.HashMap Name ConstantInfo) : CommandElabM Unit := do
  let check (name : Name) (full : Bool) (need ban : List Name) : CommandElabM Unit := do
    let deps := references items name full
    for ref in need do
      unless deps.contains ref do throwError "{name} lost {ref}"
    for ref in ban do
      if deps.contains ref then throwError "{name} still uses {ref}"
    IO.println s!"PATH {name} {deps.toList.length}"
  let old := [`QIso.Supplement.JointWeight.RemainingOuter, `QIso.Supplement.RemainingBases,
    `QIso.Supplement.OrderInput, `QIso.Supplement.ComponentInput,
    `QIso.Factors.PrimitiveSize, `QIso.Factors.PrimitiveSize.price,
    `QIso.Factors.square_cost, `QIso.Factors.h29,
    `QIso.Supplement.JointWeight.OuterMass, `QIso.Supplement.JointWeight.AutSquare,
    `QIso.Supplement.JointWeight.carry, `QIso.Supplement.JointWeight.restriction,
    `QIso.Factors.PairGeneration, `QIso.Factors.Schreier,
    `QIso.Supplement.PairInput, `QIso.Supplement.SchreierInput,
    `QIso.Supplement.JointWeight.OuterOrder, `QIso.Supplement.BaseInput,
    `QIso.Factors.table_mass, `QIso.Factors.kernel_mass, `QIso.Carry.mass,
    `QIso.Overlap.simple_product, `QIso.Overlap.point_cost, `QIso.Overlap.Axes.retained_cost,
    `QIso.NormalGate.restriction, `QIso.Factors.soluble_cut, `QIso.FibreNode.route,
    `QIso.FibreNode.detects, `QIso.FibreNode.pin, `QIso.FibreNode.pair, `QIso.FibreNode.testPair]
  let assumptions := [`QIso.Supplement.Inputs.laws, `QIso.Supplement.SimpleOrders.Residual,
    `QIso.Supplement.SimpleOrders.Bound, `QIso.Supplement.SimpleOrders.Supported,
    `QIso.Supplement.SimpleOrders.Residual.local_bound, `QIso.Supplement.SimpleOrders.Bound.local_bound,
    `QIso.Supplement.ExplicitModel.local_bound, `QIso.Supplement.Fusion.Power.component,
    `QIso.Supplement.SimpleOrders.Local.price, `QIso.Supplement.SimpleOrders.Local.simple,
    `QIso.Supplement.SimpleOrders.nonalternating, `QIso.Supplement.SimpleOrders.five_logs,
    `QIso.Supplement.SimpleOrders.product_price, `QIso.Supplement.SimpleOrders.Residual.automorphisms,
    `QIso.Supplement.SimpleOrders.Residual.choices, `QIso.Supplement.SimpleOrders.outer_cost,
    `QIso.Supplement.JointWeight.Direct.square, `QIso.Supplement.JointWeight.Direct.soluble,
    `QIso.Supplement.SimpleOrders.Residual.representations, `QIso.Supplement.SimpleOrders.Bound.test,
    `QIso.Supplement.primitive_of_test, `QIso.Supplement.primitive_with_index,
    `QIso.Supplement.Threshold.copy_index, `QIso.Supplement.Implementer.classified_cost,
    `QIso.Supplement.Deletion.cyclic_quotient, `QIso.Supplement.homothetic_descent,
    `QIso.Supplement.projective_law, `QIso.Supplement.matrix_automorphisms]
  let mass := [`QIso.Supplement.SimpleOrders.carry, `QIso.Supplement.SimpleOrders.mass,
    `QIso.Supplement.SimpleOrders.allowance, `QIso.Supplement.SimpleOrders.h29,
    `QIso.Supplement.SimpleOrders.conversion, `QIso.Supplement.JointWeight.of_choices,
    `QIso.Supplement.JointWeight.socle_charge, `QIso.Supplement.SimpleOrders.known_choice,
    `QIso.Supplement.JointWeight.orbit_product, `QIso.Supplement.JointWeight.average,
    `QIso.Supplement.JointWeight.product, `QIso.Supplement.JointWeight.by_order,
    `QIso.Supplement.JointWeight.socle_automorphisms, `QIso.NormalGate.detected,
    `QIso.KnownBoard.surcharge, `QIso.KnownBoard.log_price, `QIso.KnownBoard.pay,
    `QIso.TerminalScan.Section.work]
  let marks := [`QIso.Supplement.OrbitLabels.route, `QIso.Supplement.OrbitLabels.packed,
    `QIso.Supplement.OrbitLabels.from_batches, `QIso.Supplement.OrbitLabels.fixes,
    `QIso.Supplement.OrbitLabels.conjugates, `QIso.Supplement.OrbitLabels.detects,
    `QIso.Supplement.OrbitLabels.room, `QIso.Supplement.OrbitLabels.width,
    `QIso.Supplement.OrbitLabels.small, `QIso.Supplement.OrbitLabels.generate,
    `QIso.FibreGate.answer, `QIso.FibreGate.start, `QIso.FibreGrid.project,
    `QIso.FibreNode.Route.next, `QIso.FibreNode.Route.diagonal, `QIso.FibreNode.projected]
  let driver := [`QIso.SourcePlan.plan, `QIso.Rebuilt.program, `QIso.FibreWindow.run,
    `QIso.FibreGate.answer, `QIso.Supplement.OrbitLabels.route,
    `QIso.Supplement.OrbitLabels.action, `QIso.Supplement.OrbitLabels.number,
    `QIso.FibreAction.fill, `QIso.FibrePin.off, `QIso.FibrePin.mark]
  let comparison := [`QIso.Supplement.ShearRequests.Comparison,
    `QIso.Supplement.DigitRequests.Outer, `QIso.Supplement.ShearRequests.at_order,
    `QIso.Supplement.DigitRequests.at_order, `QIso.Supplement.ShearRequests.projection,
    `QIso.Supplement.ShearRequests.Split.total, `QIso.Supplement.ShearRequests.replay_bound,
    `QIso.Supplement.DigitRequests.slack, `QIso.Supplement.DigitRequests.translate,
    `QIso.Supplement.LayerRequests.digit, `QIso.Supplement.Requests.replay,
    `QIso.Supplement.MixedDimension.stopped, `QIso.Supplement.MixedDimension.Quartic.add,
    `QIso.Supplement.TableWeight.soluble_four, `QIso.MatrixCost.replay,
    `QIso.DigitTrace.actual, `QIso.ShearBill.replay, `QIso.AxisPlan.at_order,
    `QIso.Supplement.SimpleOrders.Local.price, `QIso.Supplement.SimpleOrders.Residual.representations,
    `QIso.Supplement.SimpleOrders.Residual, `QIso.Factors.PrimitivePrice]
  check `QIso.Supplement.OrderBounds.position true comparison
    ([`QIso.Supplement.MixedDimension.complete, `QIso.Supplement.MixedDimension.mixed,
      `QIso.DigitTrace.nested_at_order, `QIso.ShearBill.at_order, `QIso.ShearBill.numeric] ++ old)
  check `QIso.Supplement.Inputs.laws true assumptions old
  check `QIso.Rebuilt.answer false driver old
  check `QIso.Supplement.OrderBounds.search true
    (assumptions ++ mass ++ marks ++ driver ++ [`QIso.Rebuilt.concrete]) old
  check `QIso.Supplement.OrderBounds.finiteColors true
    (assumptions ++ mass ++ marks ++ driver ++ [`QIso.Supplement.Inputs.allOrders,
      `QIso.Supplement.Inputs.withVerificationCounts, `QIso.Supplement.Inputs.grids,
      `QIso.Supplement.Inputs.finiteColors, `QIso.Supplement.AllOrders.Direct.correct,
      `QIso.Supplement.Verification.tracks_scan, `QIso.Supplement.Grids.inspect_bound,
      `QIso.Supplement.Ranking.Comparison.same_first, `QIso.Supplement.Paper.bound_eq]) old
  check `QIso.Supplement.OrderBounds.from_nonclassical true
    [`QIso.Supplement.SimpleOrders.Nonclassical, `QIso.Supplement.SimpleOrders.Nonclassical.residual,
     `QIso.Supplement.OrderBounds.finiteColors] old
  check `QIso.Supplement.OrderBounds.from_actions true [
    `QIso.Supplement.StandardSocles.MinimalBase, `QIso.Supplement.StandardSocles.OutsideOuter,
    `QIso.Supplement.StandardSocles.MinimalBase.power, `QIso.Supplement.StandardSocles.least,
    `QIso.Supplement.StandardSocles.primitive, `QIso.Supplement.StandardSocles.Row.source,
    `QIso.Supplement.StandardSocles.restrict_image, `QIso.Supplement.StandardSocles.scalar_kernel,
    `QIso.Supplement.StandardSocles.image_derived, `QIso.Supplement.SimpleOrders.odd_derived,
    `QIso.Supplement.StandardSocles.Orders.residual, `QIso.Supplement.OrderBounds.finiteColors]
    (`QIso.Supplement.StandardSocles.UniformOuter :: `QIso.Supplement.SimpleOrders.Seven :: old)
  let forbidden := old ++ [`QIso.Supplement.Trace.code, `QIso.Supplement.Trace.recordOf,
    `QIso.Supplement.Trace.latinCode, `QIso.Rebuilt.answer, `QIso.Supplement.Colors.answer,
    `QIso.Supplement.Colors.Tagged.answer, `QIso.Rebuilt.search, `QIso.Rebuilt.receipts,
    `QIso.Supplement.Grids.search, `QIso.Supplement.Verification.finish,
    `QIso.Supplement.Ranking.start, `QIso.Supplement.Colors.rank]
  let active := [`QIso.SourcePlan.plan, `QIso.FibreWindow.run, `QIso.Rebuilt.instrument,
    `QIso.Supplement.Verification.Read.select, `QIso.Supplement.Verification.walk,
    `QIso.Supplement.Verification.scan, `QIso.Supplement.Verification.price]
  check `QIso.Supplement.Ranking.readTable false active forbidden
  check `QIso.Supplement.Ranking.readSquare false active forbidden
  IO.println "ORDER PATHS PASS"

run_cmd do
  let env ← getEnv
  let fields := getStructureFields env `QIso.Supplement.Inputs
  unless fields == #[`orders] do throwError "Unexpected inputs {fields}"
  let laws := getStructureFields env `QIso.KnownBoard.Laws
  unless laws == #[`classicalGroups, `permutation, `logSquare, `automorphisms, `choices] do
    throwError "Unexpected laws {laws}"
  IO.println "ORDER INPUTS PASS orders"
  let mut items : Std.HashMap Name ConstantInfo := {}
  let mut all : Array Name := #[]
  let mut modules := 0
  for i in [:env.header.moduleNames.size] do
    let n := env.header.moduleNames[i]!
    unless (`Quasigroup).isPrefixOf n || (`Supplement).isPrefixOf n ||
        (`OrderRoute).isPrefixOf n do continue
    if n == `OrderRoute then continue
    modules := modules + 1
    IO.println s!"SOURCE {n}"
    for c in env.header.moduleData[i]!.constants do
      if c.isAxiom || getOriginalConstKind? env c.name == some .axiom then
        throwError "Project axiom {c.name}"
      items := items.insert c.name c
      all := all.push c.name
  checkPaths items
  let task : CollectAxioms.M Unit := all.forM CollectAxioms.collect
  let (_, audit) := (task.run env).run {}
  let permitted : List Name := [`propext, `Classical.choice, `Quot.sound]
  for ax in audit.axioms do
    unless permitted.contains ax do throwError "Disallowed axiom {ax}"
  IO.println s!"ORDER AXIOMS PASS {modules} modules, {all.size} declarations"
  IO.println s!"Axioms {(audit.axioms.qsort fun a b => a.toString < b.toString).toList}"

#print axioms QIso.Supplement.OrderBounds.search
#print axioms QIso.Supplement.OrderBounds.finiteColors

#print axioms QIso.Supplement.OrderBounds.from_nonclassical
#print axioms QIso.Supplement.OrderBounds.from_actions
#print axioms QIso.Supplement.OrderBounds.position
