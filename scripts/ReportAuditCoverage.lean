import Tests
import Tests.Project.Axioms
import Tests.Project.AuditScope

/-! Report actual module metadata after loading the audit. Run through check_audit_coverage.py. -/

open Lean Elab Command in
run_cmd do
  Tests.Project.auditEnvironment
  let env ← getEnv
  let loaded := env.header.moduleNames
  let selected := loaded.filter Tests.Project.isAuditedModule
  let report := Json.mkObj [
    ("loaded", toJson (loaded.map Name.toString)),
    ("selected", toJson (selected.map Name.toString))]
  IO.println s!"AUDIT_COVERAGE_JSON:{report.compress}"
