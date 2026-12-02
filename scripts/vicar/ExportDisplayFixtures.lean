/-
Copyright (c) 2026 LeanQWIRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Tests.ViCAR.Display

/-!
# Actual Lean display protocol fixtures

Run `lake env lean scripts/vicar/ExportDisplayFixtures.lean > /tmp/vicar-display.json`.
The renderer consumes the resulting JSON directly; it does not parse displayed Lean text.
-/

open Lean Elab Command

run_cmd do
  let fixtures ← liftTermElabM do
    Tests.ViCAR.Display.exportFixtures
  liftIO <| IO.println (Json.arr fixtures).compress
