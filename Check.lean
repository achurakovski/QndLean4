module

import QndLean4
meta import Lean.Elab.Command
meta import Lean.Util.CollectAxioms

/-!
# Axiom audit

Check every declaration of the proof library, including the auxiliary
modules on racks. A missing module or an unexpected axiom fails the build.
-/

open Lean in
run_cmd do
  let env ← getEnv
  let expected : Array Name := #[
    `Reconstruction.ConjugacyClasses,
    `Reconstruction.DerivedSeries,
    `Reconstruction.GroupRingOperators,
    `Reconstruction.IntegralPairing,
    `Reconstruction.KeiRecognition,
    `Reconstruction.KinkOrbits,
    `Reconstruction.LabelledRacks,
    `Reconstruction.PairingDefect,
    `Reconstruction.RackRing,
    `Reconstruction.RelativeCohomology,
    `Reconstruction.SemiLatinKei,
    `Reconstruction.ShiftBound,
    `Reconstruction.TensorSeparation,
    `Reconstruction.TranslationDescent]
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  let mut seen : Array Name := #[]
  let mut count : Nat := 0
  for mod in env.header.moduleNames, data in env.header.moduleData do
    if (`Reconstruction).isPrefixOf mod then
      seen := seen.push mod
      for decl in data.constNames do
        let deps ← collectAxioms decl
        for ax in deps do
          unless allowed.contains ax do
            throwError "Unexpected axiom {ax} used by {decl} in {mod}"
        count := count + 1
  for mod in expected do
    unless seen.contains mod do
      throwError "Missing proof module {mod}"
  if count == 0 then throwError "The proof library is empty"
  logInfo m!"Verified {count} declarations in {seen.size} proof modules."

/- The three correspondences are also checked by name. -/
#check Reconstruction.SemiLatin.reconstruction
#check Reconstruction.Action.reconstruction
#check Reconstruction.Action.Conjugates.reconstruction
