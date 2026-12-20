module
/-
Copyright (c) 2026. All rights reserved.
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/

public import Aurora.Testing.ChameleanGen.Cli

public section

/-!
# Property tests and differential driver for Aurora and aul4

`Generators` defines the seeded stream, shrinkers and constrained inputs.
`runSuite` in `Properties` returns the remaining
stream to the caller so `Wave3.properties` continues the same sequence.

Run `aurora-pbt [--samples N] [--seed S] [--json PATH]` for the property suite
and three planted conjectures. The two stream modes are `--os-vectors` for
tab-separated observations and `--diffo-driver` for JSON-line requests.
The executable entry point lives in `Aurora.PbtMain`.
-/

end
