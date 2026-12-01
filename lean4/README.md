# Lean 4 verification

`FranklHeight5.lean` is the complete standalone proof. It uses Lean's Core `Init` and needs no Mathlib, Lake project, or external packages. Use Lean 4 v4.16.0.

From this directory, an Elan-managed `lean` selects the pinned toolchain automatically.

```sh
lean --version
lean FranklHeight5.lean
lean FranklBranchC.lean
```

With the correct compiler already active, the equivalent command from the repository root is `lean lean4/FranklHeight5.lean`. To select the version explicitly from the root with Elan, run `lean +leanprover/lean4:v4.16.0 lean4/FranklHeight5.lean`.

The monolithic source incorporates `FranklH5Core.lean`, `FranklH5Part2.lean`, and `FranklH5Part3.lean` in order. The latter two files are proof fragments that refer to declarations in earlier components. `FranklBranchC.lean` checks the separate Branch C elimination.

The released main file has 3,679 lines and 192,930 bytes. It has SHA-256
`a7d27f774a6ed4fd74566457703fc1c251c5e704c7eb89d851ab77ea6a30902`.
Verify it with `sha256sum FranklHeight5.lean` or `Get-FileHash FranklHeight5.lean` in PowerShell.

The expected declarations are `FranklH5.frankl_height5` and `FranklH5.frankl_height6_with_empty`. Both report the standard axioms `propext`, `Classical.choice`, and `Quot.sound`. The [archived certification record](lean4_height5_certificate.txt) gives the historical compiler output and static audit. Its recorded byte count differs from the release measurement, while its SHA-256 matches the release file.
