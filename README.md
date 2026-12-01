# Conditional simple critical-line zeros of a fixed finite Dirichlet sum

For every fixed admissible finite sum of distinct primitive nonprincipal Dirichlet L-functions of common modulus and parity, with the phase and coefficient conditions in the statement, assume GRH for each component. In any fixed valid strip containing all sufficiently high zeros of that sum and straddling the critical line, the lower limit over real heights of the fraction of distinct simple critical-line zeros among the zeros of the same sum counted with multiplicity is strictly greater than 6792/10000 (67.92%). This is a conditional result, not an unconditional theorem or a proof of GRH. See `Challenge.lean` for the precise scope, including the counting conventions and the two family-existence statements. The proof does not assert uniformity in growing modulus or family size, or a priority or record claim.

## Formal statements and verification

`Challenge.lean` independently specifies the mathematical objects and ten compared contracts. Its intentional theorem placeholders are specifications. `Solution.lean` proves the contracts in `comparator.json`. The implementation uses Lean 4.36.0 and the committed Mathlib and transitive dependency pins; only the standard three Lean axioms are permitted. See [VALIDATION.md](VALIDATION.md) for the two successful clean Work 16 R2 replays using Comparator, Lean, NanoDa and con-ron. Each con-ron run accepted 78,623 declarations, including dependencies. This packaging revision has not run new kernels. External verification and independent human review of this result are not yet recorded.

From the repository root, check integrity with:

```sh
sha256sum -c SHA256SUMS
sha256sum -c REGISTRY_SOURCE_SHA256SUMS
```

The historical `FROZEN_SOURCE_SHA256SUMS` remains unchanged; its original Lake configuration is superseded by the registry build configuration. `REGISTRY_SOURCE_SHA256SUMS` binds the current versions of those same source paths, with only `lakefile.toml` changed. All Lean files and theorem contracts are byte-identical to R2. For mechanical reproduction use the pinned public dependencies and a host supporting Lean Comparator's sandbox; see the [Palomar submission instructions](https://palomar-registry.org/how-to-submit). The EP1 lower bound is separately registered as [PALOMAR-2026-11-30-000042 v1](https://palomar-registry.org/entry.html?id=PALOMAR-2026-11-30-000042&version=1). The [EP1 upper-bound repository](https://github.com/cheolminkimresearch86/ep1-upper-bound) is a separate result, not an external validation of this theorem.

## Lake build configuration repair

The separate A submission (run 46558998243) stopped in the Solution build before the external kernels ran. This B candidate had the same incomplete Lake library layout; no external B failure is inferred. The build-configuration repair registers all 412 supporting modules in a declarative Lake library and retains independent Challenge and Solution targets. The existing Mathlib lock and every Lean source are unchanged. Static module and checksum checks passed. Work 18 ran the pinned standard `lake build Solution` from zero project objects on 2026-12-01 KST: exit 0, 413/413 expected project modules, 1302.122 seconds. All 443 candidate input files retained their SHA-256 hashes. The independent Challenge was not built by this target. No new three-kernel run or external registry acceptance is claimed.

## Numerical provenance and licensing

The numerical witness is credited to Andrés Chirre, Felipe Gonçalves and David de Laat, arXiv:1810.08843v2, ancillary `Z-40.txt`, and the upper endpoint to Carneiro, Milinovich and Ramos. The full certificate includes the exact rational representation of the first 41 × 41 matrix and its radius and independently calculated verification data. It does not include the upstream raw file or Julia software. The PNT+ and Zeta23-derived files retain upstream attribution, modification notices and licenses in `notices/`. See [RIGHTS.md](RIGHTS.md) for the scope of author-owned Apache-2.0 and CC BY 4.0 grants and the outstanding third-party rights uncertainty. Historical notices refer to earlier distributions and remain unmodified. No third-party redistribution permission or endorsement is asserted.

The author directed the research and selected its scope. AI assistance and review limitations are described in `formalization.yaml`. The owner must make the public release decision and personally complete any registry submission declarations.
