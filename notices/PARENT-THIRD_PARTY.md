# Authorship, sources and redistribution

This source candidate accompanies Cheolmin Kim's *Selected Pair Energy*, manuscript v0.2.3. The author's own software contributions use Apache-2.0. Separate project data and package documents await a release decision. Preserve all applicable upstream terms, file headers and modification notices. See [RIGHTS.md](RIGHTS.md) and [RIGHTS.tsv](RIGHTS.tsv).

## Included Lean sources

| Material | Origin and treatment |
| --- | --- |
| `src/PrimeNumberTheoremAnd/` | 35 unmodified Lean files from the fixed PNT+ tree. Git blob identities for every archive member and the upstream license were compared directly with the public commit. Individual authors' headers remain in place. The complete path, byte count, SHA-256, Git blob and any named header are in `notices/PNT-FILES.tsv`. |
| `src/SelectedAnalysis/W5FormulaDisk.lean`, `W5ResidueContour.lean`, `W5ResidueGeometry.lean` | Project adaptations of PNT+'s `StrongPNT.lean`, `ResidueCalcOnRectangles.lean` and `Rectangle.lean`, respectively. They select and adapt the analytic prefix through ZerosBound, contour integration and rectangle geometry. Each identifies the changes and the PNT+ contributors in its header. |
| SelectedAnalysis ports listed below | Adapted parts of Anthropic's Zeta23 explicit formula. See `notices/zeta23-LICENSE` and the complete `notices/zeta23-NOTICE` (including its prior-work credits). The port specializes the formula to the family and Fourier conventions used in this project. No upstream proof of GRH is included. |
| Other project proofs and reproduction software | Apache-2.0 for the author’s licensable software contributions. See RIGHTS.md for the separate status of independent certificate inputs and package documentation. |

PNT+ is an ongoing collaboration organized by Alex Kontorovich and Terence Tao. The fixed repository's citation metadata and license appear in `notices/pnt-CITATION.cff` and `notices/pnt-LICENSE`. The pinned tree has no root NOTICE file. [PrimeNumberTheoremAnd at e9906138410f8f76ca66b9bc252d0993f3ee348c](https://github.com/AlexKontorovich/PrimeNumberTheoremAnd/tree/e9906138410f8f76ca66b9bc252d0993f3ee348c)

Zeta23 is copyright 2026 Anthropic, PBC, and is distributed under Apache-2.0. The audit compared 106 upstream reference source blobs to the pinned Zeta23 Git tree. The selected ports below were modified in earlier formalization stages. The standalone upstream `Zeta23.ThmE.EF_lit_chi_L` is not a build requirement. [Zeta23 at 11b6c7e3c927df2658f513b6b68ea7f8929c62c5](https://github.com/anthropics/formal-math/tree/11b6c7e3c927df2658f513b6b68ea7f8929c62c5/zeta23)

| Local module in `src/SelectedAnalysis/` | Zeta23 source(s) or port area |
| --- | --- |
| W3ExtGammaSeries, W3ExtStirling | GammaFacts/Series and GammaFacts/StirlingVert. Lean 4.36 imports, proof terms and scope changes are marked in each file. |
| W5ComponentGrowth, W5FormulaLBound | ThmE/LGrowth, right-line growth for the components. |
| W5FormulaAssembly | WeilEF/Main and ThmE/MainChi; local assembly for the chosen transform and rectangle identity. |
| W5FormulaChiDisk, W5FormulaLandau | ThmE/LandauChi and WeilEF/Landau; character-disk and generic disk bounds. |
| W5FormulaFourier, W5FormulaPrime | Poisson/PaperFT, ExplicitFormula/Bridge, ThmE/VerticalLineChi and WeilEF/VerticalLine; local transform and the two prime sums. |
| W5FormulaGamma, W5FormulaGammaFactor, W5FormulaGammaVertical | ThmE/FullLineChiProof, ThmE/GammaSideChi, RvM/GammaSide, WeilEF/VerticalLine and related gamma-bracket calculations. |
| W5FormulaGoodHeight, W5FormulaHorizontal | WeilEF/GoodHeights, ThmE/FullLineChi and ThmE/HorizontalChi. |
| W5FormulaLineLimit, W5FormulaZero | ThmE/CountByIntegralChi, ThmE/FullLineChiFold and WeilEF/ZeroSummability; local zero carrier and summability. |
| W5ResidueCompletion, W5ResidueWeighted | ThmE/SeamL and ThmE/CountByIntegralChi, and Analytic/RectangleLogDeriv. The latter port uses the local rectangle module, namespace and auxiliary lemmas. |

## Numerical data

Andrés Chirre, Felipe Gonçalves and David de Laat, *Pair Correlation Estimates for the Zeros of the Zeta Function via Semidefinite Programming*, arXiv:1810.08843v2 (2019), supply the degree-40 test. The authors' official ancillary files include `Z-40.txt` and `ZetaBounds.jl`. Their listed submission license grants arXiv permission to distribute the submission. We found no separate redistribution grant for repackaging these files. This archive supplies a reader-side generator. Obtain `Z-40.txt` from the official record for your own verification. For redistribution of generated data-bearing modules, secure separate permission or establish an applicable grant first. [Paper and ancillary files](https://arxiv.org/abs/1810.08843v2) · [Submission license](https://arxiv.org/licenses/nonexclusive-distrib/1.0/license.html) · [Original matrix](https://arxiv.org/src/1810.08843v2/anc/Z-40.txt)

| Input | Bytes | SHA-256 | Distribution |
| --- | ---: | --- | --- |
| Z-40.txt | 550120 | `a268555389798aa132a46d90057f2dfa28bc1dcf81d212282b057349d2cbd9e9` | User-supplied. The project checks its exact bytes and regenerates its matrix-dependent Lean sources locally. |
| gaussian_candidate_m48.json | 18155 | `0aa1c5214025f3199770380562c76fd25e0c1ea8be956b0c933f70b388fed96b` | Project's independent bounded-search result. The 49 rational Laguerre coefficients and derived certificates are project inputs, discovered before this branch fetched the CGL matrix. |
| dual_p20_s20.json | 5114 | `5dea23f9c1da9c152682bcc9df8227a73d4852ad621a2d9956c1b5b2fdf419a5` | Project's rational periodic-grid certificate following bounded HiGHS discovery. |
| dual_p24_s16.json | 5081 | `a41a87754cd0cbef1170809813688d22eeb34daad839863cfe5ce5b0105c5188` | Project's second grid. Both input byte strings are preserved across the historical Work 8 and Work 10 records. |

The CGL generator and the independent rational checks implement the numerical reconstruction. The matrix, its 1,681-entry encodings, the authors' Julia code and generated data-bearing modules are absent from the distribution; the script validates generated module hashes before installation. The CGL authors' Julia/Arb run is outside this package's verification. The independent m48 and grid inputs above are in `data/`.

## Verification software and external libraries

The project replay driver in `scripts/kernel/ReplayModule.lean` is byte-identical across the archived Work 3, 4, 5, 6, 7, 8 and 10 versions. It calls Lean's replay and axiom-collection APIs. The project inventory driver `ProofInventory.lean` acquired the duplicate-declaration agreement checks (universes, type, body) between Works 7 and 8 and is byte-identical in Works 8 and 10. The three numerical Python checkers in `scripts/numeric/` come from Work 8. They now reject Python's optimization mode, which disables the assertions. The Work 10 rational CGL reconstruction/generation scripts are credited separately from the CGL authors' numerical input.

Lean and mathlib are acquired as public dependencies. Their fixed license texts are supplied as `notices/lean-LICENSE` and `notices/mathlib-LICENSE`. Lean's distribution also carries component-specific licenses in its upstream LICENSES directory. The mathlib manifest pins plausible, LeanSearchClient, importGraph, proofwidgets, aesop, Qq and batteries under Apache-2.0, and Cli under the MIT license (copyright 2021 mhuisi). The license in each fetched dependency governs that dependency. [Lean 4](https://github.com/leanprover/lean4/tree/611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9) · [mathlib](https://github.com/leanprover-community/mathlib4/tree/fc4f59e577feb1a4956671bc04ac18aaaf8cd842) · [Locked transitive revisions](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/lake-manifest.json)

## AI assistance

Cheolmin Kim directed the research. OpenAI and Anthropic systems assisted substantially in mathematical derivation, formalization, numerical certification, critique and exposition. Comparisons also involved GPT, Claude and Gemini. The manuscript credits the rectangle approach to Gemini, the distinction between simple and isolated zeros to Claude, and the shifted-line and horizontal comparison arguments to a GPT-assisted reconstruction. OpenAI's Codex assisted in this package's source recovery, provenance comparisons, input regeneration, build and verification tooling, reproduction attempts and documentation. Author approval, independent human review and reproduction by an external operator are distinct from these activities.

OpenAI’s Codex assisted in preparing this revision’s rights inventory, verification-record update, packaging and static comparison against the earlier source archive.
