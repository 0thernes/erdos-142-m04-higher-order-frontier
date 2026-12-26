# Target M04 Higher-Order Szemerédi Frontier (`erdos-142-m04-higher-order-frontier`)

[![Lean 4.36.0](https://img.shields.io/badge/Lean-v4.36.0%20(Zero%20Mathlib)-2b6cb0.svg)](lean-toolchain)
[![Axiom Audit](https://img.shields.io/badge/Axioms-38%2F38%20Standard%20Only-16a34a.svg)](VerifyAxioms.lean)
[![Kernel Check](https://img.shields.io/badge/leanchecker--fresh-PASS-16a34a.svg)](scripts/verify_m04_frontier.py)
[![License: Apache-2.0 / CC-BY-4.0](https://img.shields.io/badge/License-Apache--2.0%20%2F%20CC--BY--4.0-475569.svg)](LICENSE)

**Author:** Alexander Stephen Donahue ([ORCID `0009-0006-8168-9648`](https://orcid.org/0009-0006-8168-9648))  
**Affiliation:** Independent Researcher, Spokane, WA, USA (`0_0@0thernes.art` · [0thernes.art](https://0thernes.art))  
**Status:** Machine-checked zero-Mathlib Lean 4.36.0 formalization + AMS-LaTeX research monograph (**Not peer reviewed**).

> **Honest Epistemic Boundary (Read First):**  
> **Erdős Problem #142 ($10,000)**, unconditional integer $r_4(N)$ bounds past Green–Tao (2017), unconditional integer $r_k(N)$ ($k \ge 5$) bounds past Leng–Sah–Sawhney (2024), and unconditional polylogarithmic/quasipolynomial bounds for $r_5(N)$ or $r_5(\mathbb{F}_7^n)$ **ALL REMAIN OPEN WORLDWIDE**. This repository does **not** claim to solve Erdős #142 or unconditionally beat Leng–Sah–Sawhney (2024). All conditional three-killer theorems in Module 6 are explicitly tagged **`REDUCTION_ONLY`** and paired with non-vacuity and adversarial necessity counterexamples. See [CLAIMS.md](CLAIMS.md) and [STATEMENT_FIDELITY.md](STATEMENT_FIDELITY.md) for the complete line-by-line scope audit.

---

## 1. Seven-Module Zero-Mathlib Lean 4.36.0 Architecture

Total formal corpus: **7,235 lines**, **367 declarations** (**221 public theorems**), **38 audited crown theorems**, **0 Mathlib dependencies**, `autoImplicit = false`, `warningAsError = true`, **0 `sorry`**, **0 `admit`**, **0 `native_decide`**, **0 custom axioms**, verified by both `lake build` and independent **`lake env leanchecker --fresh`**.

| Module | File | Lines | Decls | Core Machine-Checked Results |
|---|---|---:|---:|---|
| 1 | `M04Frontier/AllStepNilgroupsBCH.lean` | 871 | 86 | 3-step nilpotency & strict step-2 separation of $U_4(\mathbb{Z})$; exact integer-cleared step-3 BCH identity ($279936$ scale); unconditional all-$s$ commutator filtration $[U^{(a)},U^{(b)}]\subseteq U^{(a+b)}$ & $s$-step nilpotency of $U_{s+1}(\mathbb{Z})$ ($\forall s \ge 1$); Leng (2024) safe-interior cubic bracket $\Delta_d^3\Phi_3$ & $\Delta_d^4\Phi_3=0$; Bourgain regular nil-Bohr radius existence. |
| 2 | `M04Frontier/GowersU4AndAllOrderHierarchy.lean` | 1,763 | 76 | Unconditional all-order strict Gowers separation on $\mathbb{F}_2^d$ ($\forall d \ge 1$); pure-kernel 4-level quartic separation on $\mathbb{F}_2^4$ ($U^2 = 151/256 < U^3 = (197/512)^{1/8} < U^4 = (197/512)^{1/16} < U^5 = 1$); exact Walsh/Parseval/$U^2$/$U^3$/$U^4$; constant-1 $U^3$ and **M04 $U^4$ bilinear phase-graph additive energy**; $S_3$-symmetry of 3rd discrete phase derivative. |
| 3 | `M04Frontier/Order4TensorRankB19.lean` | 884 | 42 | First zero-Mathlib unbounded order-4 separation for **all primes $p$ and all $n \ge 1$**: $\operatorname{prank}_4(T_n) = 1 < n = \operatorname{srank}_4(T_n)$ for the balanced $(2,2)$ tensor via constructive $\mathbb{F}_p$ Gaussian elimination; strict monotone order-$d$ diagonal zero-product bias; 16-term quartic polarization $\Delta^4 Q(0) = 24 T$ & inverses mod $5, 7, 11$. |
| 4 | `M04Frontier/ConditionedCubicVarietyF7.lean` | 313 | 20 | Concrete `CQVariety p n` elimination appending only $R_3+1$ linear & $R_3+1$ quadratic equations; zero-float fiber pigeonhole density increment; Trap 5 severing witness (`12` vs `324`, $27\times$ reduction at $d_3=4$). |
| 5 | `M04Frontier/JamisonBrouwerSchrijverFp.lean` | 1,310 | 58 | Constructive Combinatorial Nullstellensatz proofs of Alon–Füredi (1993) hyperplane covering and Jamison–Brouwer–Schrijver (1977/1978) affine blocking sets ($|B| \ge n(p-1)+1$); exact all-prime $r_p(\mathbb{F}_p^2) = (p-1)^2$, all-dimension $r_p(\mathbb{F}_p^n) \le p^{n-2}(p-1)^2$, concrete $r_5(\mathbb{F}_5^2) = 16$ & $r_7(\mathbb{F}_7^2) = 36$. |
| 6 | `M04Frontier/M04FiveTierRegimeAndReductions.lean` | 462 | 26 | Exact integer-log 5-tier strict rate-ladder tower (`Gowers 2001 < LSS 2024 < Polylog < Super-Polylog < Quasipoly(q)`); Rankin (1961) feasibility ceiling proving $q \ge 3$ for $k=5$; **`REDUCTION_ONLY`** 3-Killer density-increment & quasipolynomial closures + non-vacuity realization + 3 adversarial necessity counterexamples. |
| 7 | `M04Frontier/UniversalGapSlackAllK.lean` | 1,632 | 59 | Universal all-$k$ Gap-Slack Residue Pigeonhole (`10e^2 + 11e + 9 <= 3k -> r_k(k^2) <= k^2 - k - (e+1)`), pure-kernel `decide +kernel` soundness-proved refutation of $|B|=k+1$ for $k=4..9$ (1,112 nodes, 0 `native_decide`), complete all-$k \ge 4$ double-subtraction & two-scale lift $r_k(N) \le N - \lfloor N/k \rfloor - (e+1)\lfloor N/k^2 \rfloor$, and exact prime sandwich $(p-1)^2 \le r_p(p^2) \le p^2 - p - 2$. |

---

## 2. Independent Reproduction & Verification

```bash
# 1. Build all zero-Mathlib Lean 4.36.0 targets (warningAsError = true)
lake build M04Frontier VerifyAxioms Solution

# 2. Independent fresh kernel replay via leanchecker
lake env leanchecker --fresh M04Frontier
lake env leanchecker --fresh Solution

# 3. Full 6-gate zero-float AST oracle, axiom audit & live negative tamper rejection
python3 scripts/verify_m04_frontier.py

# 4. M04 Computational Adversarial Arena (Traps 4, 5, 6 & k=4..9 DFS audit)
python3 scripts/m04_adversarial_arena.py
```

---

## 3. Verbatim `#print axioms` Audit (`VerifyAxioms.lean`)

All **38 crown theorems** depend strictly on Lean's standard logical kernel axioms `[propext, Classical.choice, Quot.sound]` (with 8 requiring zero `Classical.choice` or zero axioms at all, zero `sorryAx`, zero `Lean.ofReduceBool`, zero `Lean.trustCompiler`, and zero custom axioms):

```text
'M04Frontier.AllStepNilgroupsBCH.Unitri4.unitri4_three_step_nilpotent' depends on axioms: [propext, Classical.choice, Quot.sound]
'M04Frontier.AllStepNilgroupsBCH.Unitri4.unitri4_not_two_step_nilpotent' does not depend on any axioms
'M04Frontier.AllStepNilgroupsBCH.Lie4.unitri4_exact_step3_bch_identity' depends on axioms: [propext, Classical.choice, Quot.sound]
'M04Frontier.AllStepNilgroupsBCH.unipotent_all_s_commutator_filtration' depends on axioms: [propext, Quot.sound]
'M04Frontier.AllStepNilgroupsBCH.unipotent_all_s_nilpotent' depends on axioms: [propext, Quot.sound]
'M04Frontier.AllStepNilgroupsBCH.leng2024_cubic_bracket_safe_interior_diff3_and_diff4' depends on axioms: [propext, Classical.choice, Quot.sound]
'M04Frontier.AllStepNilgroupsBCH.regular_nilbohr_radius_exists' depends on axioms: [propext, Classical.choice, Quot.sound]
'M04Frontier.GowersU4AndAllOrder.all_order_gowers_strict_separation_f2' depends on axioms: [propext, Classical.choice, Quot.sound]
'M04Frontier.GowersU4AndAllOrder.quartic_f2_4_exact_4level_gowers_separation' depends on axioms: [propext, Classical.choice, Quot.sound]
'M04Frontier.GowersU4AndAllOrder.u3_phase_graph_energy_exact' depends on axioms: [propext, Classical.choice, Quot.sound]
'M04Frontier.GowersU4AndAllOrder.u4_bilinear_phase_graph_energy_exact' depends on axioms: [propext, Classical.choice, Quot.sound]
'M04Frontier.GowersU4AndAllOrder.thirdDerivPhase_S3_symm' depends on axioms: [propext, Quot.sound]
'M04Frontier.Order4TensorRankB19.order4_prank_eq_one_srank_eq_n' depends on axioms: [propext, Classical.choice, Quot.sound]
'M04Frontier.Order4TensorRankB19.order_d_diagonal_bias_strictly_increases' depends on axioms: [propext, Quot.sound]
'M04Frontier.Order4TensorRankB19.quartic_polarization_int' depends on axioms: [propext, Quot.sound]
'M04Frontier.Order4TensorRankB19.quartic_depolarize_inverses' does not depend on any axioms
'M04Frontier.ConditionedCubicVarietyF7.cubic_part_rank_elimination_const' depends on axioms: [propext, Classical.choice, Quot.sound]
'M04Frontier.ConditionedCubicVarietyF7.list_fiber_pigeonhole_density' depends on axioms: [propext, Quot.sound]
'M04Frontier.ConditionedCubicVarietyF7.conditioned_severs_exp_cascade_and_trap5_witness' depends on axioms: [propext, Classical.choice, Quot.sound]
'M04Frontier.JamisonBrouwerSchrijver.alon_furedi_hyperplane_covering_fp' depends on axioms: [propext, Classical.choice, Quot.sound]
'M04Frontier.JamisonBrouwerSchrijver.jamison_brouwer_schrijver_blocking_set_fp' depends on axioms: [propext, Classical.choice, Quot.sound]
'M04Frontier.JamisonBrouwerSchrijver.p_ap_free_f2_exact_all_primes' depends on axioms: [propext, Classical.choice, Quot.sound]
'M04Frontier.JamisonBrouwerSchrijver.p_ap_free_fn_card_le' depends on axioms: [propext, Classical.choice, Quot.sound]
'M04Frontier.JamisonBrouwerSchrijver.m04_exact_f5_f7_2d_caps' depends on axioms: [propext, Classical.choice, Quot.sound]
'M04Frontier.FiveTierRegimeAndReductions.five_tier_strict_separation_tower' depends on axioms: [propext, Classical.choice, Quot.sound]
'M04Frontier.FiveTierRegimeAndReductions.rankin_feasibility_ceiling_k5' depends on axioms: [propext, Classical.choice, Quot.sound]
'M04Frontier.FiveTierRegimeAndReductions.rankin_k5_rules_out_q2' depends on axioms: [propext, Classical.choice, Quot.sound]
'M04Frontier.FiveTierRegimeAndReductions.m04_three_killers_imply_density_bound_reduction' depends on axioms: [propext, Classical.choice, Quot.sound]
'M04Frontier.FiveTierRegimeAndReductions.m04_three_killers_quasipoly_reduction' depends on axioms: [propext, Classical.choice, Quot.sound]
'M04Frontier.FiveTierRegimeAndReductions.m04_killers_nonvacuous_and_necessary' depends on axioms: [propext, Quot.sound]
'M04Frontier.UniversalGapSlack.gap_slack_master_ineq' depends on axioms: [propext, Classical.choice, Quot.sound]
'M04Frontier.UniversalGapSlack.gap_slack_quadratic_threshold' depends on axioms: [propext, Classical.choice, Quot.sound]
'M04Frontier.UniversalGapSlack.searchSmallK_all_false' depends on axioms: [propext, Classical.choice, Quot.sound]
'M04Frontier.UniversalGapSlack.searchSmallK_complete' depends on axioms: [propext, Classical.choice, Quot.sound]
'M04Frontier.UniversalGapSlack.all_k_ge_4_square_block_double_sub' depends on axioms: [propext, Classical.choice, Quot.sound]
'M04Frontier.UniversalGapSlack.all_k_ge_4_two_scale_double_sub' depends on axioms: [propext, Classical.choice, Quot.sound]
'M04Frontier.UniversalGapSlack.all_k_unbounded_sqrt_two_scale' depends on axioms: [propext, Classical.choice, Quot.sound]
'M04Frontier.UniversalGapSlack.prime_square_block_sandwich' depends on axioms: [propext, Classical.choice, Quot.sound]
```

---

## 4. Manuscript, Provenance & AI-Assistance Disclosure

- **AMS-LaTeX Monograph Source:** [`paper/main.tex`](paper/main.tex) and [`paper/references.bib`](paper/references.bib).
- **Frozen Release PDF:** `dist/Donahue_2026_erdos142_m04_higher_order_frontier.pdf` (SHA-256 recorded in `CHECKSUMS.sha256`).
- **arXiv Clean-Room Tarball:** `dist/arxiv_submission.tar.gz`.
- **AI-Assistance Disclosure (CRediT):** Conceptualization, research direction, verification standards, and final editorial sign-off were performed by Alexander Stephen Donahue; AI-assisted proof synthesis, Lean 4 formalization drafting, adversarial test generation, and LaTeX typesetting were employed under full machine-checked verification (`leanchecker --fresh` + zero-float independent Python oracles).
- **License:** Lean 4 sources, verification scripts, and CI workflows are dual-licensed under `Apache-2.0`; the monograph PDF, LaTeX text, and documentation are licensed under `CC-BY-4.0`.


## Development research packet (26 December 2026)

[**Cubic polar-star terminal and quadratic-spread obstruction**](proof-packets/m04-cubic-terminal-quadratic-spread-obstruction-2026-12-26/README.md) ([AMS paper PDF](proof-packets/m04-cubic-terminal-quadratic-spread-obstruction-2026-12-26/paper.pdf), [editable TeX](proof-packets/m04-cubic-terminal-quadratic-spread-obstruction-2026-12-26/paper.tex)). Two complementary, independently reviewed finite-field mathematical developments for M04/OP-14, not additions to the historical 38 Lean crown declarations:

- For degree-r factors (r≤3), d=sum d_r and s=sum r d_r, independent leading linears, joint polar analytic rank R_r≥2^r(d+2s+5), n≥s+1, every atom is nonempty and every subset of relative density ≥101/125=.808 contains a proper 5-AP. Exact lower probability 2452/14706125·7^(-d−s) as a proportion of all ambient pairs, counting only nonzero steps. Affine codimension c costs at most rc in joint analytic rank; nonlinear conditioning is not covered.
- A cubic-block union can be nearly uniform on every nonempty bounded quadratic fiber, even certain dimension-growing families, and have vanishing balanced U3, while proper 5-AP density falls below an arbitrary fixed fraction of the independent-density baseline. Exact scalar count 33, ratio 77/81, tensor ratio (77/81)^m. The positive limiting density depends on m. Not a 5-AP-free construction.

Scope: actual high-density terminal count for the finite-field engine, and a lower-order shortcut obstruction. No low-density inverse/increment, no integer transfer, no unconditional asymptotic r5 or higher-k improvement, no global Erdős #142 proof, no new Lean verification. Run python -B proof-packets/m04-cubic-terminal-quadratic-spread-obstruction-2026-12-26/verify.py (standard-library exact controls); the original Lean and oracle workflow steps are still retained. Current CHECKSUMS.sha256 is a checkout-stable manifest; see [manifest erratum](ERRATA.md) for preserved historical original checksums and exact line-ending discrepancy.


## Plane-star terminal development (26 December 2026)

[Independently reviewed new proof packet](proof-packets/m04-plane-star-terminal-2026-12-26/README.md) ([PDF](proof-packets/m04-plane-star-terminal-2026-12-26/paper.pdf), [TeX](proof-packets/m04-plane-star-terminal-2026-12-26/paper.tex)). For the same joint polar-rank line-star hypotheses as M04-T1, 7/12 relative density suffices, proper ambient pair probability >3810964973/5190791529000 times 7^(-d-s1). With stronger two-plane joint rank and n>=s2+4, 23/50 suffices, proper probability >1488136828093/448671256600644000 times 7^(-d-s2); alternate n>=s2+3 at 47/100. Exact affine-plane capacity22 and multiplicity upper bound, not uniform induced line sampling. No new Lean or global closure; previous proof and historical release retained.

## Finite F7 plane and cube development (26 December 2026)

[Independent mathematical proof and exact certificates](proof-packets/m04-f7-line-plane-supersaturation-2026-12-26/README.md) ([AMS PDF](proof-packets/m04-f7-line-plane-supersaturation-2026-12-26/paper.pdf), [TeX](proof-packets/m04-f7-line-plane-supersaturation-2026-12-26/paper.tex), [all occupancy bounds](proof-packets/m04-f7-line-plane-supersaturation-2026-12-26/refined-envelope.json)). The minimum number of distinct unordered proper five-sets has exact equality at 36 of 50 plane occupancies (0–23,36,39–49); each remaining occupancy has a certified lower and witnessed upper. At occupancy25, exact cost-three normal-form exhaustion gives lower4, witnessed upper6. The conditional completion minimum9 is not a general lower. In F7^3, an explicit 104-point witness and exact plane-deficit moments give 104≤r5≤144. Prior known F7^2 cap22 is independently replayed, no priority claim. No new Lean, global higher-order inverse/density increment or integer transfer. This is finite M04/OP-14 research; the existing formal statements and releases remain unchanged.


## Uniform finite-flat terminal (analytic development)

[Uniform finite-flat terminal bridge](proof-packets/m04-uniform-flat-terminal-2026-12-26/README.md) ([proof PDF](proof-packets/m04-uniform-flat-terminal-2026-12-26/paper.pdf)): arbitrary flat dimension and certified convex occupancy minorants under joint polar bias for every nonzero same-degree coefficient vector (including zero resultant leading form, excluded by the bias hypothesis). The independently reviewed finite cap r5(F7^3)<=144 gives relative density 211/500=42.2% under the larger explicit rank budget R_r>=2^r(d+2s+7), s=3d1+9d2+19d3, independent leading linears, and n>=s+6. Proper ambient AP probability >101728983975689213/18473926886782753012200 times 7^(-d-s). The related F5 cube cap48 is an independently reviewed upper bound, not an exact optimum. No new Lean, rank creation, sparse density iteration, integer transfer or global r5 claim. Prior plane-star and F7 census evidence retain their own scopes. The same paper is preserved byte-identically in [M03 development](https://github.com/0thernes/erdos-142-m03-f5-r4-effective/tree/d1887c811d883758eb72529ed7b59d3f1771bb5f/reconstruction/uniform-flat-terminal-bridge-development).
