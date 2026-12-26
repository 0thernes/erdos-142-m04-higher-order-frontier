# Epistemic Claims & Verification Boundary Ledger (`CLAIMS.md`)

**Repository:** `0thernes/erdos-142-m04-higher-order-frontier` (`v1.0.0`)  
**Author:** Alexander Stephen Donahue (`ORCID: 0009-0006-8168-9648`, Independent Researcher, Spokane, WA, USA)  
**Toolchain:** Lean `v4.36.0` (Zero Mathlib, `autoImplicit = false`, `warningAsError = true`, zero `sorry`, zero `admit`, zero `native_decide`, zero custom axioms)  
**Peer-Review Status:** **Not peer reviewed.**

---

## 1. Explicit Worldwide-Open Boundary (What This Repository Does NOT Claim)

1. **Erdős Problem #142 ($10,000 prize):** **REMAINS OPEN WORLDWIDE.** This repository does **not** prove an asymptotic formula for $r_k(N)$ for any $k \ge 3$ and does **not** claim to solve Erdős #142.
2. **Integer $r_4(N)$ past Green–Tao (2017) & integer $r_k(N)$ ($k \ge 5$) past Leng–Sah–Sawhney (2024):** **REMAIN OPEN WORLDWIDE.** This repository does **not** unconditionally beat $N \exp(-c (\log\log N)^{c_k})$ for integer $r_k(N)$ ($k \ge 5$) or $N (\log N)^{-c}$ for integer $r_4(N)$.
3. **Unconditional polylogarithmic / quasipolynomial $r_5(N)$ or $r_5(\mathbb{F}_7^n)$:** **REMAINS OPEN WORLDWIDE.** The three-killer density-increment closure in Module 6 is strictly tagged **`REDUCTION_ONLY`**: it proves that *if* Killers A (sub-exponential $U^4$ inverse step-3 nilsequence), B (non-splitting regular nil-Bohr shell), and C (polynomial degree-3 equidistribution) are simultaneously instantiated on a finite model, then the density increment and quasipolynomial bound follow by kernel-checked induction. It does **not** prove Killers A, B, or C unconditionally over $\mathbb{Z}$ or $\mathbb{F}_7^n$.
4. **Universal Gap-Slack Bounds vs. $o(N)$ Density:** Module 7 proves **exact, unconditional universal all-$k$ linear-plus-subquadratic density savings** $r_k(k^2) \le k^2 - k - \Omega(\sqrt{k})$ and $r_k(N) \le N - \lfloor N/k \rfloor - (e+1)\lfloor N/k^2 \rfloor$ for all $k \ge 4$ and all $N \in \mathbb{N}$ (with a sharp $(p-1)^2$ sandwich for primes $p$). These are **non-asymptotic finite-block / two-scale bounds** ($O(1/k)$ density loss); they are **never** marketed as $o(N)$ Szemerédi improvements.

---

## 2. Audited Machine-Checked Claims by Epistemic Class

### Class B — New / Original Machine-Checked Unconditional Theorems (Zero Mathlib)
| # | Lean Declaration | Module | Summary |
|---|---|---|---|
| B1 | `u4_bilinear_phase_graph_energy_exact` | `GowersU4AndAllOrderHierarchy` | Exact constant-1 Gowers $U^4$ bilinear phase-graph additive energy lower bound: $\|f\|_{U^4}^{48} \le 2^{-11n} \sum_{h_1} E(\Gamma_{\varphi(h_1, \cdot)})$ over $\mathbb{F}_2^n$ (zero asymptotic loss, arbitrary $n$). |
| B2 | `order4_prank_eq_one_srank_eq_n` | `Order4TensorRankB19` | First zero-Mathlib unbounded order-4 separation for **all primes $p$ and all $n \ge 1$**: $\operatorname{prank}_4(T_n) = 1 < n = \operatorname{srank}_4(T_n)$ for the balanced $(2,2)$ tensor $T_n(x,y,z,w) = (\sum x_i y_i)(\sum z_j w_j)$ via constructive $\mathbb{F}_p$ Gaussian elimination and bipartite pairing. |
| B3 | `all_order_gowers_strict_separation_f2` | `GowersU4AndAllOrderHierarchy` | Unconditional all-order ($\forall d \ge 1$) strict Gowers separation on $\mathbb{F}_2^d$: $\|f_d\|_{U^d}^{2^d} \le 1 - 2\cdot 2^{-d^2} < 1 = \|f_d\|_{U^{d+1}}^{2^{d+1}}$ via constructive $\mathbb{F}_2$-linear dependence. |
| B4 | `unipotent_all_s_commutator_filtration` & `unipotent_all_s_nilpotent` | `AllStepNilgroupsBCH` | Unconditional all-$s$ ($\forall s \ge 1$) lower central filtration $[U^{(a)}, U^{(b)}] \subseteq U^{(a+b)}$ and exact $s$-step nilpotency of unitriangular matrices $U_{s+1}(\mathbb{Z})$. |
| B5 | `gap_slack_master_ineq` & `gap_slack_quadratic_threshold` | `UniversalGapSlackAllK` | Universal all-$k$ Gap-Slack Residue Pigeonhole master inequality and closed-form quadratic threshold $10 e^2 + 11 e + 9 \le 3k \implies r_k(k^2) \le k^2 - k - (e+1)$ (yielding $r_k(k^2) \le k^2 - k - \Omega(\sqrt{k})$ unconditionally for all $k$). |
| B6 | `all_k_ge_4_square_block_double_sub` & `all_k_ge_4_two_scale_double_sub` & `all_k_unbounded_sqrt_two_scale` | `UniversalGapSlackAllK` | Complete unconditional all-$k \ge 4$ double-subtraction bound $r_k(k^2) \le k^2 - k - 2$ (joining analytic $k \ge 10$ with pure-kernel certified $k \in \{4..9\}$) and two-scale lift $r_k(N) \le N - \lfloor N/k \rfloor - (e+1)\lfloor N/k^2 \rfloor$ for all $N$. |
| B7 | `prime_square_block_sandwich` | `UniversalGapSlackAllK` | Exact prime square-block sandwich: for every prime $p \ge 5$, $(p-1)^2 \le r_p(p^2) \le p^2 - p - 2$, with explicit base-$p$ witness $A_p = \{x < p^2 : x/p < p-1 \land x\%p < p-1\}$. |
| B8 | `five_tier_strict_separation_tower`, `rankin_feasibility_ceiling_k5`, `rankin_k5_rules_out_q2` | `M04FiveTierRegimeAndReductions` | Exact integer-logarithm 5-tier strict separation tower (`Gowers 2001 < LSS 2024 < Polylog < Super-Polylog [OAI26] < Quasipoly(q)`) and Rankin 1961 ceiling proving $q \ge 3$ is required for $k=5$. |
| B9 | `cubic_part_rank_elimination_const` & `list_fiber_pigeonhole_density` | `ConditionedCubicVarietyF7` | Concrete elimination of a partition-rank-$R_3$ cubic form over $\mathbb{F}_p^n$ by appending only $R_3+1$ linear and $R_3+1$ quadratic equations (preventing $2^{d_3}$ cascade) plus exact zero-float fiber pigeonhole density increment. |

### Class C — Pure-Kernel Certified Finite Witnesses (Zero `native_decide`)
| # | Lean Declaration | Module | Summary |
|---|---|---|---|
| C1 | `quartic_f2_4_exact_4level_gowers_separation` | `GowersU4AndAllOrderHierarchy` | Exact pure-kernel rational values for the quartic phase $f_4$ on $\mathbb{F}_2^4$: $\|f_4\|_{U^2}^4 = 151/256$, $\|f_4\|_{U^3}^8 = 197/512$, $\|f_4\|_{U^4}^{16} = 197/512$, $\|f_4\|_{U^5}^{32} = 1$, proving strict 4-level separation $U^2 < U^3 < U^4 < U^5 = 1$. |
| C2 | `searchSmallK_all_false` & `searchSmallK_complete` | `UniversalGapSlackAllK` | Pure-kernel (`decide +kernel`, 1,112 total search nodes) soundness-proved refutation of $|B| = k+1$ on $[0, k^2)$ for all $k \in \{4, 5, 6, 7, 8, 9\}$. |
| C3 | `m04_exact_f5_f7_2d_caps` | `JamisonBrouwerSchrijverFp` | Exact 2D prime caps $r_5(\mathbb{F}_5^2) = 16$ and $r_7(\mathbb{F}_7^2) = 36$. |
| C4 | `conditioned_severs_exp_cascade_and_trap5_witness` | `ConditionedCubicVarietyF7` | Closed-form separation & Trap 5 witness at $d_3 = 4, R_3 = 1, d_{2,\text{init}} = 4$: conditioned single-atom quadratic count `12` vs. naive full-factor cascade `324` ($27\times$ reduction). |

### Class E — Classical & Frontier Literature Theorems Formalized Zero-Mathlib
| # | Lean Declaration | Module | Literature Source |
|---|---|---|---|
| E1 | `unitri4_three_step_nilpotent`, `unitri4_not_two_step_nilpotent`, `unitri4_exact_step3_bch_identity` | `AllStepNilgroupsBCH` | Classical 3-step unipotent group $U_4(\mathbb{Z})$ & Baker–Campbell–Hausdorff step-3 formula (integer-cleared by $279936 = 12 \cdot 23328$). |
| E2 | `leng2024_cubic_bracket_safe_interior_diff3_and_diff4` | `AllStepNilgroupsBCH` | Leng (2024) safe-interior cubic bracket polynomial $\Delta_d^3 \Phi_3$ and $\Delta_d^4 \Phi_3 = 0$. |
| E3 | `regular_nilbohr_radius_exists` | `AllStepNilgroupsBCH` | Bourgain (1999) doubling-pigeonhole regular Bohr / nil-Bohr radius existence. |
| E4 | `u3_phase_graph_energy_exact` & `thirdDerivPhase_S3_symm` | `GowersU4AndAllOrderHierarchy` | Gowers (1998) / Samorodnitsky (2007) $U^3$ phase-graph additive energy (exact constant 1) & $S_3$-symmetry of 3rd discrete derivative. |
| E5 | `order_d_diagonal_bias_strictly_increases`, `quartic_polarization_int`, `quartic_depolarize_inverses` | `Order4TensorRankB19` | Order-$d$ diagonal zero-product bias & 16-term quartic polarization $\Delta^4 Q(0) = 24 T(x,y,z,w)$ with modular inverses mod $5, 7, 11$. |
| E6 | `alon_furedi_hyperplane_covering_fp`, `jamison_brouwer_schrijver_blocking_set_fp`, `p_ap_free_f2_exact_all_primes`, `p_ap_free_fn_card_le` | `JamisonBrouwerSchrijverFp` | Alon–Füredi (1993) hyperplane covering, Jamison (1977) / Brouwer–Schrijver (1978) affine blocking sets ($|B| \ge n(p-1)+1$), exact all-prime $r_p(\mathbb{F}_p^2) = (p-1)^2$ and $r_p(\mathbb{F}_p^n) \le p^{n-2}(p-1)^2$. |

### Class `REDUCTION_ONLY` — Conditional 3-Killer Architecture + Non-Vacuity + Necessity
| # | Lean Declaration | Module | Summary |
|---|---|---|---|
| R1 | `m04_three_killers_imply_density_bound_reduction` | `M04FiveTierRegimeAndReductions` | Kernel-checked induction showing Killers A+B+C imply density-increment step bound. |
| R2 | `m04_three_killers_quasipoly_reduction` | `M04FiveTierRegimeAndReductions` | Kernel-checked quasipolynomial closure conditional on `M04ThreeKillerClosure M`. |
| R3 | `m04_killers_nonvacuous_and_necessary` | `M04FiveTierRegimeAndReductions` | Explicit non-vacuity realization + 3 adversarial counterexamples proving dropping any single killer (A, B, or C) breaks the closure. |


## Development analytical results (2026-12-26; separate from Class B/C/E Lean declarations)

| ID | Statement | Evidence / precise boundary |
| --- | --- | --- |
| M04-T1 | Joint polar-rank star counting, affine restriction rank loss ≤rc, and dense terminal proper 5-AP on a specified cubic atom at relative density ≥101/125 | Independently reviewed analytic proof and exact controls in [proof-packets/m04-cubic-terminal-quadratic-spread-obstruction-2026-12-26](proof-packets/m04-cubic-terminal-quadratic-spread-obstruction-2026-12-26/README.md). Requires independent leading linears, R_r≥2^r(d+2s+5) for each r=2,3 present, n≥s+1; ambient proper count >2452/14706125·7^(-d−s). Does not prove the assumed ranks for arbitrary inverse outputs. |
| M04-T2 | Vanishing balanced U3 and bounded quadratic spread need not guarantee any universal fixed fraction of independent-density 5-AP mixing | Explicit cubic block union, exact scalar ratio77/81, tensor ratio(77/81)^m; uniform on every nonempty ≤r quadratic fiber, even r≤L/32 for fixed m. Limiting density depends on m. Not AP-free or a disproof of density-dependent bounds/cubic-aware counting. |

Both are scoped analytical results, not formalized Lean declarations. W04/W05/W07/W08 actual inverse/increment/rank survival interfaces and OP-15 integer nil-Bohr transfer remain unproved here. No new asymptotic or global closure. The prior "worldwide-open" and historical formalization language above is the v1.0.0 release account, not a fresh global literature-ranking claim.


## M04-T3 and M04-T4 (new analytic development)

[Full proof and independent review](proof-packets/m04-plane-star-terminal-2026-12-26/README.md). T3: same rank budget as T1, relative density >=7/12 and ambient proper AP probability >3810964973/5190791529000 times 7^(-d-s1). T4: stronger joint degree-r polar rank >=2^r(d+2s2+5), s2=2d1+5d2+9d3, independent leading linears, n>=s2+4, density>=23/50 gives proper probability >1488136828093/448671256600644000 times 7^(-d-s2); n>=s2+3 at density>=47/100 also suffices. Actual cap22 elementary affine proof. Both finite-field, analytic and independently reviewed, not new Lean. No arbitrary inverse-output rank or low-density iteration. OP-15 and global r5 remain separate.

## M04-T5 (finite plane supersaturation and cube extremal bracket)

[Exact scoped proof and independent replay](proof-packets/m04-f7-line-plane-supersaturation-2026-12-26/README.md). Count distinct unordered proper 5AP sets, not oriented start-step pairs. Exact 36 of 50 plane occupancy minima; all other occupancy intervals explicitly bounded. Occupancy25 lower4 upper6, conditional normal-form census minimum9 only. Cube 104≤r5(F7^3)≤144; not exact. Independent arithmetic and paper reviews PASS, no new Lean, no asymptotic rate or general OP-14/OP-15 closure. Prior known r5(F7^2)=22 retained with no priority claim.


## Uniform finite-flat terminal (analytic development)

[Uniform finite-flat terminal bridge](proof-packets/m04-uniform-flat-terminal-2026-12-26/README.md) ([proof PDF](proof-packets/m04-uniform-flat-terminal-2026-12-26/paper.pdf)): arbitrary flat dimension and certified convex occupancy minorants under joint polar bias for every nonzero same-degree coefficient vector (including zero resultant leading form, excluded by the bias hypothesis). The independently reviewed finite cap r5(F7^3)<=144 gives relative density 211/500=42.2% under the larger explicit rank budget R_r>=2^r(d+2s+7), s=3d1+9d2+19d3, independent leading linears, and n>=s+6. Proper ambient AP probability >101728983975689213/18473926886782753012200 times 7^(-d-s). The related F5 cube cap48 is an independently reviewed upper bound, not an exact optimum. No new Lean, rank creation, sparse density iteration, integer transfer or global r5 claim. Prior plane-star and F7 census evidence retain their own scopes. The same paper is preserved byte-identically in [M03 development](https://github.com/0thernes/erdos-142-m03-f5-r4-effective/tree/d1887c811d883758eb72529ed7b59d3f1771bb5f/reconstruction/uniform-flat-terminal-bridge-development).
