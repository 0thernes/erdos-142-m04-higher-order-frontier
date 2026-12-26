# Statement Fidelity, Non-Vacuity & Adversarial Audit (`STATEMENT_FIDELITY.md`)

**Repository:** `0thernes/erdos-142-m04-higher-order-frontier` (`v1.0.0`)  
**Author:** Alexander Stephen Donahue (`ORCID: 0009-0006-8168-9648`, Independent Researcher, Spokane, WA, USA)

---

## 1. Zero-Loophole Statement Fidelity Table

Every exported crown theorem in `Solution.lean` / `VerifyAxioms.lean` is checked line-by-line against its intended mathematical statement to ensure zero division-by-zero junk values, zero vacuous hypotheses, zero weakened quantifiers, and honest scope attribution.

| Declaration | Mathematical Statement | Domain / Quantifiers | Scope / Caveats |
|---|---|---|---|
| `Unitri4.unitri4_three_step_nilpotent` & `unitri4_not_two_step_nilpotent` | $[[[g,h],k],l] = 1$ in $U_4(\mathbb{Z})$ and $\exists g,h,k$ with $[[g,h],k] \neq 1$. | $\forall g,h,k,l \in U_4(\mathbb{Z})$ | Exact integer 4×4 unipotent matrices; strict step-3 separation from Heisenberg $H_3(\mathbb{Z})$. |
| `Lie4.unitri4_exact_step3_bch_identity` | $\log(\exp(X)\exp(Y)) = X + Y + \frac{1}{2}[X,Y] + \frac{1}{12}[X,[X,Y]] - \frac{1}{12}[Y,[X,Y]]$ in $\mathfrak{u}_4(\mathbb{Q})$. | $\forall X, Y \in \mathfrak{u}_4(\mathbb{Z})$ | Denominators cleared by exact integer scaling $279936 = 12 \cdot 23328$ (no floating point or truncated series). |
| `unipotent_all_s_commutator_filtration` & `unipotent_all_s_nilpotent` | $[U^{(a)}, U^{(b)}] \subseteq U^{(a+b)}$ and $s$-fold iterated commutator vanishes in $U_{s+1}(\mathbb{Z})$. | $\forall m,a,b \ge 1$, $\forall s \ge 1$ | Exact finite matrix ring `Fin m → Fin m → Int`; constructive matrix inverse proved via nilpotent Neumann series. |
| `leng2024_cubic_bracket_safe_interior_diff3_and_diff4` | On the safe interior (zero carry mod $P, Q$), $\Delta_d^3 \Phi_3(x)$ is constant and $\Delta_d^4 \Phi_3(x) = 0$. | $\forall P,Q > 0$, $\forall \alpha,\beta,\gamma,x,d \in \mathbb{N}$ under explicit non-carry bounds | Exact Euclidean integer quotient/remainder; models the safe-interior cubic bracket polynomial of Leng (2024). |
| `regular_nilbohr_radius_exists` | If $V$ is monotone with $V(2Dm) \le 2^D V(0)$, $\exists j < Dm$ with $m(V(2j+2)-V(2j)) \le V(2j)$. | $\forall D, m \ge 1$, $\forall V : \mathbb{N} \to \mathbb{N}$ | Exact integer form of Bourgain's regular Bohr/nil-Bohr radius pigeonhole via Bernoulli's inequality $(1 + 1/m)^m \ge 2$. |
| `all_order_gowers_strict_separation_f2` | For $f_d(x) = (-1)^{\prod x_i}$ on $\mathbb{F}_2^d$, $\|f_d\|_{U^{d+1}}^{2^{d+1}} = 1$ and $\|f_d\|_{U^d}^{2^d} \le 1 - 2\cdot 2^{-d^2}$. | $\forall d \ge 1$ | Unnormalized exact integer cube sums $2^{d(d+2)}$ and $2^{d(d+1)} - 2\cdot 2^d$; zero rounding. |
| `quartic_f2_4_exact_4level_gowers_separation` | For $f_4(x) = (-1)^{x_0 x_1 x_2 x_3}$ on $\mathbb{F}_2^4$, exact integer cube sums yield $U^2 < U^3 < U^4 < U^5 = 1$. | Concrete $n = 4$ over $\mathbb{F}_2^4$ | Discharged purely by kernel reduction (`decide +kernel`, zero `native_decide`). |
| `u3_phase_graph_energy_exact` & `u4_bilinear_phase_graph_energy_exact` | Exact constant-1 $U^3$ and $U^4$ (bilinear) phase-graph additive energy lower bounds over $\mathbb{F}_2^n$. | $\forall n \in \mathbb{N}$, $\forall f : \mathbb{F}_2^n \to \{-1,0,1\}$ | Uses exact Cauchy–Schwarz & Parseval over $\mathbb{Z}$ with zero lossy constants. |
| `order4_prank_eq_one_srank_eq_n` | For $T_n(x,y,z,w) = (\sum x_i y_i)(\sum z_j w_j)$ over $\mathbb{F}_p^n$, $\operatorname{prank}_4(T_n) = 1$ and $\operatorname{srank}_4(T_n) = n$. | $\forall$ prime $p$, $\forall n \ge 1$ | Constructive $\mathbb{F}_p$ prime predicate `PrimeMod p` (2 ≤ p and no proper divisor); constructive echelon nullspace. |
| `cubic_part_rank_elimination_const` & `conditioned_severs_exp_cascade_and_trap5_witness` | Appending $R_3+1$ linear and $R_3+1$ quadratic eqs fixes a partition-rank-$R_3$ cubic form to constant on the subvariety; Trap 5 compares `12` vs `324`. | $\forall p, n$, concrete `CQVariety p n` | Directly formalizes Blueprint A's severing of the naive $2^{d_3}$ factor-refinement cascade. |
| `alon_furedi_hyperplane_covering_fp` & `jamison_brouwer_schrijver_blocking_set_fp` | Hyperplanes missing $x_0$ covering $\mathbb{F}_p^n \setminus \{x_0\}$ satisfy $|L| \ge n(p-1)$; every affine hyperplane blocking set has $|B| \ge n(p-1)+1$. | $\forall$ prime $p$, $\forall n \ge 1$ | Proved via Combinatorial Nullstellensatz / polynomial degree induction directly in Lean 4 core (zero Mathlib). |
| `p_ap_free_f2_exact_all_primes` & `p_ap_free_fn_card_le` & `m04_exact_f5_f7_2d_caps` | $r_p(\mathbb{F}_p^2) = (p-1)^2$ exactly for all primes $p$, $r_p(\mathbb{F}_p^n) \le p^{n-2}(p-1)^2$ for all $n \ge 2$, and concrete $r_5(\mathbb{F}_5^2)=16, r_7(\mathbb{F}_7^2)=36$. | $\forall$ prime $p$, $\forall n \ge 2$ | Dualizes JBS blocking sets on affine lines in $\mathbb{F}_p^2$ and fibers $\mathbb{F}_p^n$ into $p^{n-2}$ parallel 2D planes. |
| `five_tier_strict_separation_tower` & `rankin_feasibility_ceiling_k5` | Strict monotonicity across all 5 M04 density tiers (`Gowers < LSS < Polylog < Super-Polylog < Quasipoly(q)`) and $q \ge 3$ Rankin ceiling for $k=5$. | $\forall q \ge 1$, $\forall N$ with $\log_2\log_2 N \ge \max(36, (10+2q)q)$ | Integer-logarithm reciprocals avoiding float precision artifacts. |
| `m04_three_killers_imply_density_bound_reduction` & `m04_three_killers_quasipoly_reduction` | **REDUCTION_ONLY:** Killers A + B + C imply the density increment and quasipolynomial bound. | Abstract finite `M04ThreeKillerModel` | Explicitly paired with `m04_killers_nonvacuous_and_necessary` proving non-vacuity and strict necessity of all 3 killers. |
| `gap_slack_master_ineq`, `gap_slack_quadratic_threshold`, `all_k_ge_4_square_block_double_sub`, `all_k_ge_4_two_scale_double_sub`, `all_k_unbounded_sqrt_two_scale`, `prime_square_block_sandwich` | Universal all-$k \ge 4$ double-subtraction $r_k(k^2) \le k^2 - k - 2$, unbounded $\Omega(\sqrt{k})$ threshold $10e^2+11e+9 \le 3k$, two-scale lift to all $N$, and prime sandwich $(p-1)^2 \le r_p(p^2) \le p^2 - p - 2$. | $\forall k \ge 4$, $\forall N \in \mathbb{N}$, $\forall$ prime $p$ | Analytic Gap-Slack covers $k \ge 10$; pure-kernel `searchSmallK_all_false` + `searchSmallK_complete` covers $k \in \{4..9\}$ with 0 `native_decide`. |

---

## 2. Anti-Vacuity & Adversarial Controls

- **Non-Vacuity:**
  - `Unitri4.unitri4_not_two_step_nilpotent` constructs an explicit non-trivial 3-step commutator witness.
  - `m04_killers_nonvacuous_and_necessary` constructs an explicit concrete `M04ThreeKillerModel` satisfying `M04ThreeKillerClosure` (confirming the conditional hypotheses are satisfiable, not vacuous).
  - `gridWitness2 p` and `primeSquareWitness p` construct explicit tight $p$-AP-free witnesses of exact cardinality $(p-1)^2$.
- **Adversarial Negative Controls:**
  - `m04_killers_nonvacuous_and_necessary` proves 3 independent counterexamples showing that dropping Killer A, Killer B, or Killer C individually allows the density bound to fail.
  - `scripts/verify_m04_frontier.py` runs a **live negative tamper test** injecting a temporary `sorry` / false claim and asserting Lean exits non-zero, plus an AST zero-float / zero-forbidden-construct scanner across all `.lean` and `.py` files.
  - `scripts/m04_adversarial_arena.py` executes exact-integer adversarial simulations of `Trap 4` (cubic Weyl sum on $\mathbb{F}_7^3$), `Trap 5` ($27\times$ naive factor cascade vs. conditioned single atom), and `Trap 6` (step-3 cubic bracket carry leakage on $\mathbb{Z}/2003\mathbb{Z}$).


## Development proof packet statement fidelity (2026-12-26)

The own analytical proofs in proof-packets/m04-cubic-terminal-quadratic-spread-obstruction-2026-12-26/paper.tex are independently reviewed and accompanied by exact Python arithmetic/finite controls. Their assumptions are explicitly joint polar analytic rank, leading-linear independence, and terminal dimension, not inferred from the existing Lean cubic-rank model. Proper count conventions are separate in the two parts: ambient pairs with h≠0 vs normalization over nonzero directions. No new Lean bridge is asserted. The existing formal source, Challenge and Solution are byte-identical to the original immutable Git revision. Manifest EOL repair is documented in ERRATA.md and does not certify a new semantic replay.
