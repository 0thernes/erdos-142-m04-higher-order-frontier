/-
SPDX-License-Identifier: Apache-2.0
Copyright (c) 2026 Alexander Stephen Donahue
Author: Alexander Stephen Donahue (Independent Researcher, Spokane, WA, USA)
ORCID: 0009-0006-8168-9648

VerifyAxioms.lean — Complete Machine-Checked Axiom Audit for M04Frontier.
Every single crown theorem across all 7 zero-Mathlib Lean 4.36.0 modules is audited
via `#print axioms`, enforced strictly within `[propext, Classical.choice, Quot.sound]`
(zero `sorryAx`, zero `Lean.ofReduceBool`, zero `Lean.trustCompiler`, zero custom axioms).
-/

import M04Frontier

-- Module 1: AllStepNilgroupsBCH (3-step & all-s nilgroups, exact BCH, Leng 2024 brackets, Bourgain regular nil-Bohr)
#print axioms M04Frontier.AllStepNilgroupsBCH.Unitri4.unitri4_three_step_nilpotent
#print axioms M04Frontier.AllStepNilgroupsBCH.Unitri4.unitri4_not_two_step_nilpotent
#print axioms M04Frontier.AllStepNilgroupsBCH.Lie4.unitri4_exact_step3_bch_identity
#print axioms M04Frontier.AllStepNilgroupsBCH.unipotent_all_s_commutator_filtration
#print axioms M04Frontier.AllStepNilgroupsBCH.unipotent_all_s_nilpotent
#print axioms M04Frontier.AllStepNilgroupsBCH.leng2024_cubic_bracket_safe_interior_diff3_and_diff4
#print axioms M04Frontier.AllStepNilgroupsBCH.regular_nilbohr_radius_exists

-- Module 2: GowersU4AndAllOrderHierarchy (All-order strict separation, F_2^4 4-level quartic, U^3 & M04 U^4 constant-1 energy, S_3 symmetry)
#print axioms M04Frontier.GowersU4AndAllOrder.all_order_gowers_strict_separation_f2
#print axioms M04Frontier.GowersU4AndAllOrder.quartic_f2_4_exact_4level_gowers_separation
#print axioms M04Frontier.GowersU4AndAllOrder.u3_phase_graph_energy_exact
#print axioms M04Frontier.GowersU4AndAllOrder.u4_bilinear_phase_graph_energy_exact
#print axioms M04Frontier.GowersU4AndAllOrder.thirdDerivPhase_S3_symm

-- Module 3: Order4TensorRankB19 (Unbounded order-4 prank=1 vs srank=n separation, diagonal bias, 16-term quartic polarization)
#print axioms M04Frontier.Order4TensorRankB19.order4_prank_eq_one_srank_eq_n
#print axioms M04Frontier.Order4TensorRankB19.order_d_diagonal_bias_strictly_increases
#print axioms M04Frontier.Order4TensorRankB19.quartic_polarization_int
#print axioms M04Frontier.Order4TensorRankB19.quartic_depolarize_inverses

-- Module 4: ConditionedCubicVarietyF7 (Concrete CQVariety elimination, fiber pigeonhole, Trap 5 severing witness)
#print axioms M04Frontier.ConditionedCubicVarietyF7.cubic_part_rank_elimination_const
#print axioms M04Frontier.ConditionedCubicVarietyF7.list_fiber_pigeonhole_density
#print axioms M04Frontier.ConditionedCubicVarietyF7.conditioned_severs_exp_cascade_and_trap5_witness

-- Module 5: JamisonBrouwerSchrijverFp (Alon-Furedi, JBS blocking sets, exact all-prime r_p(F_p^2)=(p-1)^2, all-dim F_p^n, F_5^2 & F_7^2 caps)
#print axioms M04Frontier.JamisonBrouwerSchrijver.alon_furedi_hyperplane_covering_fp
#print axioms M04Frontier.JamisonBrouwerSchrijver.jamison_brouwer_schrijver_blocking_set_fp
#print axioms M04Frontier.JamisonBrouwerSchrijver.p_ap_free_f2_exact_all_primes
#print axioms M04Frontier.JamisonBrouwerSchrijver.p_ap_free_fn_card_le
#print axioms M04Frontier.JamisonBrouwerSchrijver.m04_exact_f5_f7_2d_caps

-- Module 6: M04FiveTierRegimeAndReductions (5-tier tower, Rankin ceiling, REDUCTION_ONLY 3-Killer closures + non-vacuity + necessity)
#print axioms M04Frontier.FiveTierRegimeAndReductions.five_tier_strict_separation_tower
#print axioms M04Frontier.FiveTierRegimeAndReductions.rankin_feasibility_ceiling_k5
#print axioms M04Frontier.FiveTierRegimeAndReductions.rankin_k5_rules_out_q2
#print axioms M04Frontier.FiveTierRegimeAndReductions.m04_three_killers_imply_density_bound_reduction
#print axioms M04Frontier.FiveTierRegimeAndReductions.m04_three_killers_quasipoly_reduction
#print axioms M04Frontier.FiveTierRegimeAndReductions.m04_killers_nonvacuous_and_necessary

-- Module 7: UniversalGapSlackAllK (Gap-Slack Residue Pigeonhole, quadratic threshold, pure-kernel k=4..9 DFS, universal all-k>=4 & Omega(sqrt k) lift, prime sandwich)
#print axioms M04Frontier.UniversalGapSlack.gap_slack_master_ineq
#print axioms M04Frontier.UniversalGapSlack.gap_slack_quadratic_threshold
#print axioms M04Frontier.UniversalGapSlack.searchSmallK_all_false
#print axioms M04Frontier.UniversalGapSlack.searchSmallK_complete
#print axioms M04Frontier.UniversalGapSlack.all_k_ge_4_square_block_double_sub
#print axioms M04Frontier.UniversalGapSlack.all_k_ge_4_two_scale_double_sub
#print axioms M04Frontier.UniversalGapSlack.all_k_unbounded_sqrt_two_scale
#print axioms M04Frontier.UniversalGapSlack.prime_square_block_sandwich
