/-
SPDX-License-Identifier: Apache-2.0
Copyright (c) 2026 Alexander Stephen Donahue
Author: Alexander Stephen Donahue (Independent Researcher, Spokane, WA, USA)
ORCID: 0009-0006-8168-9648

Solution.lean — Palomar-Ready Public Facade for M04Frontier.
Re-exports all 38 audited crown theorems across all 7 zero-Mathlib Lean 4.36.0 modules
under `M04Solution` AND provides explicit type-matched proofs for all `Challenge.lean`
target signatures with zero `sorry`, zero `admit`, zero `native_decide`, and zero custom axioms.
-/

import M04Frontier

namespace M04Solution

-- Re-export all 38 audited crown theorems cleanly into `M04Solution`
export M04Frontier.AllStepNilgroupsBCH.Unitri4
  (unitri4_three_step_nilpotent unitri4_not_two_step_nilpotent)
export M04Frontier.AllStepNilgroupsBCH.Lie4
  (unitri4_exact_step3_bch_identity)
export M04Frontier.AllStepNilgroupsBCH
  (unipotent_all_s_commutator_filtration unipotent_all_s_nilpotent
   leng2024_cubic_bracket_safe_interior_diff3_and_diff4 regular_nilbohr_radius_exists)
export M04Frontier.GowersU4AndAllOrder
  (all_order_gowers_strict_separation_f2 quartic_f2_4_exact_4level_gowers_separation
   u3_phase_graph_energy_exact u4_bilinear_phase_graph_energy_exact thirdDerivPhase_S3_symm)
export M04Frontier.Order4TensorRankB19
  (order4_prank_eq_one_srank_eq_n order_d_diagonal_bias_strictly_increases
   quartic_polarization_int quartic_depolarize_inverses)
export M04Frontier.ConditionedCubicVarietyF7
  (cubic_part_rank_elimination_const list_fiber_pigeonhole_density
   conditioned_severs_exp_cascade_and_trap5_witness)
export M04Frontier.JamisonBrouwerSchrijver
  (alon_furedi_hyperplane_covering_fp jamison_brouwer_schrijver_blocking_set_fp
   p_ap_free_f2_exact_all_primes p_ap_free_fn_card_le m04_exact_f5_f7_2d_caps)
export M04Frontier.FiveTierRegimeAndReductions
  (five_tier_strict_separation_tower rankin_feasibility_ceiling_k5 rankin_k5_rules_out_q2
   m04_three_killers_imply_density_bound_reduction m04_three_killers_quasipoly_reduction
   m04_killers_nonvacuous_and_necessary)
export M04Frontier.UniversalGapSlack
  (gap_slack_master_ineq gap_slack_quadratic_threshold searchSmallK_all_false searchSmallK_complete
   all_k_ge_4_square_block_double_sub all_k_ge_4_two_scale_double_sub
   all_k_unbounded_sqrt_two_scale prime_square_block_sandwich)

-- Explicit signature-matched verification witnesses mirroring `Challenge.lean`
theorem challenge_unitri4_three_step_nilpotent :
    ∀ g h k l : M04Frontier.AllStepNilgroupsBCH.Unitri4,
      M04Frontier.AllStepNilgroupsBCH.Unitri4.comm
        (M04Frontier.AllStepNilgroupsBCH.Unitri4.comm
          (M04Frontier.AllStepNilgroupsBCH.Unitri4.comm g h) k) l =
      M04Frontier.AllStepNilgroupsBCH.Unitri4.one :=
  unitri4_three_step_nilpotent

theorem challenge_order4_prank_eq_one_srank_eq_n :
    ∀ (p n : Nat), M04Frontier.Order4TensorRankB19.PrimeMod p →
      M04Frontier.Order4TensorRankB19.PartRank4Le p n
        (M04Frontier.Order4TensorRankB19.balanced22Tensor n) 1 ∧
      M04Frontier.Order4TensorRankB19.SliceRank4Le p n
        (M04Frontier.Order4TensorRankB19.balanced22Tensor n) n ∧
      (∀ r < n, ¬ M04Frontier.Order4TensorRankB19.SliceRank4Le p n
        (M04Frontier.Order4TensorRankB19.balanced22Tensor n) r) :=
  order4_prank_eq_one_srank_eq_n

theorem challenge_p_ap_free_f2_exact_all_primes :
    ∀ {p : Nat}, M04Frontier.Order4TensorRankB19.PrimeMod p →
      M04Frontier.JamisonBrouwerSchrijver.IsPAPFreeFp p 2
        (M04Frontier.JamisonBrouwerSchrijver.gridWitness2 p) ∧
      (M04Frontier.JamisonBrouwerSchrijver.listPoints2 p
        (M04Frontier.JamisonBrouwerSchrijver.gridWitness2 p)).length = (p - 1) * (p - 1) ∧
      ∀ inA : (Fin 2 → Nat) → Bool,
        M04Frontier.JamisonBrouwerSchrijver.IsPAPFreeFp p 2 inA →
        (M04Frontier.JamisonBrouwerSchrijver.listPoints2 p inA).length ≤ (p - 1) * (p - 1) :=
  @p_ap_free_f2_exact_all_primes

theorem challenge_all_k_ge_4_square_block_double_sub :
    ∀ (k : Nat), 4 ≤ k →
      ∀ (inA : Nat → Bool),
        M04Frontier.UniversalGapSlack.IsKApFreeOn k (k * k) inA →
        M04Frontier.UniversalGapSlack.countOn (k * k) inA + k + 2 ≤ k * k :=
  all_k_ge_4_square_block_double_sub

theorem challenge_all_k_unbounded_sqrt_two_scale :
    ∀ (k e N : Nat), 10 * e * e + 11 * e + 9 ≤ 3 * k →
      ∀ (inA : Nat → Bool),
        M04Frontier.UniversalGapSlack.IsKApFreeOn k N inA →
        M04Frontier.UniversalGapSlack.countOn N inA + N / k + (e + 1) * (N / (k * k)) ≤ N :=
  all_k_unbounded_sqrt_two_scale

end M04Solution
