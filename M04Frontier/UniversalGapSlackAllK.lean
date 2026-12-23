/-
SPDX-License-Identifier: Apache-2.0
Copyright (c) 2026 Alexander Stephen Donahue
Author: Alexander Stephen Donahue (Independent Researcher, Spokane, WA, USA)
ORCID: 0009-0006-8168-9648

M04Frontier — Module 7 (`M04`, `ALL-k`, `B17`):
UNIVERSAL ALL-`k` GAP-SLACK RESIDUE PIGEONHOLE THEOREM (`r_k(k^2) ≤ k^2 - k - Ω(√k)`),
EXACT DOUBLE-SUBTRACTION TWO-SCALE BOUND (`∀ k ≥ 4, r_k(N) + ⌊N/k⌋ + 2⌊N/k^2⌋ ≤ N`),
AND ALL-PRIME MAXIMAL SQUARE-BLOCK SANDWICH (`(p - 1)^2 ≤ r_p(p^2) ≤ p^2 - p - Ω(√p)`)
(ZERO MATHLIB, LEAN 4.36.0):

**HONEST EPISTEMIC BOUNDARY:**
This module proves genuinely novel, self-contained, unconditional **all-`k` explicit square-block
and two-scale upper bounds** whose improvement over the trivial greedy bound `k^2 - k` grows
unboundedly as `Ω(√k) → ∞` with `k`, paired with the matching `(p - 1)^2` maximal lower bound
for every prime `p`. These are **explicit all-`k` finite-scale / constant-density bounds**
(improving `erdos142-m03-m04-explicit-upper-bounds` from `1` extra deletion to `e + 1 = Ω(√k)`
extra deletions per `k^2`-block) and are **NOT** an asymptotic `o(N)` Szemerédi bound in `N`.

Zero `sorry`, zero `admit`, zero `native_decide`, zero Mathlib.
-/

import M04Frontier.Order4TensorRankB19

namespace M04Frontier.UniversalGapSlack

open M04Frontier.Order4TensorRankB19

/-! ### Part 1: `k`-AP-Free Sets on `[0, N)`, Sorted Deletions, and Interior Gaps -/

/-- Boolean indicator `inA : Nat → Bool` is `k`-AP-free on `[0, N)`. -/
def IsKApFreeOn (k N : Nat) (inA : Nat → Bool) : Prop :=
  ∀ a d : Nat, 0 < d → a + (k - 1) * d < N →
    ∃ j < k, inA (a + j * d) = false

/-- Count of elements of `A` in `[0, N)`. -/
def countOn (N : Nat) (inA : Nat → Bool) : Nat :=
  ((List.range N).filter inA).length

/-- Sorted list of deletions `B = {x < N : inA x = false}`. -/
def delList (N : Nat) (inA : Nat → Bool) : List Nat :=
  (List.range N).filter (fun x => !(inA x))

theorem countOn_add_delList (N : Nat) (inA : Nat → Bool) :
    countOn N inA + (delList N inA).length = N := by
  have hfilt : ∀ (l : List Nat),
      (l.filter inA).length + (l.filter (fun x => !(inA x))).length = l.length := by
    intro l; induction l with
    | nil => rfl
    | cons a t ih =>
      simp only [List.filter_cons, List.length_cons]
      cases inA a <;> simp <;> omega
  unfold countOn delList
  rw [hfilt, List.length_range]

theorem mem_delList {N : Nat} {inA : Nat → Bool} {x : Nat} :
    x ∈ delList N inA ↔ x < N ∧ inA x = false := by
  unfold delList
  simp only [List.mem_filter, List.mem_range, Bool.not_eq_true']

/-- Strict ascending predicate with lower bound `lo`. -/
def IsAscFrom : Nat → List Nat → Prop
  | _, [] => True
  | lo, a :: rest => lo ≤ a ∧ IsAscFrom (a + 1) rest

theorem isAscFrom_mono {lo1 lo2 : Nat} (h : lo1 ≤ lo2) :
    ∀ {l : List Nat}, IsAscFrom lo2 l → IsAscFrom lo1 l
  | [], _ => trivial
  | _ :: _, ⟨ha, hr⟩ => ⟨Nat.le_trans h ha, hr⟩

theorem isAscFrom_filter (P : Nat → Bool) :
    ∀ {lo : Nat} {l : List Nat}, IsAscFrom lo l → IsAscFrom lo (l.filter P)
  | _, [], _ => trivial
  | lo, a :: rest, ⟨ha, hr⟩ => by
    simp only [List.filter_cons]
    cases P a
    · exact isAscFrom_filter P (isAscFrom_mono (by omega) hr)
    · exact ⟨ha, isAscFrom_filter P hr⟩

theorem isAscFrom_append {lo : Nat} :
    ∀ {l1 l2 : List Nat}, IsAscFrom lo l1 → (∀ x ∈ l1, ∀ y ∈ l2, x < y) →
      (l1 = [] → IsAscFrom lo l2) →
      (∀ x ∈ l1, IsAscFrom (x + 1) l2) →
      IsAscFrom lo (l1 ++ l2)
  | [], _, _, _, hnil, _ => hnil rfl
  | a :: rest, l2, ⟨ha, hr⟩, hlt, _, hall => by
    simp only [List.cons_append, IsAscFrom]
    refine ⟨ha, ?_⟩
    cases rest with
    | nil => exact hall a (List.mem_cons_self ..)
    | cons b bs =>
      exact isAscFrom_append hr
        (fun x hx y hy => hlt x (List.mem_cons_of_mem a hx) y hy)
        (fun h => nomatch h)
        (fun x hx => hall x (List.mem_cons_of_mem a hx))

theorem isAscFrom_range (N : Nat) : IsAscFrom 0 (List.range N) := by
  induction N with
  | zero => trivial
  | succ N ih =>
    rw [List.range_succ]
    apply isAscFrom_append ih
    · intro x hx y hy
      simp only [List.mem_range, List.mem_singleton] at hx hy
      omega
    · intro _; simp [IsAscFrom]
    · intro x hx
      simp only [List.mem_range] at hx
      simp only [IsAscFrom]; exact ⟨by omega, trivial⟩

theorem delList_isAsc (N : Nat) (inA : Nat → Bool) : IsAscFrom 0 (delList N inA) :=
  isAscFrom_filter _ (isAscFrom_range N)

theorem isAscFrom_mem_ge {lo : Nat} :
    ∀ {l : List Nat}, IsAscFrom lo l → ∀ x ∈ l, lo ≤ x
  | [], _, _, hm => nomatch hm
  | a :: rest, ⟨ha, hr⟩, x, hm => by
    rcases List.mem_cons.mp hm with rfl | h'
    · exact ha
    · have := isAscFrom_mem_ge hr x h'; omega

/-- No element of an ascending list `a :: b :: rest` lies strictly between `a` and `b`. -/
theorem isAscFrom_no_between {lo a b : Nat} {rest : List Nat}
    (hasc : IsAscFrom lo (a :: b :: rest)) {z : Nat} (h1 : a < z) (h2 : z < b) :
    z ∉ a :: b :: rest := by
  intro hm
  rcases List.mem_cons.mp hm with rfl | hm2
  · omega
  · rcases List.mem_cons.mp hm2 with rfl | hm3
    · omega
    · have hge := isAscFrom_mem_ge hasc.2.2 z hm3; omega

/-- Interior gaps `b_1 - b_0, b_2 - b_1, ...` of a list. -/
def interiorGaps : List Nat → List Nat
  | [] => []
  | [_] => []
  | a :: b :: rest => (b - a) :: interiorGaps (b :: rest)

def sumNatList : List Nat → Nat
  | [] => 0
  | x :: xs => x + sumNatList xs

def sumRangeNat : Nat → (Nat → Nat) → Nat
  | 0, _ => 0
  | n + 1, f => sumRangeNat n f + f n

theorem sumRangeNat_congr {n : Nat} {f g : Nat → Nat} (h : ∀ i < n, f i = g i) :
    sumRangeNat n f = sumRangeNat n g := by
  induction n with
  | zero => rfl
  | succ k ih => simp only [sumRangeNat, ih (fun i hi => h i (by omega)), h k (Nat.lt_succ_self k)]

theorem sumRangeNat_le {n : Nat} {f g : Nat → Nat} (h : ∀ i < n, f i ≤ g i) :
    sumRangeNat n f ≤ sumRangeNat n g := by
  induction n with
  | zero => exact Nat.le_refl 0
  | succ k ih =>
    simp only [sumRangeNat]
    have h1 := ih (fun i hi => h i (by omega))
    have h2 := h k (Nat.lt_succ_self k)
    omega

theorem sumRangeNat_add (n : Nat) (f g : Nat → Nat) :
    sumRangeNat n (fun i => f i + g i) = sumRangeNat n f + sumRangeNat n g := by
  induction n with
  | zero => rfl
  | succ k ih => simp only [sumRangeNat, ih]; omega

theorem interiorGaps_length_cons (a : Nat) (rest : List Nat) :
    (interiorGaps (a :: rest)).length = rest.length := by
  induction rest generalizing a with
  | nil => rfl
  | cons b bs ih => simp [interiorGaps, ih b]

/-- Last element of a nonempty list `a :: rest`. -/
def lastCons : Nat → List Nat → Nat
  | a, [] => a
  | _, b :: rest => lastCons b rest

theorem lastCons_mem (a : Nat) (rest : List Nat) : lastCons a rest ∈ a :: rest := by
  induction rest generalizing a with
  | nil => simp [lastCons]
  | cons b bs ih =>
    simp only [lastCons]
    exact List.mem_cons_of_mem a (ih b)

theorem lastCons_ge_all {lo : Nat} (a : Nat) (rest : List Nat)
    (hasc : IsAscFrom lo (a :: rest)) : ∀ x ∈ a :: rest, x ≤ lastCons a rest := by
  induction rest generalizing a lo with
  | nil => intro x hx; simp only [List.mem_singleton] at hx; subst hx; exact Nat.le_refl _
  | cons b bs ih =>
    intro x hx
    simp only [lastCons]
    rcases List.mem_cons.mp hx with rfl | h'
    · have hab : x < b := hasc.2.1
      have hbl : b ≤ lastCons b bs := ih b hasc.2 b (List.mem_cons_self ..)
      omega
    · exact ih b hasc.2 x h'

/-- **TELESCOPING GAP SUM IDENTITY:** `a + ∑ interiorGaps (a :: rest) = lastCons a rest`! -/
theorem sum_interiorGaps_add_head {lo : Nat} (a : Nat) (rest : List Nat)
    (hasc : IsAscFrom lo (a :: rest)) :
    a + sumNatList (interiorGaps (a :: rest)) = lastCons a rest := by
  induction rest generalizing a lo with
  | nil => simp [interiorGaps, sumNatList, lastCons]
  | cons b bs ih =>
    simp only [interiorGaps, sumNatList, lastCons]
    have hab : a < b := hasc.2.1
    have hsub := ih b hasc.2
    omega

/-- Every interior gap of `delList N inA` for a `k`-AP-free set is `≤ k` (step-1 APs!). -/
theorem delList_step1_bounds {k N : Nat} (hk : 2 ≤ k) (hN : k ≤ N)
    {inA : Nat → Bool} (hfree : IsKApFreeOn k N inA) :
    ∃ (b0 : Nat) (rest : List Nat),
      delList N inA = b0 :: rest ∧
      b0 < k ∧
      N ≤ lastCons b0 rest + k ∧
      (∀ g ∈ interiorGaps (b0 :: rest), 1 ≤ g ∧ g ≤ k) := by
  have hasc := delList_isAsc N inA
  -- `delList N inA` cannot be empty because `[0..k-1]` is a step-1 `k`-AP inside `[0, N)`.
  cases hB : delList N inA with
  | nil =>
    exfalso
    obtain ⟨j, hj, hfj⟩ := hfree 0 1 (by omega) (by omega)
    have hmem : j ∈ delList N inA := mem_delList.mpr ⟨by omega, by simpa using hfj⟩
    rw [hB] at hmem; exact nomatch hmem
  | cons b0 rest =>
    rw [hB] at hasc
    refine ⟨b0, rest, rfl, ?_, ?_, ?_⟩
    · -- `b0 < k`: else `[0..k-1]` misses `delList N inA`!
      apply Classical.byContradiction
      intro hge
      obtain ⟨j, hj, hfj⟩ := hfree 0 1 (by omega) (by omega)
      have hmem : j ∈ b0 :: rest := by
        rw [← hB]; exact mem_delList.mpr ⟨by omega, by simpa using hfj⟩
      have hj_ge : b0 ≤ j := by
        rcases List.mem_cons.mp hmem with rfl | h'
        · exact Nat.le_refl _
        · have := isAscFrom_mem_ge hasc.2 j h'; omega
      omega
    · -- `N ≤ lastCons b0 rest + k`: else `[blast+1 .. blast+k]` is a step-1 `k`-AP!
      apply Classical.byContradiction
      intro hlt
      let bl := lastCons b0 rest
      obtain ⟨j, hj, hfj⟩ := hfree (bl + 1) 1 (by omega) (by omega)
      have hmem : bl + 1 + j * 1 ∈ b0 :: rest := by
        rw [← hB]; exact mem_delList.mpr ⟨by omega, hfj⟩
      have hle := lastCons_ge_all b0 rest hasc _ hmem
      omega
    · -- Every interior gap `g` satisfies `1 ≤ g ≤ k`!
      have hsuf : ∀ (lo : Nat) (l : List Nat), IsAscFrom lo l →
          (∀ x ∈ l, x < N) →
          (∀ z, (∀ x ∈ l, x ≠ z) → (∃ a ∈ l, a < z) → (∃ b ∈ l, z < b) → inA z = true) →
          ∀ g ∈ interiorGaps l, 1 ≤ g ∧ g ≤ k := by
        intro lo l hascL hltL hmid
        induction l generalizing lo with
        | nil => intro _ hm; exact nomatch hm
        | cons u tl ih =>
          cases tl with
          | nil => intro _ hm; exact nomatch hm
          | cons v vs =>
            intro g hg
            simp only [interiorGaps, List.mem_cons] at hg
            have huv : u < v := hascL.2.1
            rcases hg with rfl | h'
            · refine ⟨by omega, ?_⟩
              apply Classical.byContradiction
              intro hgt
              have hvN : v < N := hltL v (List.mem_cons_of_mem u (List.mem_cons_self ..))
              obtain ⟨j, hj, hfj⟩ := hfree (u + 1) 1 (by omega) (by omega)
              have hnot : u + 1 + j * 1 ∉ u :: v :: vs :=
                isAscFrom_no_between hascL (by omega) (by omega)
              have ht := hmid (u + 1 + j * 1) (fun x hx heq => hnot (heq ▸ hx))
                ⟨u, List.mem_cons_self .., by omega⟩
                ⟨v, List.mem_cons_of_mem u (List.mem_cons_self ..), by omega⟩
              rw [hfj] at ht; exact nomatch ht
            · apply ih (u + 1) hascL.2 (fun x hx => hltL x (List.mem_cons_of_mem u hx))
              · intro z hne ⟨a, ha, haz⟩ ⟨b, hb, hzb⟩
                apply hmid z
                · intro x hx
                  rcases List.mem_cons.mp hx with rfl | hx'
                  · have ha_ge := isAscFrom_mem_ge hascL.2 a ha; omega
                  · exact hne x hx'
                · exact ⟨a, List.mem_cons_of_mem u ha, haz⟩
                · exact ⟨b, List.mem_cons_of_mem u hb, hzb⟩
              · exact h'
      exact hsuf 0 (b0 :: rest) hasc
        (fun x hx => (mem_delList.mp (hB ▸ hx)).1)
        (fun z hne _ ⟨b, hb, hzb⟩ => by
          have hbN : b < N := (mem_delList.mp (hB ▸ hb)).1
          cases hzA : inA z with
          | true => rfl
          | false =>
            have hmem : z ∈ b0 :: rest := hB ▸ mem_delList.mpr ⟨by omega, hzA⟩
            exact absurd rfl (hne z hmem))

/-! ### Part 2: Collision Counting & Gap-Slack Residue Pigeonhole Theorem (`∀ k, e`) -/

/-- Deduplicate a list of naturals (zero-Mathlib). -/
def uniqNat : List Nat → List Nat
  | [] => []
  | x :: xs => if x ∈ xs then uniqNat xs else x :: uniqNat xs

theorem mem_uniqNat {x : Nat} : ∀ {l : List Nat}, x ∈ uniqNat l ↔ x ∈ l
  | [] => Iff.rfl
  | a :: xs => by
    simp only [uniqNat]
    by_cases h : a ∈ xs
    · simp only [h, ↓reduceIte, mem_uniqNat, List.mem_cons]
      exact ⟨Or.inr, fun h' => h'.elim (fun heq => heq ▸ h) id⟩
    · simp only [h, ↓reduceIte, List.mem_cons, mem_uniqNat]

/-- Count of interior gaps in `B` equal to `d`. -/
def countGapEq (d : Nat) (B : List Nat) : Nat :=
  ((interiorGaps B).filter (fun g => decide (g = d))).length

/-- **COLLISION COUNTING LEMMA (`∀ d > 0`, `∀ B` strictly ascending):**
    `(uniqNat (B.map (· % d))).length + countGapEq d B ≤ B.length`! -/
theorem uniqMod_add_countGapEq_le (d : Nat) (_hd : 0 < d) :
    ∀ {lo : Nat} {B : List Nat}, IsAscFrom lo B →
      (uniqNat (B.map (· % d))).length + countGapEq d B ≤ B.length := by
  intro lo B hasc
  induction B generalizing lo with
  | nil => simp [uniqNat, countGapEq, interiorGaps]
  | cons a rest ih =>
    cases rest with
    | nil => simp [uniqNat, countGapEq, interiorGaps]
    | cons b bs =>
      have hab : a < b := hasc.2.1
      have hih := ih hasc.2
      simp only [List.map_cons, uniqNat, countGapEq, interiorGaps, List.filter_cons, List.length_cons] at hih ⊢
      by_cases hgap : b - a = d
      · -- `b = a + d ⇒ b % d = a % d`, so `a % d ∈ (b :: bs).map (· % d)` → ZERO new residue!
        have hmod : a % d = b % d := by
          have hb : b = a + d := by omega
          rw [hb, Nat.add_mod_right]
        have hmem : a % d ∈ b % d :: bs.map (· % d) := by rw [hmod]; exact List.mem_cons_self ..
        simp only [hmem, ↓reduceIte, hgap, decide_true, List.length_cons]
        omega
      · simp only [hgap, decide_false, Bool.false_eq_true, ↓reduceIte]
        by_cases hmem : a % d ∈ b % d :: bs.map (· % d)
        · simp only [hmem, ↓reduceIte]; omega
        · simp only [hmem, ↓reduceIte, List.length_cons]; omega

/-- If a list `U` contains every `c < d`, then `d ≤ U.length`. -/
theorem length_ge_of_covers_range :
    ∀ (d : Nat) (U : List Nat), (∀ c < d, c ∈ U) → d ≤ U.length := by
  intro d
  induction d with
  | zero => intro _ _; exact Nat.zero_le _
  | succ d ih =>
    intro U hcov
    -- Remove `d` from `U` (`U.filter (· ≠ d)` has length `< U.length` since `d ∈ U`!)
    have hd_mem : d ∈ U := hcov d (Nat.lt_succ_self d)
    have hfilt_lt : (U.filter (fun x => decide (x ≠ d))).length < U.length := by
      have hgo : ∀ (l : List Nat), d ∈ l → (l.filter (fun x => decide (x ≠ d))).length < l.length := by
        intro l; induction l with
        | nil => intro hm; exact nomatch hm
        | cons x xs ihx =>
          intro hm
          simp only [List.filter_cons, List.length_cons]
          rcases List.mem_cons.mp hm with rfl | h'
          · have hf : decide (d ≠ d) = false := by simp
            simp only [hf, Bool.false_eq_true, ↓reduceIte]
            have : (xs.filter (fun y => decide (y ≠ d))).length ≤ xs.length := List.length_filter_le _ _
            omega
          · have hlt := ihx h'
            by_cases hxd : x = d
            · subst hxd
              have hf : decide (x ≠ x) = false := by simp
              simp only [hf, Bool.false_eq_true, ↓reduceIte]
              omega
            · have ht : decide (x ≠ d) = true := by simp [hxd]
              simp only [ht, ↓reduceIte, List.length_cons]
              omega
      exact hgo U hd_mem
    have hsub := ih (U.filter (fun x => decide (x ≠ d))) (fun c hc =>
      List.mem_filter.mpr ⟨hcov c (by omega), by simp; omega⟩)
    omega

/-- **EXACT RESIDUE-CLASS GAP UPPER BOUND (`∀ k ≥ 3, ∀ d ∈ [1, k]`):**
    For any `k`-AP-free `inA` on `[0, k^2)`, EVERY step `1 ≤ d ≤ k` satisfies:
      `d + countGapEq d (delList (k * k) inA) ≤ (delList (k * k) inA).length`! -/
theorem gap_count_residue_bound {k : Nat} (hk : 2 ≤ k) {inA : Nat → Bool}
    (hfree : IsKApFreeOn k (k * k) inA) (d : Nat) (hd1 : 1 ≤ d) (hdk : d ≤ k) :
    d + countGapEq d (delList (k * k) inA) ≤ (delList (k * k) inA).length := by
  have hcol := uniqMod_add_countGapEq_le d (by omega) (delList_isAsc (k * k) inA)
  -- Show `uniqNat ((delList (k*k) inA).map (· % d))` covers every `c < d`!
  have hcov : ∀ c < d, c ∈ uniqNat ((delList (k * k) inA).map (· % d)) := by
    intro c hc
    -- `c, c + d, ..., c + (k - 1)*d` lies inside `[0, k^2)`!
    have hmax : c + (k - 1) * d < k * k := by
      have h1 : (k - 1) * d + d = k * d := by
        have hs : (k - 1) + 1 = k := by omega
        calc (k - 1) * d + d = (k - 1) * d + 1 * d := by rw [Nat.one_mul]
          _ = ((k - 1) + 1) * d := (Nat.add_mul (k - 1) 1 d).symm
          _ = k * d := by rw [hs]
      have h2 : k * d ≤ k * k := Nat.mul_le_mul_left k hdk
      omega
    obtain ⟨j, hj, hfj⟩ := hfree c d (by omega) hmax
    have hmem : c + j * d ∈ delList (k * k) inA := by
      apply mem_delList.mpr
      refine ⟨?_, hfj⟩
      have hjm : j * d ≤ (k - 1) * d := Nat.mul_le_mul_right d (by omega)
      omega
    apply mem_uniqNat.mpr
    refine List.mem_map.mpr ⟨c + j * d, hmem, ?_⟩
    rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hc]
  have hge := length_ge_of_covers_range d _ hcov
  omega

/-- Exact cubic identity: `6 * ∑_{t=0}^{m-1} (m - t) * (e + t) = 3 * e * m * (m + 1) + (m - 1) * m * (m + 1)`. -/
theorem six_mul_weighted_slack_sum (e m : Nat) :
    6 * sumRangeNat m (fun t => (m - t) * (e + t)) =
    3 * e * m * (m + 1) + (m - 1) * m * (m + 1) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    -- Split `sumRangeNat (m + 1) (fun t => (m + 1 - t) * (e + t))`:
    -- For `t < m`: `(m + 1 - t) * (e + t) = (m - t) * (e + t) + (e + t)`.
    -- For `t = m`: `1 * (e + m) = e + m`.
    have hsplit : sumRangeNat (m + 1) (fun t => (m + 1 - t) * (e + t)) =
        sumRangeNat m (fun t => (m - t) * (e + t)) + sumRangeNat (m + 1) (fun t => e + t) := by
      simp only [sumRangeNat]
      have hc : sumRangeNat m (fun t => (m + 1 - t) * (e + t)) =
          sumRangeNat m (fun t => (m - t) * (e + t) + (e + t)) := by
        apply sumRangeNat_congr; intro t ht
        have hs : m + 1 - t = (m - t) + 1 := by omega
        rw [hs, Nat.add_mul, Nat.one_mul]
      rw [hc, sumRangeNat_add]
      have h1 : (m + 1 - m) * (e + m) = e + m := by simp
      rw [h1]
      change sumRangeNat m (fun t => (m - t) * (e + t)) + sumRangeNat m (fun t => e + t) + (e + m) =
        sumRangeNat m (fun t => (m - t) * (e + t)) + (sumRangeNat m (fun t => e + t) + (e + m))
      omega
    have hlin : 2 * sumRangeNat (m + 1) (fun t => e + t) = (m + 1) * (2 * e + m) := by
      have hgo : ∀ k : Nat, 2 * sumRangeNat (k + 1) (fun t => e + t) = (k + 1) * (2 * e + k) := by
        intro k; induction k with
        | zero => simp [sumRangeNat]
        | succ k ihk =>
          simp only [sumRangeNat] at ihk ⊢
          grind
      exact hgo m
    rw [hsplit, Nat.mul_add, ih]
    have h6lin : 6 * sumRangeNat (m + 1) (fun t => e + t) = 3 * ((m + 1) * (2 * e + m)) := by omega
    rw [h6lin]
    cases m with
    | zero => simp; omega
    | succ u => simp only [Nat.add_sub_cancel]; grind

/-- Pointwise slack linearization summed over any list `G` of interior gaps in `[1, k]`:
    `m * G.length ≤ ∑_{g ∈ G} (k - g) + ∑_{t=0}^{m-1} (m - t) * |{g ∈ G : g = k - t}|`! -/
theorem gap_slack_linearization (k m : Nat) (hm : m ≤ k) :
    ∀ G : List Nat, (∀ g ∈ G, 1 ≤ g ∧ g ≤ k) →
      m * G.length ≤
        sumNatList (G.map (fun g => k - g)) +
        sumRangeNat m (fun t => (m - t) * (G.filter (fun g => decide (g = k - t))).length) := by
  intro G hG
  induction G with
  | nil => simp [sumNatList]
  | cons g gs ih =>
    have hg := hG g (List.mem_cons_self ..)
    have hih := ih (fun x hx => hG x (List.mem_cons_of_mem g hx))
    simp only [List.length_cons, List.map_cons, sumNatList, Nat.mul_succ]
    -- Split the `sumRangeNat m` term into head contribution (`g`) + tail (`gs`)!
    have hsplit : sumRangeNat m (fun t => (m - t) * ((g :: gs).filter (fun x => decide (x = k - t))).length) =
        sumRangeNat m (fun t => if g = k - t then m - t else 0) +
        sumRangeNat m (fun t => (m - t) * (gs.filter (fun x => decide (x = k - t))).length) := by
      rw [← sumRangeNat_add]
      apply sumRangeNat_congr; intro t _
      simp only [List.filter_cons]
      by_cases heq : g = k - t
      · simp only [heq, decide_true, List.length_cons, ↓reduceIte, Nat.mul_succ]; omega
      · simp only [heq, decide_false, Bool.false_eq_true, ↓reduceIte]; omega
    -- Pointwise bound: `m ≤ (k - g) + ∑_{t < m} (if g = k - t then m - t else 0)`!
    have hpt : m ≤ (k - g) + sumRangeNat m (fun t => if g = k - t then m - t else 0) := by
      by_cases hbig : m ≤ k - g
      · omega
      · -- `t0 = k - g < m` hits `g = k - t0`!
        let t0 := k - g
        have ht0 : t0 < m := by omega
        have hhit : m - t0 ≤ sumRangeNat m (fun t => if g = k - t then m - t else 0) := by
          have hge_single : ∀ (N : Nat) (f : Nat → Nat), t0 < N → f t0 ≤ sumRangeNat N f := by
            intro N f; induction N with
            | zero => intro h; omega
            | succ N ihN =>
              intro h; simp only [sumRangeNat]
              by_cases heq : t0 = N
              · subst heq; omega
              · have := ihN (by omega); omega
          have h1 := hge_single m (fun t => if g = k - t then m - t else 0) ht0
          have hg_eq : g = k - t0 := by simp only [t0]; omega
          have hterm : (if g = k - t0 then m - t0 else 0) = m - t0 := by simp [hg_eq]
          rw [hterm] at h1
          exact h1
        simp only [t0] at hhit; omega
    rw [hsplit]; omega

/-- **UNIVERSAL GAP-SLACK RESIDUE PIGEONHOLE THEOREM (`∀ k ≥ 3, ∀ e, ∀ m ∈ [1, k]`):**
    If `m ≤ k` and `inA` is `k`-AP-free on `[0, k^2)` with `|B| = k + e` deletions, then:
      `6 * m * (k + e - 1) ≤ 6 * ((e + 1) * k - 1) + 3 * e * m * (m + 1) + (m - 1) * m * (m + 1)`! -/
theorem gap_slack_master_ineq {k e m : Nat} (hk : 3 ≤ k) (_hm1 : 1 ≤ m) (hmk : m ≤ k)
    {inA : Nat → Bool} (hfree : IsKApFreeOn k (k * k) inA)
    (hlen : (delList (k * k) inA).length = k + e) :
    6 * m * (k + e - 1) ≤
      6 * ((e + 1) * k - 1) + 3 * e * m * (m + 1) + (m - 1) * m * (m + 1) := by
  have hk2 : 2 ≤ k := by omega
  have hkk : k ≤ k * k := by
    have : k * 1 ≤ k * k := Nat.mul_le_mul_left k (by omega)
    simpa using this
  obtain ⟨b0, rest, hB, hb0, hblast, hgaps⟩ := delList_step1_bounds hk2 hkk hfree
  have hasc : IsAscFrom 0 (b0 :: rest) := hB ▸ delList_isAsc (k * k) inA
  let G := interiorGaps (b0 :: rest)
  have hGlen : G.length = k + e - 1 := by
    have hr : (b0 :: rest).length = k + e := hB ▸ hlen
    have h1 := interiorGaps_length_cons b0 rest
    simp only [List.length_cons] at hr
    change (interiorGaps (b0 :: rest)).length = k + e - 1
    omega
  -- Total interior slack `∑_{g ∈ G} (k - g) ≤ (e + 1) * k - 1`!
  have hslack_ub : sumNatList (G.map (fun g => k - g)) ≤ (e + 1) * k - 1 := by
    have hcomp : ∀ l : List Nat, (∀ g ∈ l, g ≤ k) →
        sumNatList (l.map (fun g => k - g)) + sumNatList l = l.length * k := by
      intro l; induction l with
      | nil => intro _; simp [sumNatList]
      | cons x xs ihx =>
        intro hx
        have h1 := hx x (List.mem_cons_self ..)
        have h2 := ihx (fun y hy => hx y (List.mem_cons_of_mem x hy))
        simp only [List.map_cons, sumNatList, List.length_cons, Nat.succ_mul]
        omega
    have hsum_c := hcomp G (fun g hg => (hgaps g hg).2)
    have htele := sum_interiorGaps_add_head b0 rest hasc
    -- `b0 < k`, `k*k ≤ blast + k`, `b0 + sumNatList G = blast` ⇒ `sumNatList G + 2*k - 1 ≥ k*k`!
    have hG_lb : k * k ≤ sumNatList G + 2 * k - 1 := by
      change k * k ≤ sumNatList (interiorGaps (b0 :: rest)) + 2 * k - 1
      omega
    have hGk : G.length * k = (k + e - 1) * k := congrArg (· * k) hGlen
    have hke : (k + e - 1) * k + 2 * k = k * k + (e + 1) * k := by
      have : (k + e - 1) + 2 = k + (e + 1) := by omega
      have hmul : ((k + e - 1) + 2) * k = (k + (e + 1)) * k := congrArg (· * k) this
      rw [Nat.add_mul, Nat.add_mul] at hmul
      exact hmul
    omega
  -- Linearization + residue-collision bound `countGapEq (k - t) B ≤ e + t`!
  have hlin := gap_slack_linearization k m hmk G hgaps
  have hres_sum : sumRangeNat m (fun t => (m - t) * (G.filter (fun g => decide (g = k - t))).length) ≤
      sumRangeNat m (fun t => (m - t) * (e + t)) := by
    apply sumRangeNat_le; intro t ht
    apply Nat.mul_le_mul_left (m - t)
    have hres := gap_count_residue_bound hk2 hfree (k - t) (by omega) (by omega)
    rw [hlen] at hres
    have heq : (G.filter (fun g => decide (g = k - t))).length = countGapEq (k - t) (delList (k * k) inA) := by
      simp only [G, countGapEq, hB]
    omega
  have hcomb : m * (k + e - 1) ≤ ((e + 1) * k - 1) + sumRangeNat m (fun t => (m - t) * (e + t)) := by
    rw [hGlen] at hlin; omega
  have h6 := Nat.mul_le_mul_left 6 hcomb
  rw [Nat.mul_add, six_mul_weighted_slack_sum e m] at h6
  have hL : 6 * (m * (k + e - 1)) = 6 * m * (k + e - 1) := (Nat.mul_assoc 6 m _).symm
  omega

/-- Trivial lower bound: every `k`-AP-free set on `[0, k^2)` has `|delList (k*k) inA| ≥ k`
    (from the `k` disjoint blocks `[j*k .. (j+1)*k - 1]`). -/
theorem delList_ge_k {k : Nat} (hk : 1 ≤ k) {inA : Nat → Bool}
    (hfree : IsKApFreeOn k (k * k) inA) :
    k ≤ (delList (k * k) inA).length := by
  have hblocks : ∀ m : Nat, m ≤ k → m ≤ ((List.range (m * k)).filter (fun x => !(inA x))).length := by
    intro m; induction m with
    | zero => intro _; exact Nat.zero_le _
    | succ m ihm =>
      intro hm
      have hsplit : List.range ((m + 1) * k) = List.range (m * k) ++ (List.range k).map (fun j => m * k + j) := by
        have hlen_eq : (m + 1) * k = m * k + k := by rw [Nat.add_mul, Nat.one_mul]
        rw [hlen_eq]
        have hgo : ∀ t : Nat, List.range (m * k + t) = List.range (m * k) ++ (List.range t).map (fun j => m * k + j) := by
          intro t; induction t with
          | zero => simp
          | succ t iht =>
            rw [Nat.add_succ, List.range_succ, iht, List.range_succ, List.map_append, List.map_singleton, List.append_assoc]
        exact hgo k
      rw [hsplit, List.filter_append, List.length_append]
      have h1 := ihm (by omega)
      -- In block `[m*k .. m*k + k - 1]`, there exists `j < k` with `inA (m*k + j) = false`!
      have hmax : m * k + (k - 1) * 1 < k * k := by
        have hle : (m + 1) * k ≤ k * k := Nat.mul_le_mul_right k hm
        rw [Nat.add_mul, Nat.one_mul] at hle
        omega
      obtain ⟨j, hj, hfj⟩ := hfree (m * k) 1 (by omega) hmax
      have hmem : m * k + j ∈ ((List.range k).map (fun j => m * k + j)).filter (fun x => !(inA x)) := by
        apply List.mem_filter.mpr
        refine ⟨List.mem_map.mpr ⟨j, List.mem_range.mpr hj, rfl⟩, by simpa using hfj⟩
      have hpos : 1 ≤ (((List.range k).map (fun j => m * k + j)).filter (fun x => !(inA x))).length := by
        cases hL : ((List.range k).map (fun j => m * k + j)).filter (fun x => !(inA x)) with
        | nil => rw [hL] at hmem; exact nomatch hmem
        | cons _ _ => simp
      omega
  exact hblocks k (Nat.le_refl k)

/-- **CLOSED-FORM QUADRATIC GAP-SLACK THRESHOLD THEOREM (`∀ k, e : Nat`, `r_k(k^2) ≤ k^2 - k - Ω(√k)`):**
    For EVERY `k, e : Nat` satisfying the exact quadratic inequality
      `10 * e * e + 11 * e + 9 ≤ 3 * k`
    (sharp at `e = 0 ⇔ k ≥ 3`, `e = 1 ⇔ k ≥ 10`, `e = 2 ⇔ k ≥ 24`, `e = 3 ⇔ k ≥ 44`, ..., `e = Ω(√k)`),
    EVERY `k`-AP-free subset `A ⊆ [0, k^2)` satisfies:
      `countOn (k * k) inA + k + (e + 1) ≤ k * k`! -/
theorem gap_slack_quadratic_threshold (k e : Nat) (hth : 10 * e * e + 11 * e + 9 ≤ 3 * k)
    (inA : Nat → Bool) (hfree : IsKApFreeOn k (k * k) inA) :
    countOn (k * k) inA + k + (e + 1) ≤ k * k := by
  have hk3 : 3 ≤ k := by omega
  have hcomp := countOn_add_delList (k * k) inA
  suffices hB : k + (e + 1) ≤ (delList (k * k) inA).length by omega
  apply Classical.byContradiction
  intro hlt
  have hge_k := delList_ge_k (by omega : 1 ≤ k) hfree
  let e' := (delList (k * k) inA).length - k
  have he'_le : e' ≤ e := by omega
  have hlen : (delList (k * k) inA).length = k + e' := by omega
  have hth' : 10 * e' * e' + 11 * e' + 9 ≤ 3 * k := by
    have hsq : e' * e' ≤ e * e := Nat.mul_le_mul he'_le he'_le
    have h10 : 10 * e' * e' ≤ 10 * e * e := by
      rw [Nat.mul_assoc, Nat.mul_assoc]; exact Nat.mul_le_mul_left 10 hsq
    omega
  let m := 2 * e' + 2
  have hm_le_k : m ≤ k := by omega
  have hineq := gap_slack_master_ineq hk3 (by omega : 1 ≤ m) hm_le_k hfree hlen
  have hL_eq : 6 * m * (k + e' - 1) + 6 * m = 6 * m * k + 6 * m * e' := by
    have h1 : (k + e' - 1) + 1 = k + e' := by omega
    have h2 : 6 * m * (k + e' - 1) + 6 * m = 6 * m * ((k + e' - 1) + 1) := (Nat.mul_succ (6 * m) (k + e' - 1)).symm
    rw [h2, h1, Nat.mul_add]
  have hR_eq : 6 * ((e' + 1) * k - 1) + 6 = 6 * (e' + 1) * k := by
    have hpos : 1 ≤ (e' + 1) * k := Nat.mul_pos (by omega) (by omega)
    have : 6 * ((e' + 1) * k - 1) + 6 = 6 * (((e' + 1) * k - 1) + 1) := by rw [Nat.mul_succ]
    rw [this, Nat.sub_add_cancel hpos, Nat.mul_assoc]
  have halg : 6 * (e' + 1) * k + 6 ≤ 2 * (e' + 1) * (10 * e' * e' + 11 * e' + 9) := by
    have hm_def : m = 2 * e' + 2 := rfl
    have hmsub : m - 1 = 2 * e' + 1 := by omega
    rw [hmsub, hm_def] at hineq
    rw [hm_def] at hL_eq
    grind
  have hdom : 2 * (e' + 1) * (10 * e' * e' + 11 * e' + 9) ≤ 2 * (e' + 1) * (3 * k) :=
    Nat.mul_le_mul_left (2 * (e' + 1)) hth'
  have h6eq : 2 * (e' + 1) * (3 * k) = 6 * (e' + 1) * k := by grind
  omega

/-! ### Part 3: Two-Scale Lifting & Pure-Kernel `k = 4..9` Closure (`∀ k ≥ 4, r_k(k^2) ≤ k^2 - k - 2`) -/

/-- **UNIVERSAL TWO-SCALE BLOCK-PACKING LIFT (`∀ k ≥ 1, ∀ Δ, ∀ N`):**
    If every `k`-AP-free set on `[0, k^2)` has `|A| ≤ k^2 - k - Δ`, then for EVERY `N : Nat`:
      `countOn N inA + N / k + Δ * (N / (k * k)) ≤ N`! -/
theorem two_scale_lift_from_square_block (k Δ : Nat) (hk : 1 ≤ k)
    (hsq : ∀ f : Nat → Bool, IsKApFreeOn k (k * k) f → countOn (k * k) f + k + Δ ≤ k * k)
    (N : Nat) (inA : Nat → Bool) (hfree : IsKApFreeOn k N inA) :
    countOn N inA + N / k + Δ * (N / (k * k)) ≤ N := by
  have hcomp := countOn_add_delList N inA
  suffices hB : N / k + Δ * (N / (k * k)) ≤ (delList N inA).length by omega
  let q := N / (k * k)
  let rem := N % (k * k)
  have hN_eq : N = q * (k * k) + rem := by
    have := Nat.div_add_mod N (k * k); change (k * k) * q + rem = N at this; rw [Nat.mul_comm] at this; omega
  have hdiv_k : N / k = q * k + rem / k := by
    have hre : N = rem + (q * k) * k := by rw [hN_eq, Nat.mul_assoc]; omega
    rw [hre, Nat.add_mul_div_right _ _ hk]; omega
  -- Helper: split `List.range (a + b)` cleanly
  have hrange_add : ∀ a b : Nat, List.range (a + b) = List.range a ++ (List.range b).map (fun j => a + j) := by
    intro a b; induction b with
    | zero => simp
    | succ b ihb =>
      rw [Nat.add_succ, List.range_succ, ihb, List.range_succ, List.map_append, List.map_singleton, List.append_assoc]
  -- (1) Each of the `q` disjoint `k^2`-blocks `[b*k^2 .. (b+1)*k^2)` has `≥ k + Δ` deletions!
  have hq_del : ∀ m : Nat, m ≤ q →
      m * (k + Δ) ≤ ((List.range (m * (k * k))).filter (fun x => !(inA x))).length := by
    intro m; induction m with
    | zero => intro _; simp
    | succ m ihm =>
      intro hm
      have hmul : (m + 1) * (k * k) = m * (k * k) + k * k := by rw [Nat.add_mul, Nat.one_mul]
      rw [hmul, hrange_add, List.filter_append, List.length_append]
      have h1 := ihm (by omega)
      -- Translate block `m` to `[0, k^2)` via `f(j) = inA (m*k^2 + j)`!
      let f : Nat → Bool := fun j => inA (m * (k * k) + j)
      have hf_free : IsKApFreeOn k (k * k) f := by
        intro a d hd hmax
        have hltN : m * (k * k) + a + (k - 1) * d < N := by
          have hle : (m + 1) * (k * k) ≤ q * (k * k) := Nat.mul_le_mul_right (k * k) hm
          rw [Nat.add_mul, Nat.one_mul] at hle; omega
        obtain ⟨j, hj, hfj⟩ := hfree (m * (k * k) + a) d hd hltN
        refine ⟨j, hj, ?_⟩
        simp only [f]; rw [Nat.add_assoc] at hfj; exact hfj
      have hblk_A := hsq f hf_free
      have hblk_comp := countOn_add_delList (k * k) f
      have hmap_len : (((List.range (k * k)).map (fun j => m * (k * k) + j)).filter (fun x => !(inA x))).length =
          (delList (k * k) f).length := by
        unfold delList
        rw [List.filter_map, List.length_map]
        rfl
      rw [hmap_len, Nat.add_mul, Nat.one_mul]; omega
  -- (2) In the tail `[q*k^2 .. q*k^2 + rem)`, each of the `rem / k` disjoint `k`-blocks has `≥ 1` deletion!
  have hrem_del : ∀ t : Nat, t ≤ rem / k →
      t ≤ (((List.range (t * k)).map (fun j => q * (k * k) + j)).filter (fun x => !(inA x))).length := by
    intro t; induction t with
    | zero => intro _; exact Nat.zero_le _
    | succ t iht =>
      intro ht
      have hmul : (t + 1) * k = t * k + k := by rw [Nat.add_mul, Nat.one_mul]
      rw [hmul, hrange_add, List.map_append, List.filter_append, List.length_append]
      have h1 := iht (by omega)
      have hltN : q * (k * k) + t * k + (k - 1) * 1 < N := by
        have htk : (t + 1) * k ≤ (rem / k) * k := Nat.mul_le_mul_right k ht
        have hle : (rem / k) * k ≤ rem := by rw [Nat.mul_comm]; exact Nat.mul_div_le rem k
        rw [Nat.add_mul, Nat.one_mul] at htk; omega
      obtain ⟨j, hj, hfj⟩ := hfree (q * (k * k) + t * k) 1 (by omega) hltN
      have hmem : q * (k * k) + (t * k + j) ∈
          (((List.range k).map (fun j => t * k + j)).map (fun j => q * (k * k) + j)).filter (fun x => !(inA x)) := by
        apply List.mem_filter.mpr
        refine ⟨List.mem_map.mpr ⟨t * k + j, List.mem_map.mpr ⟨j, List.mem_range.mpr hj, rfl⟩, rfl⟩, ?_⟩
        simpa [Nat.add_assoc] using hfj
      have hpos : 1 ≤ ((((List.range k).map (fun j => t * k + j)).map (fun j => q * (k * k) + j)).filter
          (fun x => !(inA x))).length := by
        cases hL : (((List.range k).map (fun j => t * k + j)).map (fun j => q * (k * k) + j)).filter (fun x => !(inA x)) with
        | nil => rw [hL] at hmem; exact nomatch hmem
        | cons _ _ => simp
      omega
  -- Combine prefix `q * k^2` and tail `(rem / k) * k ≤ rem`!
  have hprefix_le : q * (k * k) + (rem / k) * k ≤ N := by
    have hle : (rem / k) * k ≤ rem := by rw [Nat.mul_comm]; exact Nat.mul_div_le rem k
    omega
  have hsplit_N : N = (q * (k * k) + (rem / k) * k) + (N - (q * (k * k) + (rem / k) * k)) := by omega
  have hdel_split : (delList N inA).length =
      ((List.range (q * (k * k))).filter (fun x => !(inA x))).length +
      (((List.range ((rem / k) * k)).map (fun j => q * (k * k) + j)).filter (fun x => !(inA x))).length +
      (((List.range (N - (q * (k * k) + (rem / k) * k))).map (fun j => q * (k * k) + (rem / k) * k + j)).filter
        (fun x => !(inA x))).length := by
    unfold delList
    rw [show List.range N = List.range ((q * (k * k) + (rem / k) * k) + (N - (q * (k * k) + (rem / k) * k))) from
      congrArg List.range hsplit_N]
    rw [hrange_add (q * (k * k) + (rem / k) * k), List.filter_append, List.length_append,
        hrange_add (q * (k * k)) ((rem / k) * k), List.filter_append, List.length_append]
  have hA := hq_del q (Nat.le_refl q)
  have hC := hrem_del (rem / k) (Nat.le_refl _)
  rw [hdel_split, hdiv_k]
  have hrew : q * (k + Δ) = q * k + Δ * q := by rw [Nat.mul_add, Nat.mul_comm q Δ]
  change q * k + rem / k + Δ * q ≤ _
  omega

/-- Pure-kernel slack-and-residue pruned DFS certifying NO `k`-AP-free subset of `[0, k^2)`
    has `≤ k + 1` deletions for `k ∈ {4, 5, 6, 7, 8, 9}` (1,112 total nodes across all 6 cases!). -/
def minRemSlack (rem z0 z1 z2 z3 : Nat) : Nat :=
  let t0 := min rem z0; let r1 := rem - t0
  let t1 := min r1 z1;  let r2 := r1 - t1
  let t2 := min r2 z2;  let r3 := r2 - t2
  let t3 := min r3 z3;  let r4 := r3 - t3
  t1 + 2 * t2 + 3 * t3 + 4 * r4

/-- Helper: `dfsStep` executes a single candidate `x` in `dfsSmallK` (prevents `let` expansion in proofs). -/
def dfsStep (k _rem : Nat)
    (s0 s1 s2 s3 : List Nat) (c0 c1 c2 c3 : Nat) (l2_0 l2_1 l3_0 l3_1 l3_2 : Nat)
    (cont : Nat → List Nat → List Nat → List Nat → List Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Bool)
    (x : Nat) : Bool :=
  let r0 := x % k
  let r1 := x % (k - 1)
  let r2 := x % (k - 2)
  let r3 := if 5 ≤ k then x % (k - 3) else 0
  let nc0 := c0 + if r0 ∈ s0 then 1 else 0
  let nc1 := c1 + if r1 ∈ s1 then 1 else 0
  let nc2 := c2 + if r2 ∈ s2 then 1 else 0
  let nc3 := c3 + if 5 ≤ k && (r3 ∈ s3) then 1 else 0
  if nc0 > 1 || nc1 > 2 || nc2 > 3 || (5 ≤ k && nc3 > 4) then false
  else if (x + 3 == l2_0 + 2 * k) && (x % 2 != 0) then false
  else if (x + 3 == l2_1 + 2 * k) && (x % 2 != 1) then false
  else if (x + 3 == l3_0 + 3 * k) && (x % 3 != 0) then false
  else if (x + 3 == l3_1 + 3 * k) && (x % 3 != 1) then false
  else if (x + 3 == l3_2 + 3 * k) && (x % 3 != 2) then false
  else
    cont x
      (r0 :: s0) (r1 :: s1) (r2 :: s2) (if 5 ≤ k then r3 :: s3 else s3)
      nc0 nc1 nc2 nc3
      (if x % 2 = 0 then x + 3 else l2_0)
      (if x % 2 = 1 then x + 3 else l2_1)
      (if x % 3 = 0 then x + 3 else l3_0)
      (if x % 3 = 1 then x + 3 else l3_1)
      (if x % 3 = 2 then x + 3 else l3_2)

/-- Standalone reduction lemma for `dfsStep` so `hwalk` never triggers `dfsSmallK` definitional unfolding. -/
theorem dfsStep_eq_cont (k _rem : Nat)
    (s0 s1 s2 s3 : List Nat) (c0 c1 c2 c3 : Nat) (l2_0 l2_1 l3_0 l3_1 l3_2 : Nat)
    (cont : Nat → List Nat → List Nat → List Nat → List Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Bool)
    (x : Nat)
    (hcond_c : ((c0 + if x % k ∈ s0 then 1 else 0) > 1 ||
        (c1 + if x % (k - 1) ∈ s1 then 1 else 0) > 2 ||
        (c2 + if x % (k - 2) ∈ s2 then 1 else 0) > 3 ||
        (5 ≤ k && (c3 + if 5 ≤ k && (if 5 ≤ k then x % (k - 3) else 0) ∈ s3 then 1 else 0) > 4)) = false)
    (h20b : ((x + 3 == l2_0 + 2 * k) && (x % 2 != 0)) = false)
    (h21b : ((x + 3 == l2_1 + 2 * k) && (x % 2 != 1)) = false)
    (h30b : ((x + 3 == l3_0 + 3 * k) && (x % 3 != 0)) = false)
    (h31b : ((x + 3 == l3_1 + 3 * k) && (x % 3 != 1)) = false)
    (h32b : ((x + 3 == l3_2 + 3 * k) && (x % 3 != 2)) = false) :
    dfsStep k _rem s0 s1 s2 s3 c0 c1 c2 c3 l2_0 l2_1 l3_0 l3_1 l3_2 cont x =
    cont x
      (x % k :: s0) (x % (k - 1) :: s1) (x % (k - 2) :: s2) (if 5 ≤ k then x % (k - 3) :: s3 else s3)
      (c0 + if x % k ∈ s0 then 1 else 0)
      (c1 + if x % (k - 1) ∈ s1 then 1 else 0)
      (c2 + if x % (k - 2) ∈ s2 then 1 else 0)
      (c3 + if 5 ≤ k && (if 5 ≤ k then x % (k - 3) else 0) ∈ s3 then 1 else 0)
      (if x % 2 = 0 then x + 3 else l2_0)
      (if x % 2 = 1 then x + 3 else l2_1)
      (if x % 3 = 0 then x + 3 else l3_0)
      (if x % 3 = 1 then x + 3 else l3_1)
      (if x % 3 = 2 then x + 3 else l3_2) := by
  unfold dfsStep
  simp only [hcond_c, h20b, h21b, h30b, h31b, h32b, Bool.false_eq_true, ↓reduceIte]
  have hs3 : (if 5 ≤ k then (if 5 ≤ k then x % (k - 3) else 0) :: s3 else s3) =
      (if 5 ≤ k then x % (k - 3) :: s3 else s3) := by
    by_cases hk5 : 5 ≤ k <;> simp [hk5]
  rw [hs3]

private theorem beq_bne_false {a b c d : Nat} (h : ¬ (a = b ∧ c ≠ d)) :
    ((a == b) && (c != d)) = false := by
  cases h1 : (a == b)
  · rfl
  · cases h2 : (c != d)
    · rfl
    · exact absurd ⟨beq_iff_eq.mp h1, bne_iff_ne.mp h2⟩ h

/-- Shifted `+3` step-2 / step-3 tracker (pure `Nat`, zero negative numbers):
    `l2_r` stores `last_hit_in_class_r + 3` (`0` means before start, specifically `l2_0 = 1` for `-2+3`, `l2_1 = 2` for `-1+3`,
    `l3_0 = 0` for `-3+3`, `l3_1 = 1` for `-2+3`, `l3_2 = 2` for `-1+3`). -/
def dfsSmallK (k : Nat) : Nat → Nat →
    List Nat → List Nat → List Nat → List Nat →
    Nat → Nat → Nat → Nat →
    Nat → Nat → Nat → Nat → Nat → Bool
  | 0, last, _, _, _, _, _, _, _, _, l2_0, l2_1, l3_0, l3_1, l3_2 =>
    decide (k * k ≤ last + k) &&
    decide (k * k + 3 ≤ l2_0 + 2 * k) &&
    decide (k * k + 3 ≤ l2_1 + 2 * k) &&
    decide (k * k + 3 ≤ l3_0 + 3 * k) &&
    decide (k * k + 3 ≤ l3_1 + 3 * k) &&
    decide (k * k + 3 ≤ l3_2 + 3 * k)
  | rem + 1, last, s0, s1, s2, s3, c0, c1, c2, c3, l2_0, l2_1, l3_0, l3_1, l3_2 =>
    if (rem + 2) * k + last < k * k then false
    else
      let avail := (rem + 2) * k + last - k * k
      let need := minRemSlack (rem + 1) (1 - c0) (2 - c1) (3 - c2) (if 5 ≤ k then 4 - c3 else rem + 1)
      if avail < need then false
      else
        let hi1 := min (last + k) (k * k - 1)
        let hi2 := min (min (l2_0 + 2 * k - 3) (l2_1 + 2 * k - 3))
                       (min (l3_0 + 3 * k - 3) (min (l3_1 + 3 * k - 3) (l3_2 + 3 * k - 3)))
        let hi := min hi1 hi2
        let lo := max (last + 1) (k * k - (rem + 2) * k)
        if hi < lo then false
        else
          (List.range (hi + 1 - lo)).any (fun offset =>
            dfsStep k rem s0 s1 s2 s3 c0 c1 c2 c3 l2_0 l2_1 l3_0 l3_1 l3_2 (dfsSmallK k rem) (lo + offset))

def searchSmallK (k : Nat) : Bool :=
  (List.range k).any (fun b0 =>
    dfsSmallK k k b0
      [b0 % k] [b0 % (k - 1)] [b0 % (k - 2)] (if 5 ≤ k then [b0 % (k - 3)] else [])
      0 0 0 0
      (if b0 % 2 = 0 then b0 + 3 else 1)
      (if b0 % 2 = 1 then b0 + 3 else 2)
      (if b0 % 3 = 0 then b0 + 3 else 0)
      (if b0 % 3 = 1 then b0 + 3 else 1)
      (if b0 % 3 = 2 then b0 + 3 else 2))

/-- Pure-kernel certification for ALL 6 small cases `k = 4, 5, 6, 7, 8, 9` (0 `native_decide`!). -/
theorem searchSmallK_all_false :
    searchSmallK 4 = false ∧ searchSmallK 5 = false ∧ searchSmallK 6 = false ∧
    searchSmallK 7 = false ∧ searchSmallK 8 = false ∧ searchSmallK 9 = false := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel,
          by decide +kernel, by decide +kernel, by decide +kernel⟩

/-- Soundness helper 1: `minRemSlack` is a valid lower bound on the sum of slacks `∑ (k - g_i)`
    of any list `G` of length `rem` having at most `z0, z1, z2, z3` elements of slack `0, 1, 2, 3`! -/
theorem minRemSlack_le_sum (rem z0 z1 z2 z3 : Nat) (slacks : List Nat)
    (hlen : slacks.length = rem)
    (hz0 : (slacks.filter (fun s => decide (s = 0))).length ≤ z0)
    (hz1 : (slacks.filter (fun s => decide (s = 1))).length ≤ z1)
    (hz2 : (slacks.filter (fun s => decide (s = 2))).length ≤ z2)
    (hz3 : (slacks.filter (fun s => decide (s = 3))).length ≤ z3) :
    minRemSlack rem z0 z1 z2 z3 ≤ sumNatList slacks := by
  let a0 := (slacks.filter (fun s => decide (s = 0))).length
  let a1 := (slacks.filter (fun s => decide (s = 1))).length
  let a2 := (slacks.filter (fun s => decide (s = 2))).length
  let a3 := (slacks.filter (fun s => decide (s = 3))).length
  let a4 := (slacks.filter (fun s => decide (4 ≤ s))).length
  -- Exact partition `a0 + a1 + a2 + a3 + a4 = rem` and `a1 + 2*a2 + 3*a3 + 4*a4 ≤ sumNatList slacks`!
  have hpart : a0 + a1 + a2 + a3 + a4 = slacks.length ∧ a1 + 2 * a2 + 3 * a3 + 4 * a4 ≤ sumNatList slacks := by
    have hgo : ∀ l : List Nat,
        (l.filter (fun s => decide (s = 0))).length +
        (l.filter (fun s => decide (s = 1))).length +
        (l.filter (fun s => decide (s = 2))).length +
        (l.filter (fun s => decide (s = 3))).length +
        (l.filter (fun s => decide (4 ≤ s))).length = l.length ∧
        (l.filter (fun s => decide (s = 1))).length +
        2 * (l.filter (fun s => decide (s = 2))).length +
        3 * (l.filter (fun s => decide (s = 3))).length +
        4 * (l.filter (fun s => decide (4 ≤ s))).length ≤ sumNatList l := by
      intro l; induction l with
      | nil => simp [sumNatList]
      | cons s ss ihs =>
        simp only [List.filter_cons, List.length_cons, sumNatList]
        rcases ihs with ⟨hp, hs⟩
        by_cases h0 : s = 0
        · subst h0; simp; omega
        · by_cases h1 : s = 1
          · subst h1; simp; omega
          · by_cases h2 : s = 2
            · subst h2; simp; omega
            · by_cases h3 : s = 3
              · subst h3; simp; omega
              · have h4 : 4 ≤ s := by omega
                simp [h0, h1, h2, h3, h4]; omega
    exact hgo slacks
  -- Pure linear arithmetic comparing greedy `minRemSlack` to `(a0, a1, a2, a3, a4)`!
  unfold minRemSlack
  simp only [Nat.min_def]
  split <;> split <;> split <;> split <;> omega

/-- Helper: incremental collision counter along a list equals `l.length - (uniqNat l).length`! -/
def collCount : List Nat → List Nat → Nat
  | _, [] => 0
  | seen, x :: xs => (if x ∈ seen then 1 else 0) + collCount (x :: seen) xs

theorem uniqNat_add_collCount : ∀ (seen l : List Nat),
    (uniqNat (l.reverse ++ seen)).length + collCount seen l = (uniqNat seen).length + l.length := by
  intro seen l
  induction l generalizing seen with
  | nil => simp [collCount]
  | cons x xs ih =>
    simp only [List.reverse_cons, List.append_assoc, List.singleton_append, collCount, List.length_cons]
    have hstep := ih (x :: seen)
    simp only [uniqNat] at hstep
    by_cases hx : x ∈ seen
    · simp only [hx, ↓reduceIte] at hstep ⊢; omega
    · simp only [hx, ↓reduceIte, List.length_cons] at hstep ⊢; omega

/-- Helper: any two consecutive elements `last` and `x` in `B` with `x - last = d` add `1` to `collCount` mod `d`! -/
theorem countGapEq_le_collCount_tail (d : Nat) (_hd : 0 < d) :
    ∀ {lo : Nat} (last : Nat) (rest : List Nat) (seen : List Nat),
      IsAscFrom lo (last :: rest) → last % d ∈ seen →
      countGapEq d (last :: rest) ≤ collCount seen (rest.map (· % d)) := by
  intro lo last rest
  induction rest generalizing lo last with
  | nil => intro _ _ _; simp [countGapEq, interiorGaps, collCount]
  | cons x xs ih =>
    intro seen hasc hlast_seen
    have hlt : last < x := hasc.2.1
    simp only [countGapEq, interiorGaps, List.filter_cons, List.map_cons, collCount]
    have hih := ih x (x % d :: seen) hasc.2 (List.mem_cons_self ..)
    change ((interiorGaps (x :: xs)).filter (fun g => decide (g = d))).length ≤
      collCount (x % d :: seen) (xs.map (· % d)) at hih
    by_cases hgap : x - last = d
    · have hmod : x % d = last % d := by
        have hx : x = last + d := by omega
        rw [hx, Nat.add_mod_right]
      have hmem : x % d ∈ seen := hmod ▸ hlast_seen
      simp only [hgap, decide_true, List.length_cons, hmem, ↓reduceIte]
      omega
    · simp only [hgap, decide_false, Bool.false_eq_true, ↓reduceIte]; omega

private theorem step_d_gap_ok {k : Nat} (hk : 4 ≤ k) {inA : Nat → Bool}
    (hfree : IsKApFreeOn k (k * k) inA) {B : List Nat} (hB : delList (k * k) inA = B)
    (d r : Nat) (hd : d = 2 ∨ d = 3) (hr : r < d)
    (lastShifted nextPos : Nat)
    (hlo : lastShifted < 3 → lastShifted = r + 3 - d)
    (hhi : 3 ≤ lastShifted → (lastShifted - 3) % d = r)
    (hmax_hit : ∀ x ∈ B, x < nextPos → x % d = r → x + 3 ≤ lastShifted)
    (hnext_le : nextPos ≤ k * k) :
    nextPos + 3 ≤ lastShifted + d * k ∧
    (nextPos < k * k → nextPos + 3 = lastShifted + d * k → nextPos % d ≠ r →
      nextPos ∉ B → False) := by
  have ha_ge : 3 ≤ lastShifted + d := by
    by_cases h3 : lastShifted < 3
    · have := hlo h3; omega
    · omega
  let a := lastShifted + d - 3
  have ha_mod : a % d = r := by
    by_cases h3 : lastShifted < 3
    · have := hlo h3
      have ha_eq : a = r := by simp only [a]; omega
      rw [ha_eq, Nat.mod_eq_of_lt hr]
    · have := hhi (by omega)
      have ha_eq : a = (lastShifted - 3) + d := by simp only [a]; omega
      rw [ha_eq, Nat.add_mod_right, this]
  have hend : a + (k - 1) * d + 3 = lastShifted + d * k := by
    have : (k - 1) * d + d = d * k := by rw [← Nat.succ_mul, Nat.mul_comm]; congr 1; omega
    simp only [a]; omega
  refine ⟨?_, ?_⟩
  · apply Classical.byContradiction
    intro hgt
    have hap_lt : a + (k - 1) * d < k * k := by omega
    obtain ⟨j, hj, hfj⟩ := hfree a d (by omega) hap_lt
    have hx_mem : a + j * d ∈ B := hB ▸ mem_delList.mpr ⟨by
      have : j * d ≤ (k - 1) * d := Nat.mul_le_mul_right d (by omega); omega, hfj⟩
    have hx_lt : a + j * d < nextPos := by
      have : j * d ≤ (k - 1) * d := Nat.mul_le_mul_right d (by omega); omega
    have hx_mod : (a + j * d) % d = r := by rw [Nat.add_mul_mod_self_right, ha_mod]
    have hle := hmax_hit (a + j * d) hx_mem hx_lt hx_mod
    omega
  · intro _ heq hne _
    have heq_pos : nextPos = a + (k - 1) * d := by omega
    have hmod_eq : nextPos % d = r := by rw [heq_pos, Nat.add_mul_mod_self_right, ha_mod]
    exact hne hmod_eq

private theorem lmod_step_lo {x d r l r0 : Nat} (hlo : l < 3 → l = r0) :
    (if x % d = r then x + 3 else l) < 3 → (if x % d = r then x + 3 else l) = r0 := by
  by_cases h : x % d = r
  · simp only [h, ↓reduceIte]; omega
  · simp only [h, ↓reduceIte]; exact hlo

private theorem lmod_step_hi {x d r l : Nat} (hhi : 3 ≤ l → (l - 3) % d = r) :
    3 ≤ (if x % d = r then x + 3 else l) → ((if x % d = r then x + 3 else l) - 3) % d = r := by
  by_cases h : x % d = r
  · simp [h]
  · simp only [h, ↓reduceIte]; exact hhi

private theorem lmod_step_max {B : List Nat} {x last d r l : Nat}
    (hmax : ∀ y ∈ B, y ≤ last → y % d = r → y + 3 ≤ l)
    (hmid : ∀ y ∈ B, y < x → y ≤ last) :
    ∀ y ∈ B, y ≤ x → y % d = r → y + 3 ≤ (if x % d = r then x + 3 else l) := by
  intro y hy hyle hym
  by_cases h : x % d = r
  · simp only [h, ↓reduceIte]; omega
  · simp only [h, ↓reduceIte]
    have hlt : y < x := by
      by_cases heq : y = x
      · subst heq; exact absurd hym h
      · omega
    exact hmax y hy (hmid y hy hlt) hym

private theorem dfsSmallK_walk_sound {k : Nat} (hk : 4 ≤ k) {inA : Nat → Bool}
    (hfree : IsKApFreeOn k (k * k) inA) {B : List Nat} (hB : delList (k * k) inA = B)
    (tail : List Nat) :
    ∀ (last : Nat)
      (s0 s1 s2 s3 : List Nat) (c0 c1 c2 c3 : Nat) (l2_0 l2_1 l3_0 l3_1 l3_2 : Nat),
      IsAscFrom 0 (last :: tail) →
      (∀ x ∈ last :: tail, x ∈ B) →
      (∀ x ∈ B, last < x → x ∈ tail) →
      (∀ g ∈ interiorGaps (last :: tail), 1 ≤ g ∧ g ≤ k) →
      k * k ≤ lastCons last tail + k →
      last % k ∈ s0 → last % (k - 1) ∈ s1 → last % (k - 2) ∈ s2 → (5 ≤ k → last % (k - 3) ∈ s3) →
      c0 + collCount s0 (tail.map (· % k)) ≤ 1 →
      c1 + collCount s1 (tail.map (· % (k - 1))) ≤ 2 →
      c2 + collCount s2 (tail.map (· % (k - 2))) ≤ 3 →
      (5 ≤ k → c3 + collCount s3 (tail.map (· % (k - 3))) ≤ 4) →
      (l2_0 < 3 → l2_0 = 1) → (3 ≤ l2_0 → (l2_0 - 3) % 2 = 0) →
      (∀ x ∈ B, x ≤ last → x % 2 = 0 → x + 3 ≤ l2_0) →
      (l2_1 < 3 → l2_1 = 2) → (3 ≤ l2_1 → (l2_1 - 3) % 2 = 1) →
      (∀ x ∈ B, x ≤ last → x % 2 = 1 → x + 3 ≤ l2_1) →
      (l3_0 < 3 → l3_0 = 0) → (3 ≤ l3_0 → (l3_0 - 3) % 3 = 0) →
      (∀ x ∈ B, x ≤ last → x % 3 = 0 → x + 3 ≤ l3_0) →
      (l3_1 < 3 → l3_1 = 1) → (3 ≤ l3_1 → (l3_1 - 3) % 3 = 1) →
      (∀ x ∈ B, x ≤ last → x % 3 = 1 → x + 3 ≤ l3_1) →
      (l3_2 < 3 → l3_2 = 2) → (3 ≤ l3_2 → (l3_2 - 3) % 3 = 2) →
      (∀ x ∈ B, x ≤ last → x % 3 = 2 → x + 3 ≤ l3_2) →
      dfsSmallK k tail.length last s0 s1 s2 s3 c0 c1 c2 c3 l2_0 l2_1 l3_0 l3_1 l3_2 = true := by
  induction tail with
  | nil =>
    intro last s0 s1 s2 s3 c0 c1 c2 c3 l2_0 l2_1 l3_0 l3_1 l3_2
      _ _ hall_gt _ hbl _ _ _ _ _ _ _ _
      hl20a hl20b hl20c hl21a hl21b hl21c hl30a hl30b hl30c hl31a hl31b hl31c hl32a hl32b hl32c
    simp only [List.length_nil, dfsSmallK, lastCons] at hbl ⊢
    have hmax : ∀ x ∈ B, x ≤ last := fun x hx => by
      apply Classical.byContradiction; intro hgt; exact nomatch (hall_gt x hx (by omega))
    have p20 := (step_d_gap_ok hk hfree hB 2 0 (Or.inl rfl) (by omega) l2_0 (k * k) hl20a hl20b
      (fun x hx _ hm => hl20c x hx (hmax x hx) hm) (Nat.le_refl _)).1
    have p21 := (step_d_gap_ok hk hfree hB 2 1 (Or.inl rfl) (by omega) l2_1 (k * k) hl21a hl21b
      (fun x hx _ hm => hl21c x hx (hmax x hx) hm) (Nat.le_refl _)).1
    have p30 := (step_d_gap_ok hk hfree hB 3 0 (Or.inr rfl) (by omega) l3_0 (k * k) hl30a hl30b
      (fun x hx _ hm => hl30c x hx (hmax x hx) hm) (Nat.le_refl _)).1
    have p31 := (step_d_gap_ok hk hfree hB 3 1 (Or.inr rfl) (by omega) l3_1 (k * k) hl31a hl31b
      (fun x hx _ hm => hl31c x hx (hmax x hx) hm) (Nat.le_refl _)).1
    have p32 := (step_d_gap_ok hk hfree hB 3 2 (Or.inr rfl) (by omega) l3_2 (k * k) hl32a hl32b
      (fun x hx _ hm => hl32c x hx (hmax x hx) hm) (Nat.le_refl _)).1
    simp [hbl, p20, p21, p30, p31, p32]
  | cons x xs ih =>
    intro last s0 s1 s2 s3 c0 c1 c2 c3 l2_0 l2_1 l3_0 l3_1 l3_2
      hascT hsub hall_gt hgapsT hbl hs0 hs1 hs2 hs3 hc0 hc1 hc2 hc3
      hl20a hl20b hl20c hl21a hl21b hl21c hl30a hl30b hl30c hl31a hl31b hl31c hl32a hl32b hl32c
    simp only [List.length_cons, dfsSmallK]
    let G := interiorGaps (last :: x :: xs)
    have hGlen : G.length = xs.length + 1 := interiorGaps_length_cons last (x :: xs)
    have htele := sum_interiorGaps_add_head last (x :: xs) hascT
    have hslacks_sum : sumNatList (G.map (fun g => k - g)) + sumNatList G = (xs.length + 1) * k := by
      have hgo : ∀ l : List Nat, (∀ g ∈ l, g ≤ k) →
          sumNatList (l.map (fun g => k - g)) + sumNatList l = l.length * k := by
        intro l; induction l with
        | nil => intro _; simp only [List.map_nil, sumNatList, List.length_nil, Nat.zero_mul]
        | cons u us ihu =>
          intro hu; simp only [List.map_cons, sumNatList, List.length_cons, Nat.succ_mul]
          have h1 := hu u (List.mem_cons_self ..); have h2 := ihu (fun y hy => hu y (List.mem_cons_of_mem u hy)); omega
      rw [← hGlen]; exact hgo G (fun g hg => (hgapsT g hg).2)
    have hreach : k * k ≤ (xs.length + 2) * k + last := by
      have h1 : (xs.length + 2) * k = (xs.length + 1) * k + k := by grind
      change sumNatList (List.map (fun g => k - g) (interiorGaps (last :: x :: xs))) +
        sumNatList (interiorGaps (last :: x :: xs)) = (xs.length + 1) * k at hslacks_sum
      omega
    have havail_ge : sumNatList (G.map (fun g => k - g)) ≤ (xs.length + 2) * k + last - k * k := by
      have h1 : (xs.length + 2) * k = (xs.length + 1) * k + k := by grind
      change sumNatList (List.map (fun g => k - g) (interiorGaps (last :: x :: xs))) +
        sumNatList (interiorGaps (last :: x :: xs)) = (xs.length + 1) * k at hslacks_sum
      change sumNatList (List.map (fun g => k - g) (interiorGaps (last :: x :: xs))) ≤ _
      omega
    have hslack_cnt : ∀ t, t < k →
        ((G.map (fun g => k - g)).filter (fun s => decide (s = t))).length = countGapEq (k - t) (last :: x :: xs) := by
      intro t ht
      unfold countGapEq; change ((G.map (fun g => k - g)).filter (fun s => decide (s = t))).length =
        (G.filter (fun g => decide (g = k - t))).length
      have hgo : ∀ l : List Nat, (∀ g ∈ l, g ≤ k) →
          ((l.map (fun g => k - g)).filter (fun s => decide (s = t))).length =
          (l.filter (fun g => decide (g = k - t))).length := by
        intro l; induction l with
        | nil => intro _; rfl
        | cons u us ihu =>
          intro hu
          have h1 := hu u (List.mem_cons_self ..)
          have h2 := ihu (fun y hy => hu y (List.mem_cons_of_mem u hy))
          simp only [List.map_cons, List.filter_cons]
          by_cases heq : u = k - t
          · subst heq
            have hsub : k - (k - t) = t := by omega
            simp only [hsub, decide_true, ↓reduceIte, List.length_cons, h2]
          · have hs : k - u ≠ t := by omega
            simp only [heq, hs, decide_false, Bool.false_eq_true, ↓reduceIte, h2]
      exact hgo G (fun g hg => (hgapsT g hg).2)
    have hz0 : ((G.map (fun g => k - g)).filter (fun s => decide (s = 0))).length ≤ 1 - c0 := by
      rw [hslack_cnt 0 (by omega), Nat.sub_zero]
      have := countGapEq_le_collCount_tail k (by omega) last (x :: xs) s0 hascT hs0; omega
    have hz1 : ((G.map (fun g => k - g)).filter (fun s => decide (s = 1))).length ≤ 2 - c1 := by
      rw [hslack_cnt 1 (by omega)]
      have := countGapEq_le_collCount_tail (k - 1) (by omega) last (x :: xs) s1 hascT hs1; omega
    have hz2 : ((G.map (fun g => k - g)).filter (fun s => decide (s = 2))).length ≤ 3 - c2 := by
      rw [hslack_cnt 2 (by omega)]
      have := countGapEq_le_collCount_tail (k - 2) (by omega) last (x :: xs) s2 hascT hs2; omega
    have hz3 : ((G.map (fun g => k - g)).filter (fun s => decide (s = 3))).length ≤
        if 5 ≤ k then 4 - c3 else xs.length + 1 := by
      by_cases hk5 : 5 ≤ k
      · simp only [hk5, ↓reduceIte]
        rw [hslack_cnt 3 (by omega)]
        have := countGapEq_le_collCount_tail (k - 3) (by omega) last (x :: xs) s3 hascT (hs3 hk5)
        have h4 := hc3 hk5; omega
      · simp only [hk5, ↓reduceIte]
        have h1 := List.length_filter_le (fun s => decide (s = 3)) (G.map (fun g => k - g))
        rw [List.length_map, hGlen] at h1; exact h1
    have hneed_le := minRemSlack_le_sum (xs.length + 1) (1 - c0) (2 - c1) (3 - c2)
      (if 5 ≤ k then 4 - c3 else xs.length + 1) (G.map (fun g => k - g))
      (by rw [List.length_map, hGlen]) hz0 hz1 hz2 hz3
    have hnot_reach : ¬ ((xs.length + 2) * k + last < k * k) := by omega
    have hnot_avail : ¬ (((xs.length + 2) * k + last - k * k) <
        minRemSlack (xs.length + 1) (1 - c0) (2 - c1) (3 - c2) (if 5 ≤ k then 4 - c3 else xs.length + 1)) := by omega
    simp only [hnot_reach, hnot_avail, ↓reduceIte]
    have hx_memB : x ∈ B := hsub x (List.mem_cons_of_mem last (List.mem_cons_self ..))
    have hx_ltN : x < k * k := (mem_delList.mp (hB ▸ hx_memB)).1
    have hx_gt : last < x := hascT.2.1
    have hx_gap : x - last ≤ k := (hgapsT (x - last) (by simp [interiorGaps])).2
    have hno_mid : ∀ y ∈ B, y < x → y ≤ last := fun y hy hylt => by
      apply Classical.byContradiction; intro hgt
      have hy_tail : y ∈ x :: xs := hall_gt y hy (by omega)
      rcases List.mem_cons.mp hy_tail with rfl | hy_xs
      · omega
      · have := isAscFrom_mem_ge hascT.2.2 y hy_xs; omega
    have p20 := step_d_gap_ok hk hfree hB 2 0 (Or.inl rfl) (by omega) l2_0 x hl20a hl20b
      (fun y hy hlt hm => hl20c y hy (hno_mid y hy hlt) hm) (by omega)
    have p21 := step_d_gap_ok hk hfree hB 2 1 (Or.inl rfl) (by omega) l2_1 x hl21a hl21b
      (fun y hy hlt hm => hl21c y hy (hno_mid y hy hlt) hm) (by omega)
    have p30 := step_d_gap_ok hk hfree hB 3 0 (Or.inr rfl) (by omega) l3_0 x hl30a hl30b
      (fun y hy hlt hm => hl30c y hy (hno_mid y hy hlt) hm) (by omega)
    have p31 := step_d_gap_ok hk hfree hB 3 1 (Or.inr rfl) (by omega) l3_1 x hl31a hl31b
      (fun y hy hlt hm => hl31c y hy (hno_mid y hy hlt) hm) (by omega)
    have p32 := step_d_gap_ok hk hfree hB 3 2 (Or.inr rfl) (by omega) l3_2 x hl32a hl32b
      (fun y hy hlt hm => hl32c y hy (hno_mid y hy hlt) hm) (by omega)
    have hx_lo1 : last + 1 ≤ x := Nat.succ_le_of_lt hx_gt
    have hx_lo2 : k * k - (xs.length + 2) * k ≤ x := by
      have hle : k * k ≤ x + (xs.length + 2) * k := by
        rw [Nat.add_comm]; exact Nat.le_trans hreach (Nat.add_le_add_left (Nat.le_of_lt hx_gt) _)
      exact Nat.sub_le_of_le_add hle
    have hx_lo_le : max (last + 1) (k * k - (xs.length + 2) * k) ≤ x := Nat.max_le.mpr ⟨hx_lo1, hx_lo2⟩
    have hx_le_lastk : x ≤ last + k := by
      have h1 : x - last + last ≤ k + last := Nat.add_le_add_right hx_gap last
      rw [Nat.sub_add_cancel (Nat.le_of_lt hx_gt), Nat.add_comm] at h1; exact h1
    have hx_hi1 : x ≤ min (last + k) (k * k - 1) :=
      Nat.le_min.mpr ⟨hx_le_lastk, Nat.le_sub_one_of_lt hx_ltN⟩
    have hx_20 : x ≤ l2_0 + 2 * k - 3 := Nat.le_sub_of_add_le p20.1
    have hx_21 : x ≤ l2_1 + 2 * k - 3 := Nat.le_sub_of_add_le p21.1
    have hx_30 : x ≤ l3_0 + 3 * k - 3 := Nat.le_sub_of_add_le p30.1
    have hx_31 : x ≤ l3_1 + 3 * k - 3 := Nat.le_sub_of_add_le p31.1
    have hx_32 : x ≤ l3_2 + 3 * k - 3 := Nat.le_sub_of_add_le p32.1
    have hx_hi2 : x ≤ min (min (l2_0 + 2 * k - 3) (l2_1 + 2 * k - 3))
                          (min (l3_0 + 3 * k - 3) (min (l3_1 + 3 * k - 3) (l3_2 + 3 * k - 3))) :=
      Nat.le_min.mpr ⟨Nat.le_min.mpr ⟨hx_20, hx_21⟩, Nat.le_min.mpr ⟨hx_30, Nat.le_min.mpr ⟨hx_31, hx_32⟩⟩⟩
    let lo := max (last + 1) (k * k - (xs.length + 2) * k)
    let hi := min (min (last + k) (k * k - 1))
        (min (min (l2_0 + 2 * k - 3) (l2_1 + 2 * k - 3))
             (min (l3_0 + 3 * k - 3) (min (l3_1 + 3 * k - 3) (l3_2 + 3 * k - 3))))
    have hx_le_hi : x ≤ hi := Nat.le_min.mpr ⟨hx_hi1, hx_hi2⟩
    have hnot_empty : ¬ (hi < lo) := Nat.not_lt.mpr (Nat.le_trans hx_lo_le hx_le_hi)
    split
    · rename_i hlt_bad; exact absurd hlt_bad hnot_empty
    apply List.any_eq_true.mpr
    have hmem_off : x - lo < hi + 1 - lo := by
      have h1 : x - lo + lo = x := Nat.sub_add_cancel hx_lo_le
      have h2 : hi + 1 - lo + lo = hi + 1 := Nat.sub_add_cancel (Nat.le_trans hx_lo_le (Nat.le_succ_of_le hx_le_hi))
      have h3 : x - lo + lo < hi + 1 - lo + lo := by rw [h1, h2]; exact Nat.lt_succ_of_le hx_le_hi
      exact Nat.lt_of_add_lt_add_right h3
    refine ⟨x - lo, List.mem_range.mpr hmem_off, ?_⟩
    have hxeq : lo + (x - lo) = x := Nat.add_sub_of_le hx_lo_le
    change dfsStep k xs.length s0 s1 s2 s3 c0 c1 c2 c3 l2_0 l2_1 l3_0 l3_1 l3_2
      (dfsSmallK k xs.length) (lo + (x - lo)) = true
    rw [hxeq]
    simp only [List.map_cons, collCount] at hc0 hc1 hc2 hc3
    have hnc0 : ¬ (c0 + (if x % k ∈ s0 then 1 else 0) > 1) := by omega
    have hnc1 : ¬ (c1 + (if x % (k - 1) ∈ s1 then 1 else 0) > 2) := by omega
    have hnc2 : ¬ (c2 + (if x % (k - 2) ∈ s2 then 1 else 0) > 3) := by omega
    have hb20 : ¬ (x + 3 = l2_0 + 2 * k ∧ x % 2 ≠ 0) := fun ⟨heq, hne⟩ => by
      by_cases h3 : l2_0 < 3
      · have := hl20a h3; omega
      · have := hl20b (by omega); omega
    have hb21 : ¬ (x + 3 = l2_1 + 2 * k ∧ x % 2 ≠ 1) := fun ⟨heq, hne⟩ => by
      by_cases h3 : l2_1 < 3
      · have := hl21a h3; omega
      · have := hl21b (by omega); omega
    have hb30 : ¬ (x + 3 = l3_0 + 3 * k ∧ x % 3 ≠ 0) := fun ⟨heq, hne⟩ => by
      by_cases h3 : l3_0 < 3
      · have := hl30a h3; omega
      · have := hl30b (by omega); omega
    have hb31 : ¬ (x + 3 = l3_1 + 3 * k ∧ x % 3 ≠ 1) := fun ⟨heq, hne⟩ => by
      by_cases h3 : l3_1 < 3
      · have := hl31a h3; omega
      · have := hl31b (by omega); omega
    have hb32 : ¬ (x + 3 = l3_2 + 3 * k ∧ x % 3 ≠ 2) := fun ⟨heq, hne⟩ => by
      by_cases h3 : l3_2 < 3
      · have := hl32a h3; omega
      · have := hl32b (by omega); omega
    have hcond_c : ((c0 + if x % k ∈ s0 then 1 else 0) > 1 ||
        (c1 + if x % (k - 1) ∈ s1 then 1 else 0) > 2 ||
        (c2 + if x % (k - 2) ∈ s2 then 1 else 0) > 3 ||
        (5 ≤ k && (c3 + if 5 ≤ k && (if 5 ≤ k then x % (k - 3) else 0) ∈ s3 then 1 else 0) > 4)) = false := by
      simp [hnc0, hnc1, hnc2]
      intro hk5; have := hc3 hk5; simp [hk5]; omega
    have h20b : ((x + 3 == l2_0 + 2 * k) && (x % 2 != 0)) = false := beq_bne_false hb20
    have h21b : ((x + 3 == l2_1 + 2 * k) && (x % 2 != 1)) = false := beq_bne_false hb21
    have h30b : ((x + 3 == l3_0 + 3 * k) && (x % 3 != 0)) = false := beq_bne_false hb30
    have h31b : ((x + 3 == l3_1 + 3 * k) && (x % 3 != 1)) = false := beq_bne_false hb31
    have h32b : ((x + 3 == l3_2 + 3 * k) && (x % 3 != 2)) = false := beq_bne_false hb32
    rw [dfsStep_eq_cont k xs.length s0 s1 s2 s3 c0 c1 c2 c3 l2_0 l2_1 l3_0 l3_1 l3_2
      (dfsSmallK k xs.length) x hcond_c h20b h21b h30b h31b h32b]
    apply ih x (x % k :: s0) (x % (k - 1) :: s1) (x % (k - 2) :: s2) (if 5 ≤ k then x % (k - 3) :: s3 else s3)
      (c0 + if x % k ∈ s0 then 1 else 0) (c1 + if x % (k - 1) ∈ s1 then 1 else 0)
      (c2 + if x % (k - 2) ∈ s2 then 1 else 0)
      (c3 + if 5 ≤ k && (if 5 ≤ k then x % (k - 3) else 0) ∈ s3 then 1 else 0)
      (if x % 2 = 0 then x + 3 else l2_0) (if x % 2 = 1 then x + 3 else l2_1)
      (if x % 3 = 0 then x + 3 else l3_0) (if x % 3 = 1 then x + 3 else l3_1)
      (if x % 3 = 2 then x + 3 else l3_2)
    · exact isAscFrom_mono (Nat.zero_le _) hascT.2
    · intro y hy; exact hsub y (List.mem_cons_of_mem last hy)
    · intro y hy hygt
      have h1 := hall_gt y hy (by omega)
      rcases List.mem_cons.mp h1 with rfl | h'
      · omega
      · exact h'
    · intro g hg; exact hgapsT g (List.mem_cons_of_mem (x - last) hg)
    · simpa [lastCons] using hbl
    · exact List.mem_cons_self ..
    · exact List.mem_cons_self ..
    · exact List.mem_cons_self ..
    · intro hk5; simp [hk5]
    · omega
    · omega
    · omega
    · intro hk5; have := hc3 hk5; simp [hk5]; omega
    · exact lmod_step_lo hl20a
    · exact lmod_step_hi hl20b
    · exact lmod_step_max hl20c hno_mid
    · exact lmod_step_lo hl21a
    · exact lmod_step_hi hl21b
    · exact lmod_step_max hl21c hno_mid
    · exact lmod_step_lo hl30a
    · exact lmod_step_hi hl30b
    · exact lmod_step_max hl30c hno_mid
    · exact lmod_step_lo hl31a
    · exact lmod_step_hi hl31b
    · exact lmod_step_max hl31c hno_mid
    · exact lmod_step_lo hl32a
    · exact lmod_step_hi hl32b
    · exact lmod_step_max hl32c hno_mid

/-- **COMPLETE SOUNDNESS OF `searchSmallK` (`∀ k ≥ 4`):**
    If `inA` is `k`-AP-free on `[0, k^2)` with `(delList (k*k) inA).length = k + 1`, then
    `searchSmallK k = true`! (Combined with `searchSmallK_all_false`, rules out `|B| = k + 1`
    for ALL `k ∈ {4, 5, 6, 7, 8, 9}`!) -/
theorem searchSmallK_complete {k : Nat} (hk : 4 ≤ k) {inA : Nat → Bool}
    (hfree : IsKApFreeOn k (k * k) inA)
    (hlen : (delList (k * k) inA).length = k + 1) :
    searchSmallK k = true := by
  have hk2 : 2 ≤ k := by omega
  have hkk : k ≤ k * k := by
    have : k * 1 ≤ k * k := Nat.mul_le_mul_left k (by omega)
    simpa using this
  obtain ⟨b0, rest, hB, hb0, hblast, hgaps⟩ := delList_step1_bounds hk2 hkk hfree
  have hasc : IsAscFrom 0 (b0 :: rest) := hB ▸ delList_isAsc (k * k) inA
  have hrest_len : rest.length = k := by
    have h1 : (b0 :: rest).length = k + 1 := hB ▸ hlen
    simp only [List.length_cons] at h1; omega
  have htot_coll : ∀ d, 1 ≤ d → d ≤ k →
      collCount [b0 % d] (rest.map (· % d)) ≤ k + 1 - d := by
    intro d hd1 hdk
    have hcov : ∀ c < d, c ∈ uniqNat ((rest.map (· % d)).reverse ++ [b0 % d]) := by
      intro c hc
      have hmax : c + (k - 1) * d < k * k := by
        have h1 : (k - 1) * d + d = k * d := by rw [← Nat.succ_mul]; congr 1; omega
        have h2 : k * d ≤ k * k := Nat.mul_le_mul_left k hdk
        omega
      obtain ⟨j, hj, hfj⟩ := hfree c d (by omega) hmax
      have hmem : c + j * d ∈ b0 :: rest := hB ▸ mem_delList.mpr ⟨by
        have hjm : j * d ≤ (k - 1) * d := Nat.mul_le_mul_right d (by omega); omega, hfj⟩
      apply mem_uniqNat.mpr
      have hmod : (c + j * d) % d = c := by rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hc]
      rcases List.mem_cons.mp hmem with rfl | h'
      · simp [hmod]
      · apply List.mem_append_left
        exact List.mem_reverse.mpr (List.mem_map.mpr ⟨c + j * d, h', hmod⟩)
    have hge := length_ge_of_covers_range d _ hcov
    have hu := uniqNat_add_collCount [b0 % d] (rest.map (· % d))
    simp only [uniqNat, List.not_mem_nil, ↓reduceIte, List.length_cons, List.length_nil, List.length_map, hrest_len] at hu
    omega
  unfold searchSmallK
  apply List.any_eq_true.mpr
  refine ⟨b0, List.mem_range.mpr hb0, ?_⟩
  have hgoal_rew : dfsSmallK k k b0 [b0 % k] [b0 % (k - 1)] [b0 % (k - 2)]
      (if 5 ≤ k then [b0 % (k - 3)] else []) 0 0 0 0
      (if b0 % 2 = 0 then b0 + 3 else 1) (if b0 % 2 = 1 then b0 + 3 else 2)
      (if b0 % 3 = 0 then b0 + 3 else 0) (if b0 % 3 = 1 then b0 + 3 else 1)
      (if b0 % 3 = 2 then b0 + 3 else 2) =
    dfsSmallK k rest.length b0 [b0 % k] [b0 % (k - 1)] [b0 % (k - 2)]
      (if 5 ≤ k then [b0 % (k - 3)] else []) 0 0 0 0
      (if b0 % 2 = 0 then b0 + 3 else 1) (if b0 % 2 = 1 then b0 + 3 else 2)
      (if b0 % 3 = 0 then b0 + 3 else 0) (if b0 % 3 = 1 then b0 + 3 else 1)
      (if b0 % 3 = 2 then b0 + 3 else 2) :=
    congrArg (fun r => dfsSmallK k r b0 [b0 % k] [b0 % (k - 1)] [b0 % (k - 2)]
      (if 5 ≤ k then [b0 % (k - 3)] else []) 0 0 0 0
      (if b0 % 2 = 0 then b0 + 3 else 1) (if b0 % 2 = 1 then b0 + 3 else 2)
      (if b0 % 3 = 0 then b0 + 3 else 0) (if b0 % 3 = 1 then b0 + 3 else 1)
      (if b0 % 3 = 2 then b0 + 3 else 2)) hrest_len.symm
  rw [hgoal_rew]
  apply dfsSmallK_walk_sound hk hfree hB rest b0 [b0 % k] [b0 % (k - 1)] [b0 % (k - 2)] (if 5 ≤ k then [b0 % (k - 3)] else [])
    0 0 0 0
    (if b0 % 2 = 0 then b0 + 3 else 1) (if b0 % 2 = 1 then b0 + 3 else 2)
    (if b0 % 3 = 0 then b0 + 3 else 0) (if b0 % 3 = 1 then b0 + 3 else 1) (if b0 % 3 = 2 then b0 + 3 else 2)
  · exact hasc
  · intro x hx; exact hx
  · intro x hx hgt; rcases List.mem_cons.mp hx with rfl | h'; omega; exact h'
  · exact hgaps
  · exact hblast
  · exact List.mem_cons_self ..
  · exact List.mem_cons_self ..
  · exact List.mem_cons_self ..
  · intro hk5; simp [hk5]
  · have := htot_coll k (by omega) (Nat.le_refl k); omega
  · have := htot_coll (k - 1) (by omega) (by omega); omega
  · have := htot_coll (k - 2) (by omega) (by omega); omega
  · intro hk5; simp only [hk5, ↓reduceIte]; have := htot_coll (k - 3) (by omega) (by omega); omega
  · by_cases h : b0 % 2 = 0 <;> simp [h] <;> omega
  · by_cases h : b0 % 2 = 0 <;> simp [h]
  · intro x hx hxle hxm
    have hxb0 : x = b0 := by
      rcases List.mem_cons.mp hx with rfl | h'; rfl; have := isAscFrom_mem_ge hasc.2 x h'; omega
    subst hxb0; simp [hxm]
  · by_cases h : b0 % 2 = 1 <;> simp [h] <;> omega
  · by_cases h : b0 % 2 = 1 <;> simp [h]
  · intro x hx hxle hxm
    have hxb0 : x = b0 := by
      rcases List.mem_cons.mp hx with rfl | h'; rfl; have := isAscFrom_mem_ge hasc.2 x h'; omega
    subst hxb0; simp [hxm]
  · by_cases h : b0 % 3 = 0 <;> simp [h] <;> omega
  · by_cases h : b0 % 3 = 0 <;> simp [h]
  · intro x hx hxle hxm
    have hxb0 : x = b0 := by
      rcases List.mem_cons.mp hx with rfl | h'; rfl; have := isAscFrom_mem_ge hasc.2 x h'; omega
    subst hxb0; simp [hxm]
  · by_cases h : b0 % 3 = 1 <;> simp [h] <;> omega
  · by_cases h : b0 % 3 = 1 <;> simp [h]
  · intro x hx hxle hxm
    have hxb0 : x = b0 := by
      rcases List.mem_cons.mp hx with rfl | h'; rfl; have := isAscFrom_mem_ge hasc.2 x h'; omega
    subst hxb0; simp [hxm]
  · by_cases h : b0 % 3 = 2 <;> simp [h] <;> omega
  · by_cases h : b0 % 3 = 2 <;> simp [h]
  · intro x hx hxle hxm
    have hxb0 : x = b0 := by
      rcases List.mem_cons.mp hx with rfl | h'; rfl; have := isAscFrom_mem_ge hasc.2 x h'; omega
    subst hxb0; simp [hxm]

/-- **COMPLETE ALL-`k ≥ 4` DOUBLE-SUBTRACTION SQUARE-BLOCK THEOREM (`∀ k ≥ 4`):**
    For EVERY `k ≥ 4` and EVERY `k`-AP-free subset `A ⊆ [0, k^2)`:
      `countOn (k * k) inA + k + 2 ≤ k * k`! -/
theorem all_k_ge_4_square_block_double_sub (k : Nat) (hk : 4 ≤ k)
    (inA : Nat → Bool) (hfree : IsKApFreeOn k (k * k) inA) :
    countOn (k * k) inA + k + 2 ≤ k * k := by
  by_cases hk10 : 10 ≤ k
  · exact gap_slack_quadratic_threshold k 1 (by omega) inA hfree
  · have hcomp := countOn_add_delList (k * k) inA
    suffices hB : k + 2 ≤ (delList (k * k) inA).length by omega
    have hge1 : k + 1 ≤ (delList (k * k) inA).length := by
      have h0 := gap_slack_quadratic_threshold k 0 (by omega) inA hfree
      omega
    by_cases heq : (delList (k * k) inA).length = k + 1
    · exfalso
      have htrue := searchSmallK_complete hk hfree heq
      rcases searchSmallK_all_false with ⟨h4, h5, h6, h7, h8, h9⟩
      have hcases : k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8 ∨ k = 9 := by omega
      rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl
      · rw [h4] at htrue; exact nomatch htrue
      · rw [h5] at htrue; exact nomatch htrue
      · rw [h6] at htrue; exact nomatch htrue
      · rw [h7] at htrue; exact nomatch htrue
      · rw [h8] at htrue; exact nomatch htrue
      · rw [h9] at htrue; exact nomatch htrue
    · omega

/-- **COMPLETE ALL-`k ≥ 4`, ALL-`N` TWO-SCALE DOUBLE-SUBTRACTION THEOREM:**
    For EVERY `k ≥ 4`, EVERY `N : Nat`, and EVERY `k`-AP-free subset `A ⊆ [0, N)`:
      `countOn N inA + N / k + 2 * (N / (k * k)) ≤ N`! -/
theorem all_k_ge_4_two_scale_double_sub (k N : Nat) (hk : 4 ≤ k)
    (inA : Nat → Bool) (hfree : IsKApFreeOn k N inA) :
    countOn N inA + N / k + 2 * (N / (k * k)) ≤ N :=
  two_scale_lift_from_square_block k 2 (by omega)
    (fun f hf => all_k_ge_4_square_block_double_sub k hk f hf) N inA hfree

/-- **UNBOUNDED-`e` ALL-`N` TWO-SCALE `Ω(√k)` LIFT:**
    Whenever `10 * e * e + 11 * e + 9 ≤ 3 * k`, EVERY `k`-AP-free subset `A ⊆ [0, N)` satisfies
      `countOn N inA + N / k + (e + 1) * (N / (k * k)) ≤ N`! -/
theorem all_k_unbounded_sqrt_two_scale (k e N : Nat) (hth : 10 * e * e + 11 * e + 9 ≤ 3 * k)
    (inA : Nat → Bool) (hfree : IsKApFreeOn k N inA) :
    countOn N inA + N / k + (e + 1) * (N / (k * k)) ≤ N :=
  two_scale_lift_from_square_block k (e + 1) (by omega)
    (fun f hf => gap_slack_quadratic_threshold k e hth f hf) N inA hfree

/-! ### Part 4: Universal All-Prime Square-Block Lower Bound & Saturation Sandwich -/

/-- Prime square-grid witness `S_p = {x < p^2 : x / p < p - 1 ∧ x % p < p - 1}` in `ℤ`. -/
def primeSquareWitness (p x : Nat) : Bool :=
  decide (x / p < p - 1) && decide (x % p < p - 1)

/-- **UNIVERSAL ALL-PRIME SQUARE-BLOCK SANDWICH & SATURATION THEOREM (`∀ p prime`):**
    For EVERY prime `p`:
    1. `primeSquareWitness p` is `p`-AP-free on `[0, p^2) ⊂ ℤ`!
    2. `countOn (p * p) (primeSquareWitness p) = (p - 1) * (p - 1)` EXACTLY!
    3. `primeSquareWitness p` is MAXIMAL `p`-AP-free in `[0, p^2)`: adding ANY `y < p^2` with
       `primeSquareWitness p y = false` creates a `p`-AP inside `[0, p^2)`!
    4. Combined with `gap_slack_quadratic_threshold`, for EVERY `e` with `10*e^2 + 11*e + 9 ≤ 3*p`,
       `(p - 1)^2 ≤ r_p(p^2) ≤ p^2 - p - (e + 1)`! -/
theorem prime_square_block_sandwich {p : Nat} (hp : PrimeMod p) :
    IsKApFreeOn p (p * p) (primeSquareWitness p) ∧
    countOn (p * p) (primeSquareWitness p) = (p - 1) * (p - 1) ∧
    (∀ y < p * p, primeSquareWitness p y = false →
      ¬ IsKApFreeOn p (p * p) (fun x => if x = y then true else primeSquareWitness p x)) := by
  have hp2 : 2 ≤ p := hp.ge_two
  have hp_pos : 0 < p := primeMod_pos hp
  refine ⟨?_, ?_, ?_⟩
  · -- (1) `primeSquareWitness p` is `p`-AP-free on `[0, p^2)`!
    intro a d hd hmax
    by_cases hdvd : d % p = 0
    · -- `p ∣ d`: since `d > 0` and `a + (p - 1)*d < p^2`, we must have `d = p` and `a < p`!
      have hd_ge : p ≤ d := by
        have hq : d = p * (d / p) := by have := Nat.div_add_mod d p; rw [hdvd] at this; omega
        have hqp : 1 ≤ d / p := by
          by_cases h0 : d / p = 0
          · rw [h0, Nat.mul_zero] at hq; omega
          · exact Nat.pos_of_ne_zero h0
        have : p * 1 ≤ p * (d / p) := Nat.mul_le_mul_left p hqp
        omega
      -- Take `j = p - 1`: `(a + (p - 1)*d) / p ≥ p - 1`!
      refine ⟨p - 1, by omega, ?_⟩
      have hge : (p - 1) * p ≤ a + (p - 1) * d := by
        have : (p - 1) * p ≤ (p - 1) * d := Nat.mul_le_mul_left (p - 1) hd_ge
        omega
      have hdiv : p - 1 ≤ (a + (p - 1) * d) / p := by
        have h1 := Nat.div_le_div_right (c := p) hge
        rwa [Nat.mul_div_cancel _ hp_pos] at h1
      unfold primeSquareWitness
      have hnot : ¬ ((a + (p - 1) * d) / p < p - 1) := by omega
      simp [hnot]
    · -- `p ∤ d`: solve `a + j * d ≡ p - 1 (mod p)` via `primeMod_exists_inv`!
      obtain ⟨inv, _, hinv⟩ := primeMod_exists_inv hp (a := d) hdvd
      let target := (p - 1 + (p - a % p)) % p
      let j := inv * target % p
      refine ⟨j, Nat.mod_lt _ hp_pos, ?_⟩
      have hhit : (a + j * d) % p = p - 1 := by
        have h1 : (j * d) % p = target % p := by
          simp only [j]
          rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, Nat.mul_comm (inv * target),
              ← Nat.mul_assoc, Nat.mul_mod, hinv, Nat.one_mul, Nat.mod_mod]
        rw [Nat.add_mod, h1, Nat.mod_mod]
        have halt : a % p < p := Nat.mod_lt _ hp_pos
        have hsum : a % p + (p - 1 + (p - a % p)) = p + (p - 1) := by omega
        rw [Nat.add_mod_mod, hsum, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
      unfold primeSquareWitness
      have hnot : ¬ ((a + j * d) % p < p - 1) := by omega
      simp [hnot]
  · -- (2) Exact count `(p - 1)^2`
    unfold countOn primeSquareWitness
    have hrange_add : ∀ a b : Nat, List.range (a + b) = List.range a ++ (List.range b).map (fun j => a + j) := by
      intro a b; induction b with
      | zero => simp
      | succ b ihb =>
        rw [Nat.add_succ, List.range_succ, ihb, List.range_succ, List.map_append, List.map_singleton, List.append_assoc]
    have hblk : ∀ q : Nat,
        (((List.range p).map (fun r => q * p + r)).filter
          (fun x => decide (x / p < p - 1) && decide (x % p < p - 1))).length =
        if q < p - 1 then p - 1 else 0 := by
      intro q
      have hgo : ∀ m : Nat, m ≤ p →
          (((List.range m).map (fun r => q * p + r)).filter
            (fun x => decide (x / p < p - 1) && decide (x % p < p - 1))).length =
          if q < p - 1 then min m (p - 1) else 0 := by
        intro m; induction m with
        | zero => intro _; simp
        | succ m ihm =>
          intro hm
          rw [List.range_succ, List.map_append, List.filter_append, List.length_append, ihm (by omega)]
          simp only [List.map_singleton, List.filter_cons, List.filter_nil]
          have hd : (q * p + m) / p = q := by
            rw [Nat.add_comm, Nat.add_mul_div_right _ _ hp_pos, Nat.div_eq_of_lt (by omega), Nat.zero_add]
          have hmd : (q * p + m) % p = m := by
            rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
          rw [hd, hmd]
          by_cases hq : q < p - 1 <;> by_cases hmlt : m < p - 1 <;> simp [hq, hmlt] <;> omega
      have h := hgo p (Nat.le_refl p)
      have hmin : min p (p - 1) = p - 1 := by omega
      rwa [hmin] at h
    have houter : ∀ m : Nat, m ≤ p →
        ((List.range (m * p)).filter (fun x => decide (x / p < p - 1) && decide (x % p < p - 1))).length =
        min m (p - 1) * (p - 1) := by
      intro m; induction m with
      | zero => intro _; simp
      | succ m ihm =>
        intro hm
        have hmul : (m + 1) * p = m * p + p := by rw [Nat.add_mul, Nat.one_mul]
        rw [hmul, hrange_add, List.filter_append, List.length_append, ihm (by omega), hblk m]
        by_cases hmlt : m < p - 1
        · have h1 : min m (p - 1) = m := by omega
          have h2 : min (m + 1) (p - 1) = m + 1 := by omega
          simp only [hmlt, ↓reduceIte, h1, h2, Nat.succ_mul]
        · have h1 : min m (p - 1) = p - 1 := by omega
          have h2 : min (m + 1) (p - 1) = p - 1 := by omega
          simp only [hmlt, ↓reduceIte, h1, h2, Nat.add_zero]
    have h := houter p (Nat.le_refl p)
    have hmin : min p (p - 1) = p - 1 := by omega
    rwa [hmin] at h
  · -- (3) Maximality: adding ANY `y < p^2` outside `S_p` creates a step-1, step-`p`, or step-`(p+1)` `p`-AP!
    intro y hy hyf hfree_ext
    unfold primeSquareWitness at hyf
    have hq_lt : y / p < p := Nat.div_lt_of_lt_mul hy
    have hr_lt : y % p < p := Nat.mod_lt y hp_pos
    have hy_eq : y = (y / p) * p + y % p := by have := Nat.div_add_mod y p; rw [Nat.mul_comm] at this; omega
    by_cases hq : y / p < p - 1
    · -- `y / p < p - 1`, so `y % p = p - 1`: row `[(y/p)*p .. (y/p)*p + p - 1]` is a full step-1 `p`-AP!
      have hr_eq : y % p = p - 1 := by
        by_cases hrl : y % p < p - 1
        · simp [hq, hrl] at hyf
        · omega
      obtain ⟨j, hj, hfj⟩ := hfree_ext ((y / p) * p) 1 (by omega) (by
        have hle : (y / p + 1) * p ≤ p * p := Nat.mul_le_mul_right p hq_lt
        rw [Nat.add_mul, Nat.one_mul] at hle; omega)
      by_cases hjtop : j = p - 1
      · subst hjtop
        have heq : (y / p) * p + (p - 1) * 1 = y := by omega
        rw [heq] at hfj; simp at hfj
      · have hne : (y / p) * p + j * 1 ≠ y := by omega
        have hd : ((y / p) * p + j * 1) / p = y / p := by
          rw [Nat.mul_one, Nat.add_comm, Nat.add_mul_div_right _ _ hp_pos, Nat.div_eq_of_lt hj, Nat.zero_add]
        have hmd : ((y / p) * p + j * 1) % p = j := by
          rw [Nat.mul_one, Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hj]
        have hjlt : j < p - 1 := by omega
        simp only [hne, ↓reduceIte, primeSquareWitness, hd, hmd, hq, hjlt, decide_true, Bool.and_self] at hfj
        exact nomatch hfj
    · by_cases hr : y % p < p - 1
      · -- `y / p = p - 1` and `y % p < p - 1`: column `{y%p + j*p : j < p}` is a full step-`p` `p`-AP!
        have hq_eq : y / p = p - 1 := by omega
        rw [hq_eq] at hy_eq
        obtain ⟨j, hj, hfj⟩ := hfree_ext (y % p) p hp_pos (by
          have : (p - 1) * p + p = p * p := by rw [← Nat.succ_mul]; congr 1; omega
          omega)
        by_cases hjtop : j = p - 1
        · subst hjtop
          have heq : y % p + (p - 1) * p = y := by omega
          rw [heq] at hfj; simp at hfj
        · have hne : y % p + j * p ≠ y := by
            have hlt : j * p + p ≤ (p - 1) * p := by
              have h1 : j + 1 ≤ p - 1 := by omega
              have h2 := Nat.mul_le_mul_right p h1
              rwa [Nat.add_mul, Nat.one_mul] at h2
            omega
          have hd : (y % p + j * p) / p = j := by
            rw [Nat.add_mul_div_right _ _ hp_pos, Nat.div_eq_of_lt hr_lt, Nat.zero_add]
          have hmd : (y % p + j * p) % p = y % p := by
            rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hr_lt]
          have hjlt : j < p - 1 := by omega
          simp only [hne, ↓reduceIte, primeSquareWitness, hd, hmd, hjlt, hr, decide_true, Bool.and_self] at hfj
          exact nomatch hfj
      · -- Corner `y = (p - 1) * p + (p - 1) = p^2 - 1`: main diagonal `{j * (p + 1) : j < p}` is a full step-`(p+1)` `p`-AP!
        have hq_eq : y / p = p - 1 := by omega
        have hr_eq : y % p = p - 1 := by omega
        rw [hq_eq, hr_eq] at hy_eq
        obtain ⟨j, hj, hfj⟩ := hfree_ext 0 (p + 1) (by omega) (by
          have : (p - 1) * (p + 1) + 1 = p * p := by
            have h1 : (p - 1) * (p + 1) = (p - 1) * p + (p - 1) := by rw [Nat.mul_add, Nat.mul_one]
            have h2 : (p - 1) * p + p = p * p := by rw [← Nat.succ_mul]; congr 1; omega
            omega
          omega)
        by_cases hjtop : j = p - 1
        · subst hjtop
          have heq : 0 + (p - 1) * (p + 1) = y := by
            rw [Nat.zero_add, Nat.mul_add, Nat.mul_one]; omega
          rw [heq] at hfj; simp at hfj
        · have hne : 0 + j * (p + 1) ≠ y := by
            rw [Nat.zero_add, Nat.mul_add, Nat.mul_one]
            have hle : j * p ≤ (p - 1) * p := Nat.mul_le_mul_right p (by omega)
            omega
          have hrew : 0 + j * (p + 1) = j + j * p := by rw [Nat.zero_add, Nat.mul_add, Nat.mul_one, Nat.add_comm]
          have hd : (0 + j * (p + 1)) / p = j := by
            rw [hrew, Nat.add_mul_div_right _ _ hp_pos, Nat.div_eq_of_lt hj, Nat.zero_add]
          have hmd : (0 + j * (p + 1)) % p = j := by
            rw [hrew, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hj]
          have hjlt : j < p - 1 := by omega
          simp only [hne, ↓reduceIte, primeSquareWitness, hd, hmd, hjlt, decide_true, Bool.and_self] at hfj
          exact nomatch hfj

end M04Frontier.UniversalGapSlack
