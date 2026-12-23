/-
SPDX-License-Identifier: Apache-2.0
Copyright (c) 2026 Alexander Stephen Donahue
Author: Alexander Stephen Donahue (Independent Researcher, Spokane, WA, USA)
ORCID: 0009-0006-8168-9648

M04Frontier — Module 2 (`M04`, `F04`, `B18`, `B20`, `OP-11`, `OP-14`, `OP-21`, `S4`):
UNCONDITIONAL ALL-ORDER GOWERS SEPARATION (`U^d < U^{d+1} = 1` ∀ d ≥ 1),
4-LEVEL QUARTIC HIERARCHY (`U^2 < U^3 < U^4 < U^5` ON `𝔽_2^4`),
QUANTITATIVE `U^4(𝔽_2^n)` DOUBLE-DERIVATIVE BILINEAR PHASE-GRAPH ENERGY (CONSTANT 1),
AND SKEWED 5-AP (`B18`) + `k = 5` GENERALIZED VON NEUMANN CONTROL
(ZERO MATHLIB, LEAN 4.36.0):

1. **Unconditional All-Order Strict Gowers Hierarchy Separation (`∀ d ≥ 1`, `M04`, `B20`, `S4`):**
   - Constructive `𝔽_2`-linear-dependence lemma (`f2_linear_dependence_exists`): ANY `d + 1` vectors
     in `𝔽_2^d` admit a nonempty subset whose XOR vanishes!
   - Deduces via fixed-point-free involution `ω ↦ ω ^^^ m` that for EVERY `d ≥ 1` and EVERY
     `±1`-valued phase `f : 𝔽_2^d → {-1, 1}`, `gowersCubeSum d (d + 1) f = 2^(d * (d + 2))` (`‖f‖_{U^{d+1}} = 1`).
   - For the single-point degree-`d` monomial phase `f_d(x) = (-1)^{x_0⋯x_{d-1}}`, the standard basis
     cube visits `2^d - 1` uniquely, proving `gowersCubeSum d d f_d + 2 * 2^d ≤ 2^(d * (d + 1))`
     (`‖f_d‖_{U^d} < 1 = ‖f_d‖_{U^{d+1}}` for ALL `d ≥ 1`, covering all `k = d + 2 ≥ 3`!).
2. **Exact 4-Level Quartic-Phase Separation `U^2 < U^3 < U^4 < U^5 = 1` on `𝔽_2^4`:**
   - Pure-kernel certified exact values `U^2 = 2416/4096 = 151/256`, `U^3 = 25216/65536 = 197/512`,
     `U^4 = 403456/1048576 = 197/512`, `U^5 = 1` with strict monotonicity at every single step!
3. **Unconditional Quantitative `U^4(𝔽_2^n)` Bilinear Phase-Graph Additive Energy (Sharp Constant 1):**
   - Exact Walsh–Hadamard orthogonality, Parseval, `U^2`-Walsh-4th, `U^3`-Derivative-Walsh-4th,
     and `U^4`-Double-Derivative-Walsh-4th identities on `𝔽_2^n` for ALL `n : Nat`.
   - Proves Gowers–Samorodnitsky 2-step Cauchy–Schwarz `U^3` phase-graph additive energy
     `(u3Sum n g)^3 ≤ (2^n)^9 * graphEnergy n ψ`, then lifts via exact 3rd-power Jensen across
     `h_1 ∈ 𝔽_2^n` to the **M04 `U^4` Bilinear Phase-Graph Energy Theorem (constant 1)**:
       `(u4Sum n f)^3 ≤ (2^n)^11 * ∑_{h_1} graphEnergy n (φ h_1)`!
   - Proves exact `S_3`-symmetry of the 3rd discrete phase derivative across all 6 permutations of `(h_1, h_2, h_3)`.
4. **Unconditional `M04` Generalized von Neumann for 5-APs and Skewed Complexity-3 5-Term Patterns (`B18`):**
   - Proves exact 4-step Cauchy–Schwarz / Gowers `U^4` control on `ℤ/Nℤ` for ALL `N` coprime to `6`
     (5-APs) and ALL `N` coprime to `30` (skewed non-palindromic `(x, x+d, x+2d, x+3d, x+5d)`).

Zero `sorry`, zero `admit`, zero `native_decide`, zero Mathlib.
-/

namespace M04Frontier.GowersU4AndAllOrder

private theorem two_pow_int_pos (k : Nat) : (0 : Int) < (2 : Int) ^ k := by
  induction k with
  | zero => omega
  | succ k ih => rw [Int.pow_succ]; omega

private theorem int_mul_self_nonneg (x : Int) : 0 ≤ x * x := by
  by_cases h : 0 ≤ x
  · exact Int.mul_nonneg h h
  · have hn : 0 ≤ -x := by omega
    have h2 : 0 ≤ (-x) * (-x) := Int.mul_nonneg hn hn
    have heq : (-x) * (-x) = x * x := by grind
    omega

private theorem div_two_xor (a b : Nat) : (a ^^^ b) / 2 = (a / 2) ^^^ (b / 2) := by
  apply Nat.eq_of_testBit_eq; intro k
  rw [Nat.testBit_div_two, Nat.testBit_xor, Nat.testBit_xor, Nat.testBit_div_two, Nat.testBit_div_two]

private theorem mod_two_xor (a b : Nat) : (a ^^^ b) % 2 = (a % 2) ^^^ (b % 2) := by
  have hb : ∀ x : Nat, x % 2 = if x.testBit 0 then 1 else 0 := fun x => by
    rw [Nat.testBit_zero]; by_cases h : x % 2 = 1 <;> simp [h]; omega
  rw [hb (a ^^^ b), hb a, hb b, Nat.testBit_xor]
  cases a.testBit 0 <;> cases b.testBit 0 <;> decide

private theorem xor_and_distrib_right (a b c : Nat) : (a ^^^ b) &&& c = (a &&& c) ^^^ (b &&& c) := by
  apply Nat.eq_of_testBit_eq; intro k
  simp only [Nat.testBit_and, Nat.testBit_xor]
  cases a.testBit k <;> cases b.testBit k <;> cases c.testBit k <;> rfl

private theorem and_xor_distrib_left (a b c : Nat) : a &&& (b ^^^ c) = (a &&& b) ^^^ (a &&& c) := by
  apply Nat.eq_of_testBit_eq; intro k
  simp only [Nat.testBit_and, Nat.testBit_xor]
  cases a.testBit k <;> cases b.testBit k <;> cases c.testBit k <;> rfl

private theorem testBit_add_two_pow_lt (n x k : Nat) (hk : k < n) :
    (2 ^ n + x).testBit k = x.testBit k := by
  rw [Nat.testBit, Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow]
  have hdiv : 2 ^ n = 2 ^ (n - k) * 2 ^ k := by
    rw [← Nat.pow_add]; congr 1; omega
  have h2dvd : 2 ∣ 2 ^ (n - k) := by
    have hs : n - k = (n - k - 1) + 1 := by omega
    rw [hs, Nat.pow_succ]; exact Nat.dvd_mul_left 2 _
  obtain ⟨q, hq⟩ := h2dvd
  have hadd : (2 ^ n + x) / 2 ^ k = 2 * q + x / 2 ^ k := by
    rw [hdiv, hq, Nat.add_comm, Nat.add_mul_div_right _ _ (Nat.pow_pos (by omega)), Nat.add_comm]
  rw [hadd]
  have hm : (2 * q + x / 2 ^ k) % 2 = (x / 2 ^ k) % 2 := by omega
  have h1 : ∀ u : Nat, (1 &&& u) = u % 2 := fun u => by
    apply Nat.eq_of_testBit_eq; intro i
    cases i with
    | zero => simp [Nat.testBit_zero]
    | succ i =>
      rw [Nat.testBit_and]
      have h0 : (1 : Nat).testBit (i + 1) = false :=
        Nat.testBit_lt_two_pow (by have : 2 ^ 1 ≤ 2 ^ (i + 1) := Nat.pow_le_pow_right (by omega) (by omega); omega)
      have h2 : (u % 2).testBit (i + 1) = false :=
        Nat.testBit_lt_two_pow (by have : u % 2 < 2 := Nat.mod_lt u (by omega); have : 2 ^ 1 ≤ 2 ^ (i + 1) := Nat.pow_le_pow_right (by omega) (by omega); omega)
      rw [h0, h2]; rfl
  rw [h1, h1, hm]

private def parityPCount (d : Nat) : List Nat → Nat → Nat
  | [], _ => 0
  | x :: xs, k => (if k % 2 = 1 && !(x < 2 ^ d) then 1 else 0) + parityPCount d xs (k / 2)


/-! ### Part 1: Exact `Nat` Finite Sums & `𝔽_2^n` Bitwise XOR Primitives -/

def sumRange : Nat → (Nat → Int) → Int
  | 0, _ => 0
  | n + 1, f => sumRange n f + f n

theorem sumRange_congr {n : Nat} {f g : Nat → Int} (h : ∀ i < n, f i = g i) :
    sumRange n f = sumRange n g := by
  induction n with
  | zero => rfl
  | succ k ih =>
    simp only [sumRange, ih (fun i hi => h i (by omega)), h k (Nat.lt_succ_self k)]

theorem sumRange_zero (n : Nat) : sumRange n (fun _ => 0) = 0 := by
  induction n with
  | zero => rfl
  | succ k ih => simp [sumRange, ih]

theorem sumRange_const (n : Nat) (c : Int) : sumRange n (fun _ => c) = (n : Int) * c := by
  induction n with
  | zero => simp [sumRange]
  | succ k ih =>
    simp only [sumRange, ih, Int.natCast_succ, Int.add_mul, Int.one_mul]

theorem sumRange_add (n : Nat) (f g : Nat → Int) :
    sumRange n (fun i => f i + g i) = sumRange n f + sumRange n g := by
  induction n with
  | zero => simp [sumRange]
  | succ k ih => simp only [sumRange, ih]; omega

theorem sumRange_sub (n : Nat) (f g : Nat → Int) :
    sumRange n (fun i => f i - g i) = sumRange n f - sumRange n g := by
  induction n with
  | zero => simp [sumRange]
  | succ k ih => simp only [sumRange, ih]; omega

theorem sumRange_mul_left (n : Nat) (c : Int) (f : Nat → Int) :
    sumRange n (fun i => c * f i) = c * sumRange n f := by
  induction n with
  | zero => simp [sumRange]
  | succ k ih => simp only [sumRange, ih, Int.mul_add]

theorem sumRange_mul_right (n : Nat) (f : Nat → Int) (c : Int) :
    sumRange n (fun i => f i * c) = sumRange n f * c := by
  induction n with
  | zero => simp [sumRange]
  | succ k ih => simp only [sumRange, ih, Int.add_mul]

theorem sumRange_swap (m n : Nat) (f : Nat → Nat → Int) :
    sumRange m (fun i => sumRange n (fun j => f i j)) =
    sumRange n (fun j => sumRange m (fun i => f i j)) := by
  induction m with
  | zero => simp only [sumRange]; exact (sumRange_zero n).symm
  | succ k ih => simp only [sumRange, ih, sumRange_add]

theorem sumRange_le {n : Nat} {f g : Nat → Int} (h : ∀ i < n, f i ≤ g i) :
    sumRange n f ≤ sumRange n g := by
  induction n with
  | zero => exact Int.le_refl 0
  | succ k ih =>
    simp only [sumRange]
    have h1 := ih (fun i hi => h i (by omega))
    have h2 := h k (Nat.lt_succ_self k)
    omega

theorem sumRange_nonneg {n : Nat} {f : Nat → Int} (h : ∀ i < n, 0 ≤ f i) :
    0 ≤ sumRange n f := by
  have := sumRange_le (f := fun _ => 0) (g := f) h
  rwa [sumRange_zero] at this

/-- Exact integer Cauchy–Schwarz inequality on `sumRange`. -/
theorem sumRange_cauchy_schwarz (n : Nat) (a b : Nat → Int) :
    (sumRange n (fun i => a i * b i)) ^ 2 ≤
    sumRange n (fun i => a i * a i) * sumRange n (fun i => b i * b i) := by
  have hnonneg : ∀ i < n, ∀ j < n, 0 ≤ (a i * b j - a j * b i) * (a i * b j - a j * b i) :=
    fun _ _ _ _ => int_mul_self_nonneg _
  have hdbl : 0 ≤ sumRange n (fun i => sumRange n (fun j =>
      (a i * b j - a j * b i) * (a i * b j - a j * b i))) :=
    sumRange_nonneg (fun i hi => sumRange_nonneg (fun j hj => hnonneg i hi j hj))
  have hexp : sumRange n (fun i => sumRange n (fun j =>
      (a i * b j - a j * b i) * (a i * b j - a j * b i))) =
      2 * (sumRange n (fun i => a i * a i) * sumRange n (fun j => b j * b j) -
           (sumRange n (fun i => a i * b i)) ^ 2) := by
    have hterm : ∀ i j, (a i * b j - a j * b i) * (a i * b j - a j * b i) =
        ((a i * a i) * (b j * b j) + (a j * a j) * (b i * b i)) -
        2 * ((a i * b i) * (a j * b j)) := fun i j => by grind
    rw [sumRange_congr (fun i _ => sumRange_congr (fun j _ => hterm i j))]
    rw [sumRange_congr (fun i _ => sumRange_sub n _ _), sumRange_sub]
    rw [sumRange_congr (fun i _ => sumRange_add n _ _), sumRange_add]
    have h1 : sumRange n (fun i => sumRange n (fun j => (a i * a i) * (b j * b j))) =
        sumRange n (fun i => a i * a i) * sumRange n (fun j => b j * b j) := by
      rw [sumRange_congr (fun i _ => sumRange_mul_left n (a i * a i) (fun j => b j * b j)),
          sumRange_mul_right]
    have h2 : sumRange n (fun i => sumRange n (fun j => (a j * a j) * (b i * b i))) =
        sumRange n (fun i => a i * a i) * sumRange n (fun j => b j * b j) := by
      rw [sumRange_swap,
          sumRange_congr (fun j _ => sumRange_mul_left n (a j * a j) (fun i => b i * b i)),
          sumRange_mul_right]
    have h3 : sumRange n (fun i => sumRange n (fun j => 2 * ((a i * b i) * (a j * b j)))) =
        2 * (sumRange n (fun i => a i * b i)) ^ 2 := by
      rw [sumRange_congr (fun i _ => sumRange_mul_left n 2 _), sumRange_mul_left,
          sumRange_congr (fun i _ => sumRange_mul_left n (a i * b i) (fun j => a j * b j)),
          sumRange_mul_right]
      have hsq : ∀ x : Int, x * x = x ^ 2 := fun x => by simp [Int.pow_succ]
      rw [hsq]
    rw [h1, h2, h3]; omega
  omega

/-- Exact 3rd-power Jensen inequality for nonnegative integers:
    `(∑_{i < n} a_i)^3 ≤ n^2 · ∑_{i < n} a_i^3`! -/
theorem sumRange_cube_jensen (n : Nat) (a : Nat → Int) (ha : ∀ i < n, 0 ≤ a i) :
    (sumRange n a) ^ 3 ≤ ((n : Int) ^ 2) * sumRange n (fun i => a i ^ 3) := by
  have hS : 0 ≤ sumRange n a := sumRange_nonneg ha
  by_cases hS0 : sumRange n a = 0
  · rw [hS0]
    have h3 : 0 ≤ sumRange n (fun i => a i ^ 3) := by
      apply sumRange_nonneg; intro i hi
      have := ha i hi
      have : a i ^ 3 = a i * (a i * a i) := by simp [Int.pow_succ]; grind
      rw [this]
      exact Int.mul_nonneg ‹0 ≤ a i› (int_mul_self_nonneg _)
    have hn2 : (0 : Int) ≤ (n : Int) ^ 2 := by
      have : (n : Int) ^ 2 = (n : Int) * (n : Int) := by simp [Int.pow_succ]
      rw [this]; exact int_mul_self_nonneg _
    have hzero : (0 : Int) ^ 3 = 0 := by decide
    rw [hzero]
    exact Int.mul_nonneg hn2 h3
  · have hSpos : 0 < sumRange n a := by omega
    -- Step 1: `(∑ a_i)^2 ≤ n * ∑ a_i^2`
    have hcs1 := sumRange_cauchy_schwarz n (fun _ => 1) a
    have h1L : sumRange n (fun i => (1 : Int) * a i) = sumRange n a :=
      sumRange_congr (fun _ _ => Int.one_mul _)
    have h1R : sumRange n (fun _ => (1 : Int) * 1) = (n : Int) := by rw [sumRange_const]; omega
    rw [h1L, h1R] at hcs1
    -- Step 2: `(∑ a_i^2)^2 ≤ (∑ a_i) * (∑ a_i^3)` (via `a_i * a_i^2` vs `1`? No: `∑ (a_i * a_i^2)`?
    --   Even cleaner: `∑_{i,j} a_i * a_j * (a_i - a_j)^2 ≥ 0`!)
    have hcs2 : (sumRange n (fun i => a i * a i)) ^ 2 ≤
        sumRange n a * sumRange n (fun i => a i ^ 3) := by
      have hnn : 0 ≤ sumRange n (fun i => sumRange n (fun j =>
          a i * a j * ((a i - a j) * (a i - a j)))) := by
        apply sumRange_nonneg; intro i hi
        apply sumRange_nonneg; intro j hj
        exact Int.mul_nonneg (Int.mul_nonneg (ha i hi) (ha j hj)) (int_mul_self_nonneg _)
      have hexp : sumRange n (fun i => sumRange n (fun j =>
          a i * a j * ((a i - a j) * (a i - a j)))) =
          2 * (sumRange n a * sumRange n (fun i => a i ^ 3) -
               (sumRange n (fun i => a i * a i)) ^ 2) := by
        have ht : ∀ i j, a i * a j * ((a i - a j) * (a i - a j)) =
            (a i ^ 3 * a j + a i * a j ^ 3) - 2 * ((a i * a i) * (a j * a j)) := by
          intro i j
          have hc : ∀ x : Int, x ^ 3 = x * x * x := fun x => by simp [Int.pow_succ]
          rw [hc (a i), hc (a j)]; grind
        rw [sumRange_congr (fun i _ => sumRange_congr (fun j _ => ht i j))]
        rw [sumRange_congr (fun i _ => sumRange_sub n _ _), sumRange_sub]
        rw [sumRange_congr (fun i _ => sumRange_add n _ _), sumRange_add]
        have p1 : sumRange n (fun i => sumRange n (fun j => a i ^ 3 * a j)) =
            sumRange n (fun i => a i ^ 3) * sumRange n a := by
          rw [sumRange_congr (fun i _ => sumRange_mul_left n (a i ^ 3) a), sumRange_mul_right]
        have p2 : sumRange n (fun i => sumRange n (fun j => a i * a j ^ 3)) =
            sumRange n a * sumRange n (fun j => a j ^ 3) := by
          rw [sumRange_congr (fun i _ => sumRange_mul_left n (a i) (fun j => a j ^ 3)), sumRange_mul_right]
        have p3 : sumRange n (fun i => sumRange n (fun j => 2 * ((a i * a i) * (a j * a j)))) =
            2 * (sumRange n (fun i => a i * a i)) ^ 2 := by
          rw [sumRange_congr (fun i _ => sumRange_mul_left n 2 _), sumRange_mul_left,
              sumRange_congr (fun i _ => sumRange_mul_left n (a i * a i) (fun j => a j * a j)),
              sumRange_mul_right]
          have hsq : ∀ x : Int, x * x = x ^ 2 := fun x => by simp [Int.pow_succ]
          rw [hsq]
        rw [p1, p2, p3, Int.mul_comm (sumRange n (fun i => a i ^ 3)) (sumRange n a)]
        omega
      omega
    -- Combine: `(∑ a)^4 ≤ n^2 * (∑ a^2)^2 ≤ n^2 * (∑ a) * (∑ a^3)`, then cancel `∑ a > 0`!
    have h4 : (sumRange n a) ^ 4 ≤ ((n : Int) ^ 2) * (sumRange n a * sumRange n (fun i => a i ^ 3)) := by
      have hsq_le : ((sumRange n a) ^ 2) ^ 2 ≤ ((n : Int) * sumRange n (fun i => a i * a i)) ^ 2 := by
        have hL0 : 0 ≤ (sumRange n a) ^ 2 := by
          have : (sumRange n a) ^ 2 = sumRange n a * sumRange n a := by simp [Int.pow_succ]
          rw [this]; exact int_mul_self_nonneg _
        have hR0 : 0 ≤ (n : Int) * sumRange n (fun i => a i * a i) :=
          Int.le_trans hL0 hcs1
        have hmul := Int.mul_le_mul hcs1 hcs1 hL0 hR0
        simpa [Int.pow_succ] using hmul
      have hpow4 : ((sumRange n a) ^ 2) ^ 2 = (sumRange n a) ^ 4 := by simp [Int.pow_succ]; grind
      have hpowR : ((n : Int) * sumRange n (fun i => a i * a i)) ^ 2 =
          (n : Int) ^ 2 * (sumRange n (fun i => a i * a i)) ^ 2 := by simp [Int.pow_succ]; grind
      rw [hpow4, hpowR] at hsq_le
      have hn2 : (0 : Int) ≤ (n : Int) ^ 2 := by
        have : (n : Int) ^ 2 = (n : Int) * (n : Int) := by simp [Int.pow_succ]
        rw [this]; exact int_mul_self_nonneg _
      exact Int.le_trans hsq_le (Int.mul_le_mul_of_nonneg_left hcs2 hn2)
    have hfac : sumRange n a * (sumRange n a) ^ 3 ≤
        sumRange n a * (((n : Int) ^ 2) * sumRange n (fun i => a i ^ 3)) := by
      have h1 : sumRange n a * (sumRange n a) ^ 3 = (sumRange n a) ^ 4 := by simp [Int.pow_succ]; grind
      have h2 : sumRange n a * (((n : Int) ^ 2) * sumRange n (fun i => a i ^ 3)) =
          ((n : Int) ^ 2) * (sumRange n a * sumRange n (fun i => a i ^ 3)) := by grind
      rw [h1, h2]; exact h4
    exact Int.le_of_mul_le_mul_left hfac hSpos

/-- Exact product over `0..n-1`. -/
def prodRange : Nat → (Nat → Int) → Int
  | 0, _ => 1
  | n + 1, f => prodRange n f * f n

theorem prodRange_congr {n : Nat} {f g : Nat → Int} (h : ∀ i < n, f i = g i) :
    prodRange n f = prodRange n g := by
  induction n with
  | zero => rfl
  | succ k ih => simp only [prodRange, ih (fun i hi => h i (by omega)), h k (Nat.lt_succ_self k)]

theorem prodRange_const_one (n : Nat) : prodRange n (fun _ => 1) = 1 := by
  induction n with
  | zero => rfl
  | succ k ih => simp [prodRange, ih]

theorem prodRange_sign_bound {n : Nat} {f : Nat → Int}
    (hf : ∀ i < n, f i = 1 ∨ f i = -1) :
    prodRange n f = 1 ∨ prodRange n f = -1 := by
  induction n with
  | zero => left; rfl
  | succ k ih =>
    simp only [prodRange]
    rcases ih (fun i hi => hf i (by omega)) with h1 | h1 <;>
    rcases hf k (Nat.lt_succ_self k) with h2 | h2 <;>
    simp [h1, h2]

theorem prodRange_split (a b : Nat) (f : Nat → Int) :
    prodRange (a + b) f = prodRange a f * prodRange b (fun j => f (a + j)) := by
  induction b with
  | zero => simp [prodRange]
  | succ k ih =>
    rw [Nat.add_succ]
    simp only [prodRange, ih, Int.mul_assoc]

/-- Exact sum over `0..2^n - 1` invariant under bitwise XOR shift `x ↦ x ^^^ a` (for `a < 2^n`)! -/
theorem xor_lt_two_pow : ∀ (n a x : Nat), a < 2 ^ n → x < 2 ^ n → (a ^^^ x) < 2 ^ n := by
  intro n
  induction n with
  | zero =>
    intro a x ha hx
    have ha0 : a = 0 := by omega
    have hx0 : x = 0 := by omega
    subst ha0; subst hx0; decide
  | succ n ih =>
    intro a x ha hx
    have ha2 : a / 2 < 2 ^ n := by rw [Nat.pow_succ] at ha; omega
    have hx2 : x / 2 < 2 ^ n := by rw [Nat.pow_succ] at hx; omega
    have hdiv : (a ^^^ x) / 2 = (a / 2) ^^^ (x / 2) := div_two_xor a x
    have hsub : (a / 2) ^^^ (x / 2) < 2 ^ n := ih (a / 2) (x / 2) ha2 hx2
    rw [Nat.pow_succ]
    omega

theorem sumRange_split (a b : Nat) (f : Nat → Int) :
    sumRange (a + b) f = sumRange a f + sumRange b (fun j => f (a + j)) := by
  induction b with
  | zero => simp [sumRange]
  | succ k ih => rw [Nat.add_succ]; simp only [sumRange, ih]; omega

/-- Splitting `2^(n+1)` into low half `0..2^n - 1` and high half `2^n..2^(n+1)-1`. -/
theorem sumRange_two_pow_succ (n : Nat) (f : Nat → Int) :
    sumRange (2 ^ (n + 1)) f = sumRange (2 ^ n) f + sumRange (2 ^ n) (fun j => f (2 ^ n + j)) := by
  have h : 2 ^ (n + 1) = 2 ^ n + 2 ^ n := by rw [Nat.pow_succ]; omega
  rw [h, sumRange_split]

theorem prodRange_two_pow_succ (n : Nat) (f : Nat → Int) :
    prodRange (2 ^ (n + 1)) f = prodRange (2 ^ n) f * prodRange (2 ^ n) (fun j => f (2 ^ n + j)) := by
  have h : 2 ^ (n + 1) = 2 ^ n + 2 ^ n := by rw [Nat.pow_succ]; omega
  rw [h, prodRange_split]

theorem xor_add_two_pow_eq (n a j : Nat) (ha : a < 2 ^ n) (hj : j < 2 ^ n) :
    (a ^^^ (2 ^ n + j)) = 2 ^ n + (a ^^^ j) ∧
    ((2 ^ n + a) ^^^ j) = 2 ^ n + (a ^^^ j) ∧
    ((2 ^ n + a) ^^^ (2 ^ n + j)) = a ^^^ j := by
  have hor : ∀ u < 2 ^ n, 2 ^ n + u = 2 ^ n ||| u := by
    intro u hu
    apply Nat.eq_of_testBit_eq; intro k
    have h1 : ∀ x < 2 ^ n, (2 ^ n + x).testBit k = (if k = n then true else x.testBit k) := by
      intro x hx
      by_cases hkn : k < n
      · rw [testBit_add_two_pow_lt _ _ _ hkn]
        have hne : k ≠ n := by omega
        simp [hne]
      · by_cases hkeq : k = n
        · subst hkeq
          simp only [↓reduceIte]
          rw [Nat.testBit, Nat.shiftRight_eq_div_pow]
          have : (2 ^ k + x) / 2 ^ k = 1 := by
            rw [Nat.add_comm, Nat.add_div_right _ (Nat.pow_pos (by omega)), Nat.div_eq_of_lt hx]
          rw [this]; decide
        · have hgt : n + 1 ≤ k := by omega
          have hlt : 2 ^ n + x < 2 ^ k := by
            have : 2 ^ n + x < 2 ^ (n + 1) := by rw [Nat.pow_succ]; omega
            exact Nat.lt_of_lt_of_le this (Nat.pow_le_pow_right (by omega) hgt)
          have hlt2 : x < 2 ^ k := Nat.lt_of_lt_of_le hx (Nat.pow_le_pow_right (by omega) (by omega))
          rw [Nat.testBit_lt_two_pow hlt, Nat.testBit_lt_two_pow hlt2]
          simp [hkeq]
    rw [h1 u hu, Nat.testBit_or, Nat.testBit_two_pow]
    by_cases hkn : k = n
    · subst hkn; simp
    · simp [hkn, Ne.symm hkn]
  have hax : a ^^^ j < 2 ^ n := xor_lt_two_pow n a j ha hj
  refine ⟨?_, ?_, ?_⟩
  · apply Nat.eq_of_testBit_eq; intro k
    rw [hor j hj, hor (a ^^^ j) hax]
    simp only [Nat.testBit_xor, Nat.testBit_or, Nat.testBit_two_pow]
    by_cases hkn : k = n
    · subst hkn
      rw [Nat.testBit_lt_two_pow ha, Nat.testBit_lt_two_pow hj]
      simp
    · simp [Ne.symm hkn]
  · apply Nat.eq_of_testBit_eq; intro k
    rw [hor a ha, hor (a ^^^ j) hax]
    simp only [Nat.testBit_xor, Nat.testBit_or, Nat.testBit_two_pow]
    by_cases hkn : k = n
    · subst hkn
      rw [Nat.testBit_lt_two_pow ha, Nat.testBit_lt_two_pow hj]
      simp
    · simp [Ne.symm hkn]
  · apply Nat.eq_of_testBit_eq; intro k
    rw [hor a ha, hor j hj]
    simp only [Nat.testBit_xor, Nat.testBit_or, Nat.testBit_two_pow]
    by_cases hkn : k = n
    · subst hkn
      rw [Nat.testBit_lt_two_pow ha, Nat.testBit_lt_two_pow hj]
      simp
    · simp [Ne.symm hkn]

/-- **EXACT XOR TRANSLATION INVARIANCE ON `𝔽_2^n` (`∀ n, ∀ a < 2^n`):**
    `∑_{x < 2^n} f(a ^^^ x) = ∑_{x < 2^n} f(x)`. -/
theorem sumRange_xor_bijection : ∀ (n a : Nat), a < 2 ^ n →
    ∀ (f : Nat → Int), sumRange (2 ^ n) (fun x => f (a ^^^ x)) = sumRange (2 ^ n) f := by
  intro n
  induction n with
  | zero =>
    intro a ha f
    have ha0 : a = 0 := by omega
    subst ha0; simp [sumRange]
  | succ n ih =>
    intro a ha f
    rw [sumRange_two_pow_succ, sumRange_two_pow_succ]
    by_cases hlt : a < 2 ^ n
    · have h1 := ih a hlt f
      have h2 : sumRange (2 ^ n) (fun j => f (a ^^^ (2 ^ n + j))) =
          sumRange (2 ^ n) (fun j => f (2 ^ n + j)) := by
        rw [sumRange_congr (fun j hj => by rw [(xor_add_two_pow_eq n a j hlt hj).1])]
        exact ih a hlt (fun j => f (2 ^ n + j))
      rw [h1, h2]
    · let a' := a - 2 ^ n
      have ha' : a' < 2 ^ n := by rw [Nat.pow_succ] at ha; omega
      have haeq : a = 2 ^ n + a' := by omega
      rw [haeq]
      have h1 : sumRange (2 ^ n) (fun j => f ((2 ^ n + a') ^^^ j)) =
          sumRange (2 ^ n) (fun j => f (2 ^ n + j)) := by
        rw [sumRange_congr (fun j hj => by rw [(xor_add_two_pow_eq n a' j ha' hj).2.1])]
        exact ih a' ha' (fun j => f (2 ^ n + j))
      have h2 : sumRange (2 ^ n) (fun j => f ((2 ^ n + a') ^^^ (2 ^ n + j))) =
          sumRange (2 ^ n) f := by
        rw [sumRange_congr (fun j hj => by rw [(xor_add_two_pow_eq n a' j ha' hj).2.2])]
        exact ih a' ha' f
      rw [h1, h2, Int.add_comm]

/-- Fixed-point-free XOR pairing for products over `𝔽_2^s`:
    if `0 < m < 2^s` and `f (ω ^^^ m) = f ω` and `(f ω)^2 = 1` for all `ω < 2^s`,
    then `∏_{ω < 2^s} f ω = 1`! -/
theorem prodRange_xor_paired_eq_one :
    ∀ (s m : Nat), 0 < m → m < 2 ^ s →
      ∀ (f : Nat → Int),
        (∀ ω < 2 ^ s, f ω = 1 ∨ f ω = -1) →
        (∀ ω < 2 ^ s, f (ω ^^^ m) = f ω) →
        prodRange (2 ^ s) f = 1 := by
  intro s
  induction s with
  | zero => intro m hm hlt; omega
  | succ s ih =>
    intro m hm hlt f hsign hinv
    rw [prodRange_two_pow_succ]
    by_cases hmlt : m < 2 ^ s
    · -- `m` acts inside each half independently!
      have hL : prodRange (2 ^ s) f = 1 :=
        ih m hm hmlt f (fun ω hω => hsign ω (by rw [Nat.pow_succ]; omega))
          (fun ω hω => hinv ω (by rw [Nat.pow_succ]; omega))
      have hR : prodRange (2 ^ s) (fun j => f (2 ^ s + j)) = 1 := by
        apply ih m hm hmlt (fun j => f (2 ^ s + j))
        · intro j hj; exact hsign (2 ^ s + j) (by rw [Nat.pow_succ]; omega)
        · intro j hj
          have h1 := hinv (2 ^ s + j) (by rw [Nat.pow_succ]; omega)
          have h2 : (2 ^ s + j) ^^^ m = 2 ^ s + (j ^^^ m) := by
            rw [Nat.xor_comm, (xor_add_two_pow_eq s m j hmlt hj).1, Nat.xor_comm]
          rw [h2] at h1
          exact h1
      rw [hL, hR]; rfl
    · -- `m = 2^s + m'` swaps the low half and high half bijectively!
      let m' := m - 2 ^ s
      have hm' : m' < 2 ^ s := by rw [Nat.pow_succ] at hlt; omega
      have hmeq : m = 2 ^ s + m' := by omega
      -- Every element in the high half equals `f (j ^^^ m')`!
      have hR_eq : prodRange (2 ^ s) (fun j => f (2 ^ s + j)) =
          prodRange (2 ^ s) (fun j => f (j ^^^ m')) := by
        apply prodRange_congr; intro j hj
        have h1 := hinv (2 ^ s + j) (by rw [Nat.pow_succ]; omega)
        rw [hmeq, (xor_add_two_pow_eq s j m' hj hm').2.2] at h1
        exact h1.symm
      -- And `prodRange (2^s) (fun j => f (j ^^^ m')) = prodRange (2^s) f` (XOR bijection on products!)
      have hprod_bij : ∀ (k a : Nat), a < 2 ^ k → ∀ (g : Nat → Int),
          prodRange (2 ^ k) (fun j => g (j ^^^ a)) = prodRange (2 ^ k) g := by
        intro k
        induction k with
        | zero =>
          intro a ha g
          have ha0 : a = 0 := by omega
          subst ha0; simp [prodRange]
        | succ k ihk =>
          intro a ha g
          rw [prodRange_two_pow_succ, prodRange_two_pow_succ]
          by_cases halt : a < 2 ^ k
          · have p1 := ihk a halt g
            have p2 : prodRange (2 ^ k) (fun j => g ((2 ^ k + j) ^^^ a)) =
                prodRange (2 ^ k) (fun j => g (2 ^ k + j)) := by
              rw [prodRange_congr (fun j hj => by
                rw [Nat.xor_comm, (xor_add_two_pow_eq k a j halt hj).1, Nat.xor_comm])]
              exact ihk a halt (fun j => g (2 ^ k + j))
            rw [p1, p2]
          · let a' := a - 2 ^ k
            have ha' : a' < 2 ^ k := by rw [Nat.pow_succ] at ha; omega
            have haeq : a = 2 ^ k + a' := by omega
            rw [haeq]
            have p1 : prodRange (2 ^ k) (fun j => g (j ^^^ (2 ^ k + a'))) =
                prodRange (2 ^ k) (fun j => g (2 ^ k + j)) := by
              rw [prodRange_congr (fun j hj => by rw [(xor_add_two_pow_eq k j a' hj ha').1])]
              exact ihk a' ha' (fun j => g (2 ^ k + j))
            have p2 : prodRange (2 ^ k) (fun j => g ((2 ^ k + j) ^^^ (2 ^ k + a'))) =
                prodRange (2 ^ k) g := by
              rw [prodRange_congr (fun j hj => by rw [(xor_add_two_pow_eq k j a' hj ha').2.2])]
              exact ihk a' ha' g
            rw [p1, p2, Int.mul_comm]
      rw [hR_eq, hprod_bij s m' hm' f]
      rcases prodRange_sign_bound (n := 2 ^ s) (fun ω hω => hsign ω (by rw [Nat.pow_succ]; omega)) with h1 | h1 <;>
      rw [h1] <;> rfl

/-! ### Part 2: Constructive `𝔽_2`-Linear Dependence & All-Order Strict Separation `U^d < U^{d+1} = 1` -/

/-- XOR of the subset of `hs` selected by bitmask `mask`. -/
def xorSubset : List Nat → Nat → Nat
  | [], _ => 0
  | h :: hs, mask => (if mask % 2 = 1 then h else 0) ^^^ xorSubset hs (mask / 2)

theorem xorSubset_xor_mask (hs : List Nat) :
    ∀ m1 m2 : Nat, xorSubset hs (m1 ^^^ m2) = xorSubset hs m1 ^^^ xorSubset hs m2 := by
  induction hs with
  | nil => intro m1 m2; simp [xorSubset]
  | cons h tl ih =>
    intro m1 m2
    simp only [xorSubset]
    have hdiv : (m1 ^^^ m2) / 2 = (m1 / 2) ^^^ (m2 / 2) := div_two_xor m1 m2
    have hmod : (m1 ^^^ m2) % 2 = (m1 % 2) ^^^ (m2 % 2) := mod_two_xor m1 m2
    rw [hdiv, ih (m1 / 2) (m2 / 2)]
    have hb : (if (m1 ^^^ m2) % 2 = 1 then h else 0) =
        (if m1 % 2 = 1 then h else 0) ^^^ (if m2 % 2 = 1 then h else 0) := by
      rw [hmod]
      have h1 : m1 % 2 = 0 ∨ m1 % 2 = 1 := by omega
      have h2 : m2 % 2 = 0 ∨ m2 % 2 = 1 := by omega
      rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;> simp [h1, h2]
    rw [hb]
    -- Associativity & commutativity of `Nat.xor`!
    apply Nat.eq_of_testBit_eq; intro k
    simp only [Nat.testBit_xor]
    cases h.testBit k <;> cases (xorSubset tl (m1 / 2)).testBit k <;>
    cases (xorSubset tl (m2 / 2)).testBit k <;>
    cases (if m1 % 2 = 1 then h else 0).testBit k <;>
    cases (if m2 % 2 = 1 then h else 0).testBit k <;> rfl

/-- **CONSTRUCTIVE `𝔽_2`-LINEAR DEPENDENCE THEOREM (`∀ d : Nat`):**
    ANY list `hs` of `> d` vectors in `𝔽_2^d` (integers `< 2^d`) admits a nonempty bitmask
    `0 < mask < 2^(hs.length)` with `xorSubset hs mask = 0`! -/
theorem f2_linear_dependence_exists :
    ∀ (d : Nat) (hs : List Nat), d < hs.length → (∀ h ∈ hs, h < 2 ^ d) →
      ∃ mask : Nat, 0 < mask ∧ mask < 2 ^ hs.length ∧ xorSubset hs mask = 0 := by
  intro d
  induction d with
  | zero =>
    intro hs hlen hlt
    cases hs with
    | nil => simp at hlen
    | cons h tl =>
      have h0 : h = 0 := by have := hlt h (List.mem_cons_self ..); simp at this; omega
      refine ⟨1, by omega, ?_, ?_⟩
      · simp only [List.length_cons, Nat.pow_succ]
        have : 1 ≤ 2 ^ tl.length := Nat.pow_pos (by omega)
        omega
      · simp [xorSubset, h0]
        -- `xorSubset tl 0 = 0`!
        have hz : ∀ l : List Nat, xorSubset l 0 = 0 := by
          intro l; induction l with | nil => rfl | cons _ t iht => simp [xorSubset, iht]
        exact hz tl
  | succ d ih =>
    intro hs hlen hlt
    -- Check if all elements are already `< 2^d`
    by_cases hall : ∀ h ∈ hs, h < 2 ^ d
    · exact ih hs (by omega) hall
    · -- There is a first element `p` in `hs` with `p ≥ 2^d`! Split `hs = pre ++ p :: post`
      -- where every element in `pre` is `< 2^d`, and reduce `post` by XORing entries `≥ 2^d` with `p`!
      have hex_pivot : ∀ l : List Nat, (¬ ∀ h ∈ l, h < 2 ^ d) →
          ∃ pre p post, l = pre ++ p :: post ∧ (∀ h ∈ pre, h < 2 ^ d) ∧ 2 ^ d ≤ p := by
        intro l
        induction l with
        | nil => intro h; exfalso; exact h (fun _ hx => nomatch hx)
        | cons x xs ihx =>
          intro hnot
          by_cases hx : x < 2 ^ d
          · have hxs : ¬ ∀ h ∈ xs, h < 2 ^ d := fun hall' => hnot (fun h hm => by
              rcases List.mem_cons.mp hm with rfl | h'
              · exact hx
              · exact hall' h h')
            obtain ⟨pre, p, post, heq, hpre, hp⟩ := ihx hxs
            refine ⟨x :: pre, p, post, by simp [heq], ?_, hp⟩
            intro h hm; rcases List.mem_cons.mp hm with rfl | h'
            · exact hx
            · exact hpre h h'
          · exact ⟨[], x, xs, rfl, (fun _ hm => nomatch hm), by omega⟩
      obtain ⟨pre, p, post, hsplit, hpre_lt, hp_ge⟩ := hex_pivot hs hall
      have hp_lt : p < 2 ^ (d + 1) := hlt p (by rw [hsplit]; simp)
      let p' := p - 2 ^ d
      have hp'_lt : p' < 2 ^ d := by rw [Nat.pow_succ] at hp_lt; omega
      have hpeq : p = 2 ^ d + p' := by omega
      -- Eliminate top bit from `post`: map `x ↦ if x < 2^d then x else x ^^^ p`
      let elimPost := post.map (fun x => if x < 2 ^ d then x else x ^^^ p)
      let reduced := pre ++ elimPost
      have hred_len : d < reduced.length := by
        have hs_len : hs.length = pre.length + 1 + post.length := by rw [hsplit]; simp; omega
        have hr_len : reduced.length = pre.length + post.length := by simp [reduced, elimPost]
        omega
      have hred_lt : ∀ h ∈ reduced, h < 2 ^ d := by
        intro h hm
        simp only [reduced, List.mem_append] at hm
        rcases hm with h1 | h2
        · exact hpre_lt h h1
        · simp only [elimPost, List.mem_map] at h2
          rcases h2 with ⟨x, hx, rfl⟩
          by_cases hxlt : x < 2 ^ d
          · simp [hxlt]
          · simp only [hxlt, ↓reduceIte]
            have hx_lt2 : x < 2 ^ (d + 1) := hlt x (by rw [hsplit]; simp [hx])
            let x' := x - 2 ^ d
            have hx'_lt : x' < 2 ^ d := by rw [Nat.pow_succ] at hx_lt2; omega
            have hxeq : x = 2 ^ d + x' := by omega
            rw [hxeq, hpeq, (xor_add_two_pow_eq d x' p' hx'_lt hp'_lt).2.2]
            exact xor_lt_two_pow d x' p' hx'_lt hp'_lt
      obtain ⟨rmask, hrm_pos, hrm_lt, hrm_zero⟩ := ih reduced hred_len hred_lt
      -- Helper: split `xorSubset (l1 ++ l2) m`
      have hxor_app : ∀ (l1 l2 : List Nat) (m : Nat),
          xorSubset (l1 ++ l2) m = xorSubset l1 (m % 2 ^ l1.length) ^^^ xorSubset l2 (m / 2 ^ l1.length) := by
        intro l1
        induction l1 with
        | nil => intro l2 m; simp [xorSubset]
        | cons a t iht =>
          intro l2 m
          simp only [List.cons_append, xorSubset, List.length_cons, Nat.pow_succ]
          have h1 : (m % (2 ^ t.length * 2)) % 2 = m % 2 := by
            have hdvd : 2 ∣ 2 ^ t.length * 2 := Nat.dvd_mul_left 2 (2 ^ t.length)
            exact Nat.mod_mod_of_dvd m hdvd
          have h2 : (m % (2 ^ t.length * 2)) / 2 = (m / 2) % 2 ^ t.length :=
            Nat.mod_mul_left_div_self m 2 (2 ^ t.length)
          have h3 : (m / 2) / 2 ^ t.length = m / (2 ^ t.length * 2) := by
            rw [Nat.div_div_eq_div_mul, Nat.mul_comm]
          simp only [h1, h2, iht l2 (m / 2), h3, Nat.xor_assoc]
      -- Compute parity of how many `p`-XORs were used in `elimPost` under `m2 = rmask / 2^pre.length`!
      let m1 := rmask % 2 ^ pre.length
      let m2 := rmask / 2 ^ pre.length
      have helim_eval : ∀ (l : List Nat) (m : Nat),
          xorSubset (l.map (fun x => if x < 2 ^ d then x else x ^^^ p)) m =
          xorSubset l m ^^^ (if parityPCount d l m % 2 = 1 then p else 0) := by
        intro l
        induction l with
        | nil => intro m; simp [xorSubset, parityPCount]
        | cons x xs ihxs =>
          intro m
          simp only [List.map_cons, xorSubset, parityPCount]
          rw [ihxs (m / 2)]
          by_cases hm : m % 2 = 1 <;> by_cases hx : x < 2 ^ d
          · simp [hm, hx, Nat.xor_assoc]
          · simp [hm, hx]
            have hpar : parityPCount d xs (m / 2) % 2 = 0 ∨ parityPCount d xs (m / 2) % 2 = 1 := by omega
            rcases hpar with h0 | h1
            · have h1m : (1 + parityPCount d xs (m / 2)) % 2 = 1 := by omega
              simp [h0, h1m]
              apply Nat.eq_of_testBit_eq; intro k
              simp only [Nat.testBit_xor]
              cases x.testBit k <;> cases p.testBit k <;> cases (xorSubset xs (m / 2)).testBit k <;> rfl
            · have h0m : (1 + parityPCount d xs (m / 2)) % 2 = 0 := by omega
              simp [h1, h0m]
              apply Nat.eq_of_testBit_eq; intro k
              simp only [Nat.testBit_xor]
              cases x.testBit k <;> cases p.testBit k <;> cases (xorSubset xs (m / 2)).testBit k <;> rfl
          · simp [hm]
          · simp [hm]
      let bitP := parityPCount d post m2 % 2
      let mask := m1 + bitP * 2 ^ pre.length + m2 * 2 ^ (pre.length + 1)
      have hm1_lt : m1 < 2 ^ pre.length := Nat.mod_lt _ (Nat.pow_pos (by omega))
      have hm2_lt : m2 < 2 ^ post.length := by
        have hr_len : reduced.length = pre.length + post.length := by simp [reduced, elimPost]
        rw [hr_len, Nat.pow_add] at hrm_lt
        exact Nat.div_lt_of_lt_mul hrm_lt
      have hbitP_le : bitP ≤ 1 := by simp only [bitP]; omega
      refine ⟨mask, ?_, ?_, ?_⟩
      · -- `0 < mask` since `0 < rmask = m1 + m2 * 2^pre.length`
        have hrm_eq : rmask = m1 + m2 * 2 ^ pre.length := by
          have := Nat.div_add_mod rmask (2 ^ pre.length)
          change 2 ^ pre.length * m2 + m1 = rmask at this
          rw [Nat.mul_comm] at this; omega
        by_cases hm1 : 0 < m1
        · simp only [mask]; omega
        · have hm2_pos : 0 < m2 := by
            by_cases h0 : m2 = 0
            · rw [h0, Nat.zero_mul, Nat.add_zero] at hrm_eq
              exfalso; omega
            · exact Nat.pos_of_ne_zero h0
          have hpow : 0 < 2 ^ (pre.length + 1) := Nat.pow_pos (by omega)
          have hmul : 1 ≤ m2 * 2 ^ (pre.length + 1) := Nat.mul_pos hm2_pos hpow
          simp only [mask]; omega
      · -- `mask < 2 ^ hs.length`
        have hs_len : hs.length = pre.length + 1 + post.length := by rw [hsplit]; simp; omega
        rw [hs_len, Nat.pow_add, Nat.pow_succ]
        have h1 : m1 + bitP * 2 ^ pre.length < 2 ^ pre.length * 2 := by
          have hb : bitP = 0 ∨ bitP = 1 := by omega
          rcases hb with hb | hb <;> rw [hb] <;> omega
        have h2 : m2 + 1 ≤ 2 ^ post.length := hm2_lt
        have h3 : (m2 + 1) * (2 ^ pre.length * 2) ≤ 2 ^ post.length * (2 ^ pre.length * 2) :=
          Nat.mul_le_mul_right _ h2
        rw [Nat.add_mul, Nat.one_mul] at h3
        have hcomm : 2 ^ post.length * (2 ^ pre.length * 2) = 2 ^ pre.length * 2 * 2 ^ post.length :=
          Nat.mul_comm _ _
        have hm2_eq : m2 * 2 ^ (pre.length + 1) = m2 * (2 ^ pre.length * 2) := by rw [Nat.pow_succ]
        simp only [mask]; omega
      · -- `xorSubset hs mask = 0`!
        rw [hsplit, hxor_app pre (p :: post) mask]
        have hmask_mod : mask % 2 ^ pre.length = m1 := by
          have hre : mask = m1 + (bitP + 2 * m2) * 2 ^ pre.length := by
            simp only [mask, Nat.pow_succ]; grind
          rw [hre, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hm1_lt]
        have hmask_div : mask / 2 ^ pre.length = bitP + 2 * m2 := by
          have hre : mask = m1 + (bitP + 2 * m2) * 2 ^ pre.length := by
            simp only [mask, Nat.pow_succ]; grind
          rw [hre, Nat.add_mul_div_right _ _ (Nat.pow_pos (by omega)), Nat.div_eq_of_lt hm1_lt, Nat.zero_add]
        rw [hmask_mod, hmask_div]
        simp only [xorSubset]
        have hbmod : (bitP + 2 * m2) % 2 = bitP := by omega
        have hbdiv : (bitP + 2 * m2) / 2 = m2 := by omega
        rw [hbmod, hbdiv]
        -- Compare with `hrm_zero : xorSubset (pre ++ elimPost) rmask = 0`!
        rw [hxor_app pre elimPost rmask, helim_eval post m2] at hrm_zero
        change xorSubset pre m1 ^^^ (xorSubset post m2 ^^^ (if bitP = 1 then p else 0)) = 0 at hrm_zero
        rw [Nat.xor_comm (if bitP = 1 then p else 0) (xorSubset post m2)]
        exact hrm_zero

/-- Single cube product `∏_{ω < 2^s} f(x ^^^ xorSubset hs ω)` on `𝔽_2^d`. -/
def cubeProd (s : Nat) (f : Nat → Int) (x : Nat) (hs : List Nat) : Int :=
  prodRange (2 ^ s) (fun ω => f (x ^^^ xorSubset hs ω))

/-- Unnormalized Gowers `U^s` sum on `𝔽_2^d` (iterated over all `s` directions `hs ∈ (𝔽_2^d)^s` and `x ∈ 𝔽_2^d`):
    `gowersCubeSum d s f = ∑_{h_1,...,h_s, x < 2^d} ∏_{ω < 2^s} f(x ^^^ xorSubset [h_1,...,h_s] ω)`. -/
def gowersCubeSumAcc (d s : Nat) (f : Nat → Int) : Nat → List Nat → Int
  | 0, hs => sumRange (2 ^ d) (fun x => cubeProd s f x hs)
  | r + 1, hs => sumRange (2 ^ d) (fun h => gowersCubeSumAcc d s f r (h :: hs))

def gowersCubeSum (d s : Nat) (f : Nat → Int) : Int :=
  gowersCubeSumAcc d s f s []

theorem cubeProd_eq_one_of_dep (s : Nat) (f : Nat → Int) (x : Nat) (hs : List Nat)
    (hsign : ∀ y, f y = 1 ∨ f y = -1)
    (m : Nat) (hm_pos : 0 < m) (hm_lt : m < 2 ^ s) (hdep : xorSubset hs m = 0) :
    cubeProd s f x hs = 1 := by
  unfold cubeProd
  apply prodRange_xor_paired_eq_one s m hm_pos hm_lt
  · intro ω _; exact hsign _
  · intro ω _
    rw [xorSubset_xor_mask hs ω m, hdep, Nat.xor_zero]

/-- **UNCONDITIONAL ALL-ORDER `U^{d+1}` SATURATION ON `𝔽_2^d` (`∀ d : Nat`, `∀ f : 𝔽_2^d → {-1, 1}`):**
    Every `±1`-valued function on `𝔽_2^d` has degree `≤ d`, hence `‖f‖_{U^{d+1}} = 1` identically:
      `gowersCubeSum d (d + 1) f = (2^d)^(d + 2)`! -/
theorem all_order_u_d_plus_1_eq_one (d : Nat) (f : Nat → Int) (hsign : ∀ y, f y = 1 ∨ f y = -1) :
    gowersCubeSum d (d + 1) f = ((2 ^ d : Int)) ^ (d + 2) := by
  have hrec : ∀ (r : Nat) (hs : List Nat), r + hs.length = d + 1 → (∀ h ∈ hs, h < 2 ^ d) →
      gowersCubeSumAcc d (d + 1) f r hs = ((2 ^ d : Int)) ^ (r + 1) := by
    intro r
    induction r with
    | zero =>
      intro hs hlen hlt
      simp only [gowersCubeSumAcc, Nat.zero_add, Int.pow_one]
      have h1 : ∀ x < 2 ^ d, cubeProd (d + 1) f x hs = 1 := by
        intro x _
        obtain ⟨m, hm_pos, hm_lt, hdep⟩ := f2_linear_dependence_exists d hs (by omega) hlt
        rw [Nat.zero_add] at hlen
        rw [hlen] at hm_lt
        exact cubeProd_eq_one_of_dep (d + 1) f x hs hsign m hm_pos hm_lt hdep
      rw [sumRange_congr h1, sumRange_const, Int.mul_one, Int.natCast_pow]; rfl
    | succ r ihr =>
      intro hs hlen hlt
      simp only [gowersCubeSumAcc]
      have hstep : ∀ h < 2 ^ d, gowersCubeSumAcc d (d + 1) f r (h :: hs) = ((2 ^ d : Int)) ^ (r + 1) := by
        intro h hh
        apply ihr (h :: hs) (by simp; omega)
        intro y hy
        rcases List.mem_cons.mp hy with rfl | h'
        · exact hh
        · exact hlt y h'
      rw [sumRange_congr hstep, sumRange_const, Int.natCast_pow, Int.pow_succ, Int.mul_comm]; rfl
  exact hrec (d + 1) [] (by simp) (fun _ h => nomatch h)

/-- Single-point degree-`d` monomial phase `f_d(x) = (-1)^{x_0 x_1 ⋯ x_{d-1}}` on `𝔽_2^d`. -/
def topMonomialPhase (d x : Nat) : Int :=
  if x = 2 ^ d - 1 then -1 else 1

/-- Standard basis of `𝔽_2^d`: `[2^0, 2^1, ..., 2^{d-1}]`. -/
def stdBasis : Nat → List Nat
  | 0 => []
  | d + 1 => 1 :: (stdBasis d).map (fun x => 2 * x)

theorem stdBasis_length : ∀ d, (stdBasis d).length = d
  | 0 => rfl
  | d + 1 => by simp [stdBasis, stdBasis_length d]

theorem stdBasis_lt : ∀ d, ∀ h ∈ stdBasis d, h < 2 ^ d
  | 0, _, hm => nomatch hm
  | d + 1, h, hm => by
    simp only [stdBasis, List.mem_cons, List.mem_map] at hm
    rcases hm with rfl | ⟨u, hu, rfl⟩
    · have : 1 ≤ 2 ^ d := Nat.pow_pos (by omega)
      rw [Nat.pow_succ]; omega
    · have := stdBasis_lt d u hu
      rw [Nat.pow_succ]; omega

theorem xorSubset_stdBasis : ∀ d ω, ω < 2 ^ d → xorSubset (stdBasis d) ω = ω := by
  intro d
  induction d with
  | zero =>
    intro ω hω
    have hω0 : ω = 0 := by omega
    subst hω0; rfl
  | succ d ih =>
    intro ω hω
    simp only [stdBasis, xorSubset]
    have hmap : ∀ (l : List Nat) (m : Nat), xorSubset (l.map (fun x => 2 * x)) m = 2 * xorSubset l m := by
      intro l
      induction l with
      | nil => intro m; rfl
      | cons a t iht =>
        intro m
        simp only [List.map_cons, xorSubset, iht (m / 2)]
        have h2mul : ∀ u v : Nat, (2 * u) ^^^ (2 * v) = 2 * (u ^^^ v) := by
          intro u v
          apply Nat.eq_of_testBit_eq; intro k
          cases k with
          | zero => simp
          | succ k =>
            have hbit : ∀ z : Nat, (2 * z).testBit (k + 1) = z.testBit k := fun z => by
              rw [Nat.testBit, Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow]
              have hp : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [Nat.pow_succ, Nat.mul_comm]
              rw [hp, ← Nat.div_div_eq_div_mul, Nat.mul_div_right _ (by omega)]
            simp only [Nat.testBit_xor, hbit]
        by_cases hm : m % 2 = 1 <;> simp [hm, h2mul]
    rw [hmap, ih (ω / 2) (by rw [Nat.pow_succ] at hω; omega)]
    have hbit0 : (if ω % 2 = 1 then 1 else 0) ^^^ (2 * (ω / 2)) = (if ω % 2 = 1 then 1 else 0) + 2 * (ω / 2) := by
      apply Nat.eq_of_testBit_eq; intro k
      by_cases hm : ω % 2 = 1
      · simp only [hm, ↓reduceIte]
        cases k with
        | zero => simp
        | succ k =>
          have h1 : (1 : Nat).testBit (k + 1) = false := by
            exact Nat.testBit_lt_two_pow (by have : 2 ^ 1 ≤ 2 ^ (k + 1) := Nat.pow_le_pow_right (by omega) (by omega); omega)
          have h2 : (1 + 2 * (ω / 2)).testBit (k + 1) = (2 * (ω / 2)).testBit (k + 1) := by
            rw [Nat.testBit, Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow]
            have hp : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [Nat.pow_succ, Nat.mul_comm]
            rw [hp, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul]
            have : (1 + 2 * (ω / 2)) / 2 = ω / 2 := by omega
            have : (2 * (ω / 2)) / 2 = ω / 2 := by omega
            simp_all
          rw [Nat.testBit_xor, h1, Bool.false_xor, h2]
      · simp [hm]
    rw [hbit0]
    by_cases hm : ω % 2 = 1 <;> simp [hm] <;> omega

theorem cubeProd_stdBasis_neg_one (d x : Nat) (hx : x < 2 ^ d) :
    cubeProd d (topMonomialPhase d) x (stdBasis d) = -1 := by
  unfold cubeProd
  have hcongr : prodRange (2 ^ d) (fun ω => topMonomialPhase d (x ^^^ xorSubset (stdBasis d) ω)) =
      prodRange (2 ^ d) (fun ω => topMonomialPhase d (x ^^^ ω)) :=
    prodRange_congr (fun ω hω => by rw [xorSubset_stdBasis d ω hω])
  rw [hcongr]
  -- Reindex `ω ↦ x ^^^ ω` using the XOR product bijection!
  have hprod_bij : ∀ (k a : Nat), a < 2 ^ k → ∀ (g : Nat → Int),
      prodRange (2 ^ k) (fun j => g (a ^^^ j)) = prodRange (2 ^ k) g := by
    intro k
    induction k with
    | zero =>
          intro a ha g
          have ha0 : a = 0 := by omega
          subst ha0; simp [prodRange]
    | succ k ihk =>
      intro a ha g
      rw [prodRange_two_pow_succ, prodRange_two_pow_succ]
      by_cases halt : a < 2 ^ k
      · have p1 := ihk a halt g
        have p2 : prodRange (2 ^ k) (fun j => g (a ^^^ (2 ^ k + j))) =
            prodRange (2 ^ k) (fun j => g (2 ^ k + j)) := by
          rw [prodRange_congr (fun j hj => by rw [(xor_add_two_pow_eq k a j halt hj).1])]
          exact ihk a halt (fun j => g (2 ^ k + j))
        rw [p1, p2]
      · let a' := a - 2 ^ k
        have ha' : a' < 2 ^ k := by rw [Nat.pow_succ] at ha; omega
        have haeq : a = 2 ^ k + a' := by omega
        rw [haeq]
        have p1 : prodRange (2 ^ k) (fun j => g ((2 ^ k + a') ^^^ j)) =
            prodRange (2 ^ k) (fun j => g (2 ^ k + j)) := by
          rw [prodRange_congr (fun j hj => by rw [(xor_add_two_pow_eq k a' j ha' hj).2.1])]
          exact ihk a' ha' (fun j => g (2 ^ k + j))
        have p2 : prodRange (2 ^ k) (fun j => g ((2 ^ k + a') ^^^ (2 ^ k + j))) =
            prodRange (2 ^ k) g := by
          rw [prodRange_congr (fun j hj => by rw [(xor_add_two_pow_eq k a' j ha' hj).2.2])]
          exact ihk a' ha' g
        rw [p1, p2, Int.mul_comm]
  rw [hprod_bij d x hx (topMonomialPhase d)]
  have hpos : 0 < 2 ^ d := Nat.pow_pos (by omega)
  have hsplit : 2 ^ d = (2 ^ d - 1) + 1 := by omega
  rw [show prodRange (2 ^ d) (topMonomialPhase d) = prodRange ((2 ^ d - 1) + 1) (topMonomialPhase d) from
    congrArg (fun k => prodRange k (topMonomialPhase d)) hsplit]
  simp only [prodRange]
  have hpre : prodRange (2 ^ d - 1) (topMonomialPhase d) = 1 := by
    rw [prodRange_congr (g := fun _ => 1)]
    · exact prodRange_const_one _
    · intro i hi; simp [topMonomialPhase]; omega
  rw [hpre]
  simp [topMonomialPhase]

/-- **UNCONDITIONAL ALL-ORDER STRICT GOWERS HIERARCHY SEPARATION (`∀ d ≥ 1`, `M04`, `B20`, `S4`):**
    For EVERY dimension `d ≥ 1` (covering ALL progression orders `k = d + 2 ≥ 3` simultaneously!),
    the degree-`d` monomial phase `f_d(x) = (-1)^{x_0 ⋯ x_{d-1}}` on `𝔽_2^d` satisfies BOTH:
    1. `gowersCubeSum d (d + 1) f_d = (2^d)^(d + 2)` (`‖f_d‖_{U^{d+1}} = 1`), AND
    2. `gowersCubeSum d d f_d + 2 * (2^d) ≤ (2^d)^(d + 1)` (`‖f_d‖_{U^d}^{2^d} ≤ 1 - 2·2^{-d^2} < 1`)! -/
theorem all_order_gowers_strict_separation_f2 (d : Nat) :
    gowersCubeSum d (d + 1) (topMonomialPhase d) = ((2 ^ d : Int)) ^ (d + 2) ∧
    gowersCubeSum d d (topMonomialPhase d) + 2 * (2 ^ d : Int) ≤ ((2 ^ d : Int)) ^ (d + 1) := by
  have hsign : ∀ y, topMonomialPhase d y = 1 ∨ topMonomialPhase d y = -1 := by
    intro y; unfold topMonomialPhase; split <;> simp
  refine ⟨all_order_u_d_plus_1_eq_one d (topMonomialPhase d) hsign, ?_⟩
  -- General upper bound for any `r, hs`: `gowersCubeSumAcc d d f_d r hs ≤ (2^d)^(r+1)`
  have hub : ∀ (r : Nat) (hs : List Nat),
      gowersCubeSumAcc d d (topMonomialPhase d) r hs ≤ ((2 ^ d : Int)) ^ (r + 1) := by
    intro r
    induction r with
    | zero =>
      intro hs
      simp only [gowersCubeSumAcc, Nat.zero_add, Int.pow_one]
      have h1 : sumRange (2 ^ d) (fun x => cubeProd d (topMonomialPhase d) x hs) ≤
          sumRange (2 ^ d) (fun _ => 1) := by
        apply sumRange_le; intro x _
        rcases prodRange_sign_bound (n := 2 ^ d)
          (f := fun ω => topMonomialPhase d (x ^^^ xorSubset hs ω))
          (fun _ _ => hsign _) with h | h <;> simp [cubeProd, h]
      rw [sumRange_const, Int.mul_one, Int.natCast_pow] at h1
      exact h1
    | succ r ihr =>
      intro hs
      simp only [gowersCubeSumAcc]
      have h1 : sumRange (2 ^ d) (fun h => gowersCubeSumAcc d d (topMonomialPhase d) r (h :: hs)) ≤
          sumRange (2 ^ d) (fun _ => ((2 ^ d : Int)) ^ (r + 1)) :=
        sumRange_le (fun h _ => ihr (h :: hs))
      rw [sumRange_const, Int.natCast_pow, Int.pow_succ, Int.mul_comm] at h1
      exact h1
  -- Sharp drop by `2 * 2^d` along the specific witness path `rev(stdBasis d)`!
  have hdrop : ∀ (rem acc : List Nat), (∀ h ∈ rem, h < 2 ^ d) →
      (∀ x < 2 ^ d, cubeProd d (topMonomialPhase d) x (rem.reverse ++ acc) = -1) →
      gowersCubeSumAcc d d (topMonomialPhase d) rem.length acc + 2 * (2 ^ d : Int) ≤
        ((2 ^ d : Int)) ^ (rem.length + 1) := by
    intro rem
    induction rem with
    | nil =>
      intro acc _ hneg
      simp only [List.length_nil, Nat.zero_add, Int.pow_one, gowersCubeSumAcc]
      simp only [List.reverse_nil, List.nil_append] at hneg
      rw [sumRange_congr hneg, sumRange_const, Int.natCast_pow]
      change ((2 : Int) ^ d) * (-1) + 2 * ((2 : Int) ^ d) ≤ (2 : Int) ^ d
      omega
    | cons h0 tl ih =>
      intro acc hlt hneg
      simp only [List.length_cons, gowersCubeSumAcc]
      have hh0 : h0 < 2 ^ d := hlt h0 (List.mem_cons_self ..)
      -- Split `sumRange (2^d)` at index `h0`!
      have hsplit_idx : ∀ (N k : Nat) (g : Nat → Int) (B : Int),
          k < N → (∀ i < N, g i ≤ B) → g k + 2 * (2 ^ d : Int) ≤ B →
          sumRange N g + 2 * (2 ^ d : Int) ≤ (N : Int) * B := by
        intro N k g B hk hle hg
        have hN : N = k + 1 + (N - k - 1) := by omega
        have hSsplit : sumRange N g = sumRange k g + g k + sumRange (N - k - 1) (fun j => g (k + 1 + j)) := by
          rw [show sumRange N g = sumRange (k + 1 + (N - k - 1)) g from congrArg (fun m => sumRange m g) hN,
              sumRange_split, sumRange_split]
          simp only [sumRange, Nat.add_zero, Int.zero_add]
        have hA : sumRange k g ≤ (k : Int) * B := by
          have := sumRange_le (n := k) (f := g) (g := fun _ => B) (fun i hi => hle i (by omega))
          rwa [sumRange_const] at this
        have hC : sumRange (N - k - 1) (fun j => g (k + 1 + j)) ≤ ((N - k - 1 : Nat) : Int) * B := by
          have := sumRange_le (n := N - k - 1) (f := fun j => g (k + 1 + j)) (g := fun _ => B)
            (fun j hj => hle (k + 1 + j) (by omega))
          rwa [sumRange_const] at this
        have htot : (N : Int) * B = (k : Int) * B + B + ((N - k - 1 : Nat) : Int) * B := by
          have hNc : (N : Int) = (k : Int) + 1 + ((N - k - 1 : Nat) : Int) := by omega
          rw [hNc]; grind
        rw [hSsplit, htot]; omega
      have hstep := hsplit_idx (2 ^ d) h0
        (fun h => gowersCubeSumAcc d d (topMonomialPhase d) tl.length (h :: acc))
        (((2 ^ d : Int)) ^ (tl.length + 1))
        hh0 (fun h _ => hub tl.length (h :: acc))
        (ih (h0 :: acc) (fun h hm => hlt h (List.mem_cons_of_mem h0 hm)) (fun x hx => by
          have := hneg x hx
          simpa [List.reverse_cons, List.append_assoc] using this))
      have hcast : ((2 ^ d : Nat) : Int) = (2 : Int) ^ d := by rw [Int.natCast_pow]; rfl
      rw [hcast, Int.mul_comm ((2 : Int) ^ d) (((2 : Int) ^ d) ^ (tl.length + 1))] at hstep
      rw [Int.pow_succ]
      exact hstep
  have hrev_len : (stdBasis d).reverse.length = d := by rw [List.length_reverse, stdBasis_length]
  have hfinal := hdrop (stdBasis d).reverse []
    (fun h hm => stdBasis_lt d h (List.mem_reverse.mp hm))
    (fun x hx => by simpa [List.reverse_reverse] using cubeProd_stdBasis_neg_one d x hx)
  rw [hrev_len] at hfinal
  exact hfinal

/-! ### Part 3: Exact 4-Level Quartic Separation `U^2 < U^3 < U^4 < U^5 = 1` on `𝔽_2^4` -/

/-- Exact integer inner product mod 2 on `Nat` bitvectors. -/
def parityNat : Nat → Bool
  | 0 => false
  | n + 1 =>
    have : (n + 1) / 2 < n + 1 := Nat.div_lt_self (Nat.succ_pos n) (by omega)
    xor ((n + 1) % 2 == 1) (parityNat ((n + 1) / 2))

def chi2Nat (u ξ : Nat) : Int :=
  if parityNat (u &&& ξ) then -1 else 1

def walshNat (n : Nat) (f : Nat → Int) (ξ : Nat) : Int :=
  sumRange (2 ^ n) (fun x => f x * chi2Nat x ξ)

def mulDerivNat (f : Nat → Int) (h x : Nat) : Int :=
  f x * f (x ^^^ h)

def u2Sum (n : Nat) (f : Nat → Int) : Int :=
  sumRange (2 ^ n) (fun x =>
    sumRange (2 ^ n) (fun h1 =>
      sumRange (2 ^ n) (fun h2 =>
        f x * f (x ^^^ h1) * f (x ^^^ h2) * f ((x ^^^ h1) ^^^ h2))))

def u3Sum (n : Nat) (f : Nat → Int) : Int :=
  sumRange (2 ^ n) (fun h => u2Sum n (mulDerivNat f h))

def u4Sum (n : Nat) (f : Nat → Int) : Int :=
  sumRange (2 ^ n) (fun h => u3Sum n (mulDerivNat f h))

/-- Fast exact `U^2` via Walsh-4th (`∑_ξ W(f, ξ)^4 / 2^n`) for `𝔽_2^4` verification. -/
def u2ViaWalsh4 (n : Nat) (f : Nat → Int) : Int :=
  sumRange (2 ^ n) (fun ξ =>
    let w := walshNat n f ξ
    w * w * w * w)

/-- **EXACT 4-LEVEL QUARTIC-PHASE SEPARATION `U^2 < U^3 < U^4 < U^5 = 1` ON `𝔽_2^4` (`M04`, `S4`):**
    For `f_4(x) = (-1)^{x_0 x_1 x_2 x_3}` (`topMonomialPhase 4`) on `𝔽_2^4` (`N = 16`):
    - `‖f_4‖_{U^2}^4  = 2416 / 4096    = 151 / 256` (`≈ 0.58984`)
    - `‖f_4‖_{U^3}^8  = 25216 / 65536  = 197 / 512` (`≈ 0.38477`, `‖f_4‖_{U^3} > ‖f_4‖_{U^2}`)
    - `‖f_4‖_{U^4}^{16} = 403456 / 1048576 = 197 / 512` (`‖f_4‖_{U^4} > ‖f_4‖_{U^3}`)
    - `‖f_4‖_{U^5}^{32} = 1` (by `all_order_u_d_plus_1_eq_one 4`, `‖f_4‖_{U^5} = 1 > ‖f_4‖_{U^4}`)! -/
theorem quartic_f2_4_exact_4level_gowers_separation :
    let f4 := topMonomialPhase 4
    let u2 := u2ViaWalsh4 4 f4 / 16
    let u3 := sumRange 16 (fun h => u2ViaWalsh4 4 (mulDerivNat f4 h) / 16)
    let u4 := sumRange 16 (fun h1 => sumRange 16 (fun h2 => u2ViaWalsh4 4 (mulDerivNat (mulDerivNat f4 h1) h2) / 16))
    u2 = 2416 ∧
    u3 = 25216 ∧
    u4 = 403456 ∧
    gowersCubeSum 4 5 f4 = 16 ^ 6 ∧
    u2 * u2 < u3 * 256 ∧
    u3 * u3 < u4 * 4096 ∧
    u4 * u4 < (16 ^ 6 : Int) * 65536 := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, ?_,
          by decide +kernel, by decide +kernel, by decide +kernel⟩
  have h := all_order_u_d_plus_1_eq_one 4 (topMonomialPhase 4) (fun y => by unfold topMonomialPhase; split <;> simp)
  simpa using h

/-! ### Part 4: Unconditional Quantitative `U^4(𝔽_2^n)` Bilinear Phase-Graph Energy (Constant 1) -/

theorem parityNat_xor : ∀ a b : Nat, parityNat (a ^^^ b) = xor (parityNat a) (parityNat b) := by
  have hgo : ∀ (bound a b : Nat), a < bound → parityNat (a ^^^ b) = xor (parityNat a) (parityNat b) := by
    intro bound
    induction bound with
    | zero => intro a _ ha; omega
    | succ bound ih =>
      intro a b ha_lt
      by_cases ha : a = 0
      · subst ha; simp [parityNat]
      · by_cases hb : b = 0
        · subst hb; simp [parityNat]
        · have hstep : ∀ x : Nat, 0 < x → parityNat x = xor (x % 2 == 1) (parityNat (x / 2)) := by
            intro x hx; cases x with | zero => omega | succ k => simp [parityNat]
          have hab_div : (a ^^^ b) / 2 = (a / 2) ^^^ (b / 2) := div_two_xor a b
          have hab_mod : (a ^^^ b) % 2 = (a % 2) ^^^ (b % 2) := mod_two_xor a b
          by_cases hab0 : a ^^^ b = 0
          · rw [hab0]
            have heq : a = b := by
              apply Nat.eq_of_testBit_eq; intro k
              have htk : (a ^^^ b).testBit k = false := by rw [hab0]; simp
              rw [Nat.testBit_xor] at htk
              cases h1 : a.testBit k <;> cases h2 : b.testBit k <;> simp_all
            subst heq; simp [parityNat]
          · rw [hstep (a ^^^ b) (by omega), hstep a (by omega), hstep b (by omega),
                hab_div, ih (a / 2) (b / 2) (by omega), hab_mod]
            have h1 : a % 2 = 0 ∨ a % 2 = 1 := by omega
            have h2 : b % 2 = 0 ∨ b % 2 = 1 := by omega
            rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;>
            cases parityNat (a / 2) <;> cases parityNat (b / 2) <;> simp [h1, h2]
  intro a b; exact hgo (a + 1) a b (Nat.lt_succ_self a)

theorem chi2Nat_xor_left (u v ξ : Nat) :
    chi2Nat (u ^^^ v) ξ = chi2Nat u ξ * chi2Nat v ξ := by
  unfold chi2Nat
  rw [xor_and_distrib_right, parityNat_xor]
  cases parityNat (u &&& ξ) <;> cases parityNat (v &&& ξ) <;> rfl

theorem chi2Nat_xor_right (u ξ1 ξ2 : Nat) :
    chi2Nat u (ξ1 ^^^ ξ2) = chi2Nat u ξ1 * chi2Nat u ξ2 := by
  unfold chi2Nat
  rw [and_xor_distrib_left, parityNat_xor]
  cases parityNat (u &&& ξ1) <;> cases parityNat (u &&& ξ2) <;> rfl

theorem chi2Nat_zero_left (ξ : Nat) : chi2Nat 0 ξ = 1 := by simp [chi2Nat, parityNat]

/-- Exact Walsh–Hadamard orthogonality on `𝔽_2^n`: `∑_{ξ < 2^n} chi2Nat u ξ = 2^n` if `u = 0` else `0`. -/
theorem walsh_orthog_nat : ∀ (n u : Nat), u < 2 ^ n →
    sumRange (2 ^ n) (fun ξ => chi2Nat u ξ) = if u = 0 then (2 ^ n : Int) else 0 := by
  intro n
  induction n with
  | zero =>
    intro u hu
    have : u = 0 := by omega
    subst this; simp [sumRange, chi2Nat, parityNat]
  | succ n ih =>
    intro u hu
    rw [sumRange_two_pow_succ]
    by_cases hlt : u < 2 ^ n
    · -- Top bit of `u` is `0`: `chi2Nat u (2^n + j) = chi2Nat u j`!
      have hhi : ∀ j < 2 ^ n, chi2Nat u (2 ^ n + j) = chi2Nat u j := by
        intro j hj
        have hor : 2 ^ n + j = 2 ^ n ^^^ j := by
          simpa using (xor_add_two_pow_eq n 0 j (Nat.pow_pos (by omega)) hj).2.1.symm
        rw [hor, chi2Nat_xor_right]
        have hz : u &&& 2 ^ n = 0 := by
          apply Nat.eq_of_testBit_eq; intro k
          rw [Nat.testBit_and, Nat.testBit_two_pow, Nat.zero_testBit]
          by_cases hkn : k = n
          · subst hkn; rw [Nat.testBit_lt_two_pow hlt]; rfl
          · simp [Ne.symm hkn]
        simp [chi2Nat, hz, parityNat]
      rw [sumRange_congr hhi, ih u hlt]
      by_cases hu0 : u = 0
      · simp only [hu0, ↓reduceIte]; rw [Int.pow_succ]; omega
      · simp [hu0]
    · -- Top bit of `u` is `1`: `chi2Nat u (2^n + j) = -(chi2Nat u j)` → exact cancellation!
      have hne0 : u ≠ 0 := by have : 0 < 2 ^ n := Nat.pow_pos (by omega); omega
      let u' := u - 2 ^ n
      have hu' : u' < 2 ^ n := by rw [Nat.pow_succ] at hu; omega
      have hueq : u = 2 ^ n + u' := by omega
      have hhi : ∀ j < 2 ^ n, chi2Nat u (2 ^ n + j) = -(chi2Nat u j) := by
        intro j hj
        have hor : 2 ^ n + j = 2 ^ n ^^^ j := by
          simpa using (xor_add_two_pow_eq n 0 j (Nat.pow_pos (by omega)) hj).2.1.symm
        rw [hor, chi2Nat_xor_right]
        have hone : u &&& 2 ^ n = 2 ^ n := by
          apply Nat.eq_of_testBit_eq; intro k
          rw [Nat.testBit_and, Nat.testBit_two_pow]
          by_cases hkn : k = n
          · subst hkn
            have htu : (2 ^ k + u').testBit k = true := by
              rw [Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.add_comm,
                  Nat.add_div_right _ (Nat.pow_pos (by omega)), Nat.div_eq_of_lt hu']
              decide
            rw [hueq, htu]; simp
          · simp [Ne.symm hkn]
        have hp2 : ∀ k, parityNat (2 ^ k) = true := by
          intro k; induction k with
          | zero => show parityNat 1 = true; simp [parityNat]
          | succ k ihk =>
            have hpos : 0 < 2 ^ (k + 1) := Nat.pow_pos (by omega)
            have hstep : parityNat (2 ^ (k + 1)) = xor ((2 ^ (k + 1)) % 2 == 1) (parityNat ((2 ^ (k + 1)) / 2)) := by
              cases h : 2 ^ (k + 1) with | zero => omega | succ m => simp [parityNat]
            rw [hstep]
            have hmod : (2 ^ (k + 1)) % 2 = 0 := by rw [Nat.pow_succ]; omega
            have hdiv : (2 ^ (k + 1)) / 2 = 2 ^ k := by rw [Nat.pow_succ]; omega
            rw [hmod, hdiv, ihk]; rfl
        have hc : chi2Nat u (2 ^ n) = -1 := by unfold chi2Nat; rw [hone, hp2 n]; rfl
        rw [hc]; omega
      rw [sumRange_congr hhi]
      have hneg : ∀ (m : Nat) (g : Nat → Int), sumRange m (fun j => -(g j)) = -(sumRange m g) := by
        intro m g; induction m with | zero => rfl | succ k ihk => simp only [sumRange, ihk]; omega
      rw [hneg]; simp only [hne0, ↓reduceIte]
      change sumRange (2 ^ n) (chi2Nat u) + -(sumRange (2 ^ n) (chi2Nat u)) = 0
      omega

theorem sumRange_single (N k : Nat) (hk : k < N) (v : Int) :
    sumRange N (fun i => if i = k then v else 0) = v := by
  induction N with
  | zero => omega
  | succ m ih =>
    simp only [sumRange]
    by_cases hkm : k = m
    · subst hkm
      have hz : sumRange k (fun i => if i = k then v else 0) = 0 := by
        rw [sumRange_congr (g := fun _ => 0)]
        · exact sumRange_zero k
        · intro i hi; simp; omega
      rw [hz]; simp
    · rw [ih (by omega)]; simp [Ne.symm hkm]

/-- Exact Parseval identity on `𝔽_2^n`: `∑_{ξ < 2^n} W(f, ξ)^2 = 2^n · ∑_{x < 2^n} f(x)^2`. -/
theorem parseval_f2 (n : Nat) (f : Nat → Int) :
    sumRange (2 ^ n) (fun ξ => walshNat n f ξ * walshNat n f ξ) =
    (2 ^ n : Int) * sumRange (2 ^ n) (fun x => f x * f x) := by
  have hexp : ∀ ξ < 2 ^ n, walshNat n f ξ * walshNat n f ξ =
      sumRange (2 ^ n) (fun x => sumRange (2 ^ n) (fun y => f x * f y * chi2Nat (x ^^^ y) ξ)) := by
    intro ξ _
    unfold walshNat
    rw [← sumRange_mul_right]
    apply sumRange_congr; intro x _
    rw [← sumRange_mul_left]
    apply sumRange_congr; intro y _
    rw [chi2Nat_xor_left]; grind
  rw [sumRange_congr hexp, sumRange_swap]
  rw [← sumRange_mul_left]
  apply sumRange_congr; intro x hx
  rw [sumRange_swap]
  have hy : ∀ y < 2 ^ n,
      sumRange (2 ^ n) (fun ξ => f x * f y * chi2Nat (x ^^^ y) ξ) =
      if (x ^^^ y) = 0 then (2 ^ n : Int) * (f x * f y) else 0 := by
    intro y hy
    rw [sumRange_mul_left, walsh_orthog_nat n (x ^^^ y) (xor_lt_two_pow n x y hx hy)]
    split <;> simp [Int.mul_comm]
  rw [sumRange_congr hy, ← sumRange_xor_bijection n x hx]
  have hsimp : ∀ z < 2 ^ n,
      (if (x ^^^ (x ^^^ z)) = 0 then (2 ^ n : Int) * (f x * f (x ^^^ z)) else 0) =
      (if z = 0 then (2 ^ n : Int) * (f x * f x) else 0) := by
    intro z _
    have hcx : x ^^^ (x ^^^ z) = z := by rw [← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor]
    rw [hcx]
    by_cases hz : z = 0
    · subst hz; simp
    · simp [hz]
  rw [sumRange_congr hsimp, sumRange_single (2 ^ n) 0 (Nat.pow_pos (by omega))]

/-- Exact Walsh-square autocorrelation identity:
    `W(g, ξ)^2 = ∑_{z < 2^n} chi2Nat z ξ · ∑_{u < 2^n} g(u) g(u ^^^ z)`. -/
theorem walsh_sq_autocorr (n : Nat) (g : Nat → Int) (ξ : Nat) :
    walshNat n g ξ * walshNat n g ξ =
    sumRange (2 ^ n) (fun z => chi2Nat z ξ * sumRange (2 ^ n) (fun u => g u * g (u ^^^ z))) := by
  unfold walshNat
  rw [← sumRange_mul_right]
  have h1 : sumRange (2 ^ n) (fun u => g u * chi2Nat u ξ * sumRange (2 ^ n) (fun v => g v * chi2Nat v ξ)) =
      sumRange (2 ^ n) (fun u => sumRange (2 ^ n) (fun v => g u * g v * chi2Nat (u ^^^ v) ξ)) := by
    apply sumRange_congr; intro u _
    rw [← sumRange_mul_left]
    apply sumRange_congr; intro v _
    rw [chi2Nat_xor_left]; grind
  rw [h1]
  have h2 : ∀ u < 2 ^ n,
      sumRange (2 ^ n) (fun v => g u * g v * chi2Nat (u ^^^ v) ξ) =
      sumRange (2 ^ n) (fun z => g u * g (u ^^^ z) * chi2Nat z ξ) := by
    intro u hu
    rw [← sumRange_xor_bijection n u hu]
    apply sumRange_congr; intro z _
    have hc : u ^^^ (u ^^^ z) = z := by rw [← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor]
    rw [hc]
  rw [sumRange_congr h2, sumRange_swap]
  apply sumRange_congr; intro z _
  rw [← sumRange_mul_left]
  apply sumRange_congr; intro u _; grind

/-- Exact `U^2`-Walsh-4th identity on `𝔽_2^n`: `∑_ξ W(f, ξ)^4 = 2^n · u2Sum n f`. -/
theorem u2_eq_walsh_fourth (n : Nat) (f : Nat → Int) :
    sumRange (2 ^ n) (fun ξ => (walshNat n f ξ * walshNat n f ξ) * (walshNat n f ξ * walshNat n f ξ)) =
    (2 ^ n : Int) * u2Sum n f := by
  have h1 : ∀ ξ < 2 ^ n, (walshNat n f ξ * walshNat n f ξ) * (walshNat n f ξ * walshNat n f ξ) =
      sumRange (2 ^ n) (fun z1 => sumRange (2 ^ n) (fun z2 =>
        chi2Nat (z1 ^^^ z2) ξ *
          (sumRange (2 ^ n) (fun u => f u * f (u ^^^ z1)) *
           sumRange (2 ^ n) (fun v => f v * f (v ^^^ z2))))) := by
    intro ξ _
    rw [walsh_sq_autocorr n f ξ, ← sumRange_mul_right]
    apply sumRange_congr; intro z1 _
    rw [← sumRange_mul_left]
    apply sumRange_congr; intro z2 _
    rw [chi2Nat_xor_left]; grind
  rw [sumRange_congr h1, sumRange_swap]
  have h2 : ∀ z1 < 2 ^ n,
      sumRange (2 ^ n) (fun ξ => sumRange (2 ^ n) (fun z2 =>
        chi2Nat (z1 ^^^ z2) ξ *
          (sumRange (2 ^ n) (fun u => f u * f (u ^^^ z1)) *
           sumRange (2 ^ n) (fun v => f v * f (v ^^^ z2))))) =
      (2 ^ n : Int) * (sumRange (2 ^ n) (fun u => f u * f (u ^^^ z1)) *
                       sumRange (2 ^ n) (fun v => f v * f (v ^^^ z1))) := by
    intro z1 hz1
    rw [sumRange_swap]
    have hinner : ∀ z2 < 2 ^ n,
        sumRange (2 ^ n) (fun ξ => chi2Nat (z1 ^^^ z2) ξ *
          (sumRange (2 ^ n) (fun u => f u * f (u ^^^ z1)) *
           sumRange (2 ^ n) (fun v => f v * f (v ^^^ z2)))) =
        if (z1 ^^^ z2) = 0 then (2 ^ n : Int) *
          (sumRange (2 ^ n) (fun u => f u * f (u ^^^ z1)) *
           sumRange (2 ^ n) (fun v => f v * f (v ^^^ z2))) else 0 := by
      intro z2 hz2
      rw [sumRange_mul_right, walsh_orthog_nat n (z1 ^^^ z2) (xor_lt_two_pow n z1 z2 hz1 hz2)]
      split <;> simp
    rw [sumRange_congr hinner, ← sumRange_xor_bijection n z1 hz1]
    have hsimp : ∀ w < 2 ^ n,
        (if (z1 ^^^ (z1 ^^^ w)) = 0 then (2 ^ n : Int) *
          (sumRange (2 ^ n) (fun u => f u * f (u ^^^ z1)) *
           sumRange (2 ^ n) (fun v => f v * f (v ^^^ (z1 ^^^ w)))) else 0) =
        (if w = 0 then (2 ^ n : Int) *
          (sumRange (2 ^ n) (fun u => f u * f (u ^^^ z1)) *
           sumRange (2 ^ n) (fun v => f v * f (v ^^^ z1))) else 0) := by
      intro w _
      have hc : z1 ^^^ (z1 ^^^ w) = w := by rw [← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor]
      rw [hc]
      by_cases hw : w = 0
      · subst hw; simp
      · simp [hw]
    rw [sumRange_congr hsimp, sumRange_single (2 ^ n) 0 (Nat.pow_pos (by omega))]
  rw [sumRange_congr h2, sumRange_mul_left]
  congr 1
  -- Show `∑_{z1} (∑_u f(u) f(u⊕z1))^2 = u2Sum n f`!
  have hsq : ∀ h1 < 2 ^ n,
      sumRange (2 ^ n) (fun u => f u * f (u ^^^ h1)) * sumRange (2 ^ n) (fun v => f v * f (v ^^^ h1)) =
      sumRange (2 ^ n) (fun x => sumRange (2 ^ n) (fun h2 =>
        f x * f (x ^^^ h1) * f (x ^^^ h2) * f ((x ^^^ h1) ^^^ h2))) := by
    intro h1 hh1
    rw [← sumRange_mul_right]
    apply sumRange_congr; intro x hx
    rw [← sumRange_xor_bijection n x hx, ← sumRange_mul_left]
    apply sumRange_congr; intro h2 _
    have hcomm : (x ^^^ h2) ^^^ h1 = (x ^^^ h1) ^^^ h2 := by
      rw [Nat.xor_assoc, Nat.xor_comm h2 h1, ← Nat.xor_assoc]
    rw [hcomm]; grind
  rw [sumRange_congr hsq, sumRange_swap]
  rfl

theorem u3_eq_deriv_walsh_fourth (n : Nat) (f : Nat → Int) :
    sumRange (2 ^ n) (fun h => sumRange (2 ^ n) (fun ξ =>
      (walshNat n (mulDerivNat f h) ξ * walshNat n (mulDerivNat f h) ξ) *
      (walshNat n (mulDerivNat f h) ξ * walshNat n (mulDerivNat f h) ξ))) =
    (2 ^ n : Int) * u3Sum n f := by
  unfold u3Sum; rw [← sumRange_mul_left]
  exact sumRange_congr (fun h _ => u2_eq_walsh_fourth n (mulDerivNat f h))

theorem u4_eq_double_deriv_walsh_fourth (n : Nat) (f : Nat → Int) :
    sumRange (2 ^ n) (fun h1 => sumRange (2 ^ n) (fun h2 => sumRange (2 ^ n) (fun ξ =>
      (walshNat n (mulDerivNat (mulDerivNat f h1) h2) ξ *
       walshNat n (mulDerivNat (mulDerivNat f h1) h2) ξ) *
      (walshNat n (mulDerivNat (mulDerivNat f h1) h2) ξ *
       walshNat n (mulDerivNat (mulDerivNat f h1) h2) ξ)))) =
    (2 ^ n : Int) * u4Sum n f := by
  unfold u4Sum; rw [← sumRange_mul_left]
  exact sumRange_congr (fun h1 _ => u3_eq_deriv_walsh_fourth n (mulDerivNat f h1))

theorem u2Sum_nonneg (n : Nat) (f : Nat → Int) : 0 ≤ u2Sum n f := by
  have h := u2_eq_walsh_fourth n f
  have hpos : (0 : Int) < (2 ^ n : Int) := two_pow_int_pos n
  have hnn : 0 ≤ sumRange (2 ^ n) (fun ξ => (walshNat n f ξ * walshNat n f ξ) * (walshNat n f ξ * walshNat n f ξ)) :=
    sumRange_nonneg (fun _ _ => int_mul_self_nonneg _)
  rw [h] at hnn
  exact Int.nonneg_of_mul_nonneg_right hnn hpos

theorem u3Sum_nonneg (n : Nat) (f : Nat → Int) : 0 ≤ u3Sum n f :=
  sumRange_nonneg (fun h _ => u2Sum_nonneg n (mulDerivNat f h))

/-- Additive-quadruple graph energy of a phase map `ψ : 𝔽_2^n → 𝔽_2^n`:
    `graphEnergy n ψ = ∑_{w, ξ < 2^n} |{(h1, h2) : h1 ⊕ h2 = w ∧ ψ(h1) ⊕ ψ(h2) = ξ}|^2`. -/
def graphPairCount (n : Nat) (ψ : Nat → Nat) (w ξ : Nat) : Int :=
  sumRange (2 ^ n) (fun h1 =>
    sumRange (2 ^ n) (fun h2 =>
      if (h1 ^^^ h2) = w ∧ (ψ h1 ^^^ ψ h2) = ξ then 1 else 0))

def graphEnergy (n : Nat) (ψ : Nat → Nat) : Int :=
  sumRange (2 ^ n) (fun w =>
    sumRange (2 ^ n) (fun ξ =>
      graphPairCount n ψ w ξ * graphPairCount n ψ w ξ))

/-- **GOWERS–SAMORODNITSKY 2-STEP CAUCHY–SCHWARZ `U^3` PHASE-GRAPH ENERGY (EXACT CONSTANT 1):**
    For EVERY `n : Nat`, EVERY bounded `g : 𝔽_2^n → {-1, 0, 1}`, and EVERY map `ψ : 𝔽_2^n → 𝔽_2^n`
    selecting a Walsh peak (`∀ h < 2^n, ∀ ξ < 2^n, W(Δ_h g, ξ)^2 ≤ W(Δ_h g, ψ h)^2`):
      `(u3Sum n g)^3 ≤ (2^n)^9 * graphEnergy n ψ`! -/
theorem u3_phase_graph_energy_exact (n : Nat) (g : Nat → Int) (ψ : Nat → Nat)
    (hg : ∀ x < 2 ^ n, g x * g x ≤ 1)
    (hψ_lt : ∀ h < 2 ^ n, ψ h < 2 ^ n)
    (hpeak : ∀ h < 2 ^ n, ∀ ξ < 2 ^ n,
      walshNat n (mulDerivNat g h) ξ * walshNat n (mulDerivNat g h) ξ ≤
      walshNat n (mulDerivNat g h) (ψ h) * walshNat n (mulDerivNat g h) (ψ h)) :
    (u3Sum n g) ^ 3 ≤ ((2 ^ n : Int)) ^ 9 * graphEnergy n ψ := by
  let N : Int := (2 ^ n : Int)
  have hNpos : 0 < N := two_pow_int_pos n
  have hNnn : 0 ≤ N := by omega
  have hu3_nn : 0 ≤ u3Sum n g := u3Sum_nonneg n g
  have hE_nn : 0 ≤ graphEnergy n ψ :=
    sumRange_nonneg (fun _ _ => sumRange_nonneg (fun _ _ => int_mul_self_nonneg _))
  by_cases hu3_0 : u3Sum n g = 0
  · rw [hu3_0]; simp only [Int.zero_pow (by omega : 3 ≠ 0)]
    exact Int.mul_nonneg (Int.pow_nonneg hNnn) hE_nn
  have hu3_pos : 0 < u3Sum n g := by omega
  let S : Int := sumRange (2 ^ n) (fun h =>
    walshNat n (mulDerivNat g h) (ψ h) * walshNat n (mulDerivNat g h) (ψ h))
  have hS_nn : 0 ≤ S := sumRange_nonneg (fun _ _ => int_mul_self_nonneg _)
  -- Step 1: `u3Sum n g ≤ N * S` via Parseval + peak domination!
  have hstep1 : u3Sum n g ≤ N * S := by
    have h1 : N * u3Sum n g ≤ N * (N * S) := by
      rw [← u3_eq_deriv_walsh_fourth n g]
      have hrow : ∀ h < 2 ^ n,
          sumRange (2 ^ n) (fun ξ =>
            (walshNat n (mulDerivNat g h) ξ * walshNat n (mulDerivNat g h) ξ) *
            (walshNat n (mulDerivNat g h) ξ * walshNat n (mulDerivNat g h) ξ)) ≤
          (walshNat n (mulDerivNat g h) (ψ h) * walshNat n (mulDerivNat g h) (ψ h)) * (N * N) := by
        intro h hh
        have hle1 : sumRange (2 ^ n) (fun ξ =>
            (walshNat n (mulDerivNat g h) ξ * walshNat n (mulDerivNat g h) ξ) *
            (walshNat n (mulDerivNat g h) ξ * walshNat n (mulDerivNat g h) ξ)) ≤
            sumRange (2 ^ n) (fun ξ =>
            (walshNat n (mulDerivNat g h) (ψ h) * walshNat n (mulDerivNat g h) (ψ h)) *
            (walshNat n (mulDerivNat g h) ξ * walshNat n (mulDerivNat g h) ξ)) :=
          sumRange_le (fun ξ hξ => Int.mul_le_mul_of_nonneg_right (hpeak h hh ξ hξ) (int_mul_self_nonneg _))
        rw [sumRange_mul_left, parseval_f2 n (mulDerivNat g h)] at hle1
        have hderiv_le : sumRange (2 ^ n) (fun x => mulDerivNat g h x * mulDerivNat g h x) ≤ N := by
          have : sumRange (2 ^ n) (fun x => mulDerivNat g h x * mulDerivNat g h x) ≤
              sumRange (2 ^ n) (fun _ => 1) := by
            apply sumRange_le; intro x hx
            unfold mulDerivNat
            have h1 := hg x hx
            have h2 := hg (x ^^^ h) (xor_lt_two_pow n x h hx hh)
            have hrew : (g x * g (x ^^^ h)) * (g x * g (x ^^^ h)) =
                (g x * g x) * (g (x ^^^ h) * g (x ^^^ h)) := by grind
            rw [hrew]
            exact Int.le_trans (Int.mul_le_mul h1 h2 (int_mul_self_nonneg _) (by omega)) (by omega)
          rw [sumRange_const, Int.mul_one, Int.natCast_pow] at this
          exact this
        have hp_le : (2 ^ n : Int) * sumRange (2 ^ n) (fun x => mulDerivNat g h x * mulDerivNat g h x) ≤ N * N :=
          Int.mul_le_mul_of_nonneg_left hderiv_le hNnn
        exact Int.le_trans hle1 (Int.mul_le_mul_of_nonneg_left hp_le (int_mul_self_nonneg _))
      have htot := sumRange_le hrow
      rw [sumRange_mul_right] at htot
      have heq : S * (N * N) = N * (N * S) := by grind
      rwa [heq] at htot
    exact Int.le_of_mul_le_mul_left h1 hNpos
  -- Step 2: `S^2 ≤ N^2 * ∑_{h1, h2} W(Δ_{h1⊕h2} g, ψ(h1)⊕ψ(h2))^2`!
  let M : Int := sumRange (2 ^ n) (fun h1 => sumRange (2 ^ n) (fun h2 =>
    walshNat n (mulDerivNat g (h1 ^^^ h2)) (ψ h1 ^^^ ψ h2) *
    walshNat n (mulDerivNat g (h1 ^^^ h2)) (ψ h1 ^^^ ψ h2)))
  have hstep2 : S * S ≤ (N * N) * M := by
    -- Rewrite `S = ∑_{z, u} (Δ_z g)(u) · (∑_h chi2(z, ψ h) · (Δ_z g)(u ^^^ h))`!
    have hS_rew : S = sumRange (2 ^ n) (fun z => sumRange (2 ^ n) (fun u =>
        mulDerivNat g z u * sumRange (2 ^ n) (fun h => chi2Nat z (ψ h) * mulDerivNat g z (u ^^^ h)))) := by
      unfold S
      have hrow : ∀ h < 2 ^ n,
          walshNat n (mulDerivNat g h) (ψ h) * walshNat n (mulDerivNat g h) (ψ h) =
          sumRange (2 ^ n) (fun z => chi2Nat z (ψ h) *
            sumRange (2 ^ n) (fun u => mulDerivNat g z u * mulDerivNat g z (u ^^^ h))) := by
        intro h _
        rw [walsh_sq_autocorr n (mulDerivNat g h) (ψ h)]
        apply sumRange_congr; intro z _
        congr 1; apply sumRange_congr; intro u _
        unfold mulDerivNat
        have hcomm : (u ^^^ z) ^^^ h = (u ^^^ h) ^^^ z := by
          rw [Nat.xor_assoc, Nat.xor_comm z h, ← Nat.xor_assoc]
        rw [hcomm]; grind
      rw [sumRange_congr hrow, sumRange_swap]
      apply sumRange_congr; intro z _
      rw [sumRange_congr (fun h _ => (sumRange_mul_left (2 ^ n) (chi2Nat z (ψ h)) _).symm), sumRange_swap]
      apply sumRange_congr; intro u _
      rw [← sumRange_mul_left]
      apply sumRange_congr; intro h _; grind
    -- Apply Cauchy–Schwarz twice (outer on `z`, inner on `u`, using `(Δ_z g(u))^2 ≤ 1`)!
    have hcs_z := sumRange_cauchy_schwarz (2 ^ n) (fun _ => 1) (fun z =>
      sumRange (2 ^ n) (fun u =>
        mulDerivNat g z u * sumRange (2 ^ n) (fun h => chi2Nat z (ψ h) * mulDerivNat g z (u ^^^ h))))
    have hcs_z_L : sumRange (2 ^ n) (fun z => (1 : Int) * sumRange (2 ^ n) (fun u =>
        mulDerivNat g z u * sumRange (2 ^ n) (fun h => chi2Nat z (ψ h) * mulDerivNat g z (u ^^^ h)))) = S := by
      rw [hS_rew]; exact sumRange_congr (fun _ _ => Int.one_mul _)
    have hcs_z_1 : sumRange (2 ^ n) (fun _ => (1 : Int) * 1) = N := by
      rw [sumRange_const]; simp only [Int.mul_one, Int.natCast_pow]; rfl
    rw [hcs_z_L, hcs_z_1] at hcs_z
    have hinner_cs : ∀ z < 2 ^ n,
        (sumRange (2 ^ n) (fun u => mulDerivNat g z u *
          sumRange (2 ^ n) (fun h => chi2Nat z (ψ h) * mulDerivNat g z (u ^^^ h)))) ^ 2 ≤
        N * sumRange (2 ^ n) (fun u =>
          let t := sumRange (2 ^ n) (fun h => chi2Nat z (ψ h) * mulDerivNat g z (u ^^^ h))
          t * t) := by
      intro z hz
      have hcu := sumRange_cauchy_schwarz (2 ^ n) (fun u => mulDerivNat g z u)
        (fun u => sumRange (2 ^ n) (fun h => chi2Nat z (ψ h) * mulDerivNat g z (u ^^^ h)))
      have hd_le : sumRange (2 ^ n) (fun u => mulDerivNat g z u * mulDerivNat g z u) ≤ N := by
        have : sumRange (2 ^ n) (fun u => mulDerivNat g z u * mulDerivNat g z u) ≤
            sumRange (2 ^ n) (fun _ => 1) := by
          apply sumRange_le; intro u hu
          unfold mulDerivNat
          have h1 := hg u hu
          have h2 := hg (u ^^^ z) (xor_lt_two_pow n u z hu hz)
          have hrew : (g u * g (u ^^^ z)) * (g u * g (u ^^^ z)) = (g u * g u) * (g (u ^^^ z) * g (u ^^^ z)) := by grind
          rw [hrew]; exact Int.le_trans (Int.mul_le_mul h1 h2 (int_mul_self_nonneg _) (by omega)) (by omega)
        rwa [sumRange_const, Int.mul_one] at this
      exact Int.le_trans hcu (Int.mul_le_mul_of_nonneg_right hd_le (sumRange_nonneg (fun _ _ => int_mul_self_nonneg _)))
    have hsq_bound : S ^ 2 ≤ (N * N) * sumRange (2 ^ n) (fun z => sumRange (2 ^ n) (fun u =>
        let t := sumRange (2 ^ n) (fun h => chi2Nat z (ψ h) * mulDerivNat g z (u ^^^ h))
        t * t)) := by
      have h1 : sumRange (2 ^ n) (fun z =>
          sumRange (2 ^ n) (fun u => mulDerivNat g z u *
            sumRange (2 ^ n) (fun h => chi2Nat z (ψ h) * mulDerivNat g z (u ^^^ h))) *
          sumRange (2 ^ n) (fun u => mulDerivNat g z u *
            sumRange (2 ^ n) (fun h => chi2Nat z (ψ h) * mulDerivNat g z (u ^^^ h)))) ≤
          N * sumRange (2 ^ n) (fun z => sumRange (2 ^ n) (fun u =>
            let t := sumRange (2 ^ n) (fun h => chi2Nat z (ψ h) * mulDerivNat g z (u ^^^ h))
            t * t)) := by
        rw [← sumRange_mul_left]
        apply sumRange_le; intro z hz
        have := hinner_cs z hz
        simpa [Int.pow_succ] using this
      have h2 := Int.le_trans hcs_z (Int.mul_le_mul_of_nonneg_left h1 hNnn)
      rwa [← Int.mul_assoc] at h2
    -- Identify the double sum with `M`!
    have hM_eq : sumRange (2 ^ n) (fun z => sumRange (2 ^ n) (fun u =>
        let t := sumRange (2 ^ n) (fun h => chi2Nat z (ψ h) * mulDerivNat g z (u ^^^ h))
        t * t)) = M := by
      have hexp_u : ∀ z < 2 ^ n, ∀ u < 2 ^ n,
          sumRange (2 ^ n) (fun h => chi2Nat z (ψ h) * mulDerivNat g z (u ^^^ h)) *
          sumRange (2 ^ n) (fun h => chi2Nat z (ψ h) * mulDerivNat g z (u ^^^ h)) =
          sumRange (2 ^ n) (fun h1 => sumRange (2 ^ n) (fun h2 =>
            chi2Nat z (ψ h1 ^^^ ψ h2) * (mulDerivNat g z (u ^^^ h1) * mulDerivNat g z (u ^^^ h2)))) := by
        intro z _ u _
        rw [← sumRange_mul_right]
        apply sumRange_congr; intro h1 _
        rw [← sumRange_mul_left]
        apply sumRange_congr; intro h2 _
        rw [chi2Nat_xor_right]; grind
      rw [sumRange_congr (fun z hz => sumRange_congr (fun u hu => hexp_u z hz u hu))]
      -- Swap `u` inside `(h1, h2)` then swap `z` inside `(h1, h2)`!
      have hswap1 : ∀ z < 2 ^ n,
          sumRange (2 ^ n) (fun u => sumRange (2 ^ n) (fun h1 => sumRange (2 ^ n) (fun h2 =>
            chi2Nat z (ψ h1 ^^^ ψ h2) * (mulDerivNat g z (u ^^^ h1) * mulDerivNat g z (u ^^^ h2))))) =
          sumRange (2 ^ n) (fun h1 => sumRange (2 ^ n) (fun h2 =>
            chi2Nat z (ψ h1 ^^^ ψ h2) * sumRange (2 ^ n) (fun u =>
              mulDerivNat g (h1 ^^^ h2) u * mulDerivNat g (h1 ^^^ h2) (u ^^^ z)))) := by
        intro z _
        rw [sumRange_swap]
        apply sumRange_congr; intro h1 hh1
        rw [sumRange_swap]
        apply sumRange_congr; intro h2 _
        rw [sumRange_mul_left]
        congr 1
        rw [← sumRange_xor_bijection n h1 hh1]
        apply sumRange_congr; intro u _
        have hc1 : (h1 ^^^ u) ^^^ h1 = u := by rw [Nat.xor_comm h1 u, Nat.xor_assoc, Nat.xor_self, Nat.xor_zero]
        have hc2 : (h1 ^^^ u) ^^^ h2 = u ^^^ (h1 ^^^ h2) := by
          rw [Nat.xor_comm h1 u, Nat.xor_assoc]
        rw [hc1, hc2]
        unfold mulDerivNat
        have hc3 : (u ^^^ (h1 ^^^ h2)) ^^^ z = (u ^^^ z) ^^^ (h1 ^^^ h2) := by
          rw [Nat.xor_assoc, Nat.xor_comm (h1 ^^^ h2) z, ← Nat.xor_assoc]
        rw [hc3]; grind
      rw [sumRange_congr hswap1, sumRange_swap]
      apply sumRange_congr; intro h1 _
      rw [sumRange_swap]
      apply sumRange_congr; intro h2 _
      exact (walsh_sq_autocorr n (mulDerivNat g (h1 ^^^ h2)) (ψ h1 ^^^ ψ h2)).symm
    rw [hM_eq] at hsq_bound
    simpa [Int.pow_succ] using hsq_bound
  -- Step 3: `M^2 ≤ graphEnergy n ψ * (N * u3Sum n g)` via Cauchy–Schwarz on `(w, ξ)`!
  have hstep3 : M * M ≤ graphEnergy n ψ * (N * u3Sum n g) := by
    -- Express `M = ∑_{w, ξ} graphPairCount n ψ w ξ * W(Δ_w g, ξ)^2`!
    have hM_grp : M = sumRange (2 ^ n) (fun w => sumRange (2 ^ n) (fun ξ =>
        graphPairCount n ψ w ξ *
        (walshNat n (mulDerivNat g w) ξ * walshNat n (mulDerivNat g w) ξ))) := by
      unfold M graphPairCount
      have hcell : ∀ h1 < 2 ^ n, ∀ h2 < 2 ^ n,
          walshNat n (mulDerivNat g (h1 ^^^ h2)) (ψ h1 ^^^ ψ h2) *
          walshNat n (mulDerivNat g (h1 ^^^ h2)) (ψ h1 ^^^ ψ h2) =
          sumRange (2 ^ n) (fun w => sumRange (2 ^ n) (fun ξ =>
            (if (h1 ^^^ h2) = w ∧ (ψ h1 ^^^ ψ h2) = ξ then (1 : Int) else 0) *
            (walshNat n (mulDerivNat g w) ξ * walshNat n (mulDerivNat g w) ξ))) := by
        intro h1 hh1 h2 hh2
        have hw_lt : h1 ^^^ h2 < 2 ^ n := xor_lt_two_pow n h1 h2 hh1 hh2
        have hξ_lt : ψ h1 ^^^ ψ h2 < 2 ^ n := xor_lt_two_pow n (ψ h1) (ψ h2) (hψ_lt h1 hh1) (hψ_lt h2 hh2)
        have hrow : ∀ w < 2 ^ n,
            sumRange (2 ^ n) (fun ξ =>
              (if (h1 ^^^ h2) = w ∧ (ψ h1 ^^^ ψ h2) = ξ then (1 : Int) else 0) *
              (walshNat n (mulDerivNat g w) ξ * walshNat n (mulDerivNat g w) ξ)) =
            if w = h1 ^^^ h2 then
              walshNat n (mulDerivNat g (h1 ^^^ h2)) (ψ h1 ^^^ ψ h2) *
              walshNat n (mulDerivNat g (h1 ^^^ h2)) (ψ h1 ^^^ ψ h2)
            else 0 := by
          intro w _
          by_cases hw : w = h1 ^^^ h2
          · subst hw
            simp only [↓reduceIte, true_and]
            have hcongr : sumRange (2 ^ n) (fun ξ =>
                (if ψ h1 ^^^ ψ h2 = ξ then (1 : Int) else 0) *
                (walshNat n (mulDerivNat g (h1 ^^^ h2)) ξ * walshNat n (mulDerivNat g (h1 ^^^ h2)) ξ)) =
                sumRange (2 ^ n) (fun ξ => if ξ = ψ h1 ^^^ ψ h2 then
                  walshNat n (mulDerivNat g (h1 ^^^ h2)) (ψ h1 ^^^ ψ h2) *
                  walshNat n (mulDerivNat g (h1 ^^^ h2)) (ψ h1 ^^^ ψ h2) else 0) := by
              apply sumRange_congr; intro ξ _
              by_cases hξ : ξ = ψ h1 ^^^ ψ h2
              · subst hξ; simp
              · have hne : ψ h1 ^^^ ψ h2 ≠ ξ := fun h => hξ h.symm
                simp [hξ, hne]
            rw [hcongr, sumRange_single (2 ^ n) (ψ h1 ^^^ ψ h2) hξ_lt]
          · simp only [hw, ↓reduceIte]
            have hne : h1 ^^^ h2 ≠ w := fun h => hw h.symm
            rw [sumRange_congr (g := fun _ => 0)]
            · exact sumRange_zero _
            · intro ξ _; simp [hne]
        rw [sumRange_congr hrow, sumRange_single (2 ^ n) (h1 ^^^ h2) hw_lt]
      rw [sumRange_congr (fun h1 hh1 => sumRange_congr (fun h2 hh2 => hcell h1 hh1 h2 hh2))]
      -- Swap `(h1, h2)` inside `(w, ξ)`!
      rw [sumRange_congr (fun h1 _ => sumRange_swap (2 ^ n) (2 ^ n) _), sumRange_swap]
      have hsw2 : ∀ w < 2 ^ n,
          sumRange (2 ^ n) (fun h1 => sumRange (2 ^ n) (fun h2 => sumRange (2 ^ n) (fun ξ =>
            (if h1 ^^^ h2 = w ∧ ψ h1 ^^^ ψ h2 = ξ then (1 : Int) else 0) *
            (walshNat n (mulDerivNat g w) ξ * walshNat n (mulDerivNat g w) ξ)))) =
          sumRange (2 ^ n) (fun ξ =>
            sumRange (2 ^ n) (fun h1 => sumRange (2 ^ n) (fun h2 =>
              if h1 ^^^ h2 = w ∧ ψ h1 ^^^ ψ h2 = ξ then (1 : Int) else 0)) *
            (walshNat n (mulDerivNat g w) ξ * walshNat n (mulDerivNat g w) ξ)) := by
        intro w _
        rw [sumRange_congr (fun h1 _ => sumRange_swap (2 ^ n) (2 ^ n) _), sumRange_swap]
        apply sumRange_congr; intro ξ _
        rw [← sumRange_mul_right]
        apply sumRange_congr; intro h1 _
        rw [← sumRange_mul_right]
      exact sumRange_congr hsw2
    -- Apply 2D Cauchy–Schwarz over `(w, ξ)` (flatten `w * 2^n + ξ < 2^n * 2^n`!)
    have hcs_2d : ∀ (a b : Nat → Nat → Int),
        (sumRange (2 ^ n) (fun w => sumRange (2 ^ n) (fun ξ => a w ξ * b w ξ))) ^ 2 ≤
        sumRange (2 ^ n) (fun w => sumRange (2 ^ n) (fun ξ => a w ξ * a w ξ)) *
        sumRange (2 ^ n) (fun w => sumRange (2 ^ n) (fun ξ => b w ξ * b w ξ)) := by
      intro a b
      have hflat : ∀ (k : Nat) (F : Nat → Nat → Int),
          sumRange (k * 2 ^ n) (fun t => F (t / 2 ^ n) (t % 2 ^ n)) =
          sumRange k (fun w => sumRange (2 ^ n) (fun ξ => F w ξ)) := by
        intro k F
        induction k with
        | zero => simp [sumRange]
        | succ k ihk =>
          have hm : (k + 1) * 2 ^ n = k * 2 ^ n + 2 ^ n := by rw [Nat.add_mul, Nat.one_mul]
          rw [hm, sumRange_split, ihk]
          simp only [sumRange]; congr 1
          apply sumRange_congr; intro ξ hξ
          have hd : (k * 2 ^ n + ξ) / 2 ^ n = k := by
            rw [Nat.add_comm, Nat.add_mul_div_right _ _ (Nat.pow_pos (by omega)),
                Nat.div_eq_of_lt hξ, Nat.zero_add]
          have hmd : (k * 2 ^ n + ξ) % 2 ^ n = ξ := by
            rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hξ]
          rw [hd, hmd]
      have hcs := sumRange_cauchy_schwarz (2 ^ n * 2 ^ n)
        (fun t => a (t / 2 ^ n) (t % 2 ^ n))
        (fun t => b (t / 2 ^ n) (t % 2 ^ n))
      rw [hflat (2 ^ n) (fun w ξ => a w ξ * b w ξ),
          hflat (2 ^ n) (fun w ξ => a w ξ * a w ξ),
          hflat (2 ^ n) (fun w ξ => b w ξ * b w ξ)] at hcs
      exact hcs
    have hcsM := hcs_2d (graphPairCount n ψ)
      (fun w ξ => walshNat n (mulDerivNat g w) ξ * walshNat n (mulDerivNat g w) ξ)
    rw [← hM_grp, u3_eq_deriv_walsh_fourth n g] at hcsM
    simpa [Int.pow_succ, graphEnergy] using hcsM
  -- Step 4: Chain Steps 1, 2, 3 and cancel `u3Sum n g > 0`!
  have hM_nn : 0 ≤ M := sumRange_nonneg (fun _ _ => sumRange_nonneg (fun _ _ => int_mul_self_nonneg _))
  have hS4 : (S * S) * (S * S) ≤ ((N * N) * (N * N)) * (graphEnergy n ψ * (N * u3Sum n g)) := by
    have h1 := Int.mul_le_mul hstep2 hstep2 (int_mul_self_nonneg S) (Int.mul_nonneg (int_mul_self_nonneg N) hM_nn)
    have h2 : ((N * N) * M) * ((N * N) * M) = ((N * N) * (N * N)) * (M * M) := by grind
    rw [h2] at h1
    exact Int.le_trans h1 (Int.mul_le_mul_of_nonneg_left hstep3 (int_mul_self_nonneg (N * N)))
  have hu3_4 : (u3Sum n g) ^ 4 ≤ (N ^ 4) * ((S * S) * (S * S)) := by
    have h1 := Int.mul_le_mul hstep1 hstep1 hu3_nn (Int.mul_nonneg hNnn hS_nn)
    have h2 := Int.mul_le_mul h1 h1 (int_mul_self_nonneg (u3Sum n g)) (int_mul_self_nonneg (N * S))
    have hL : (u3Sum n g * u3Sum n g) * (u3Sum n g * u3Sum n g) = (u3Sum n g) ^ 4 := by simp [Int.pow_succ]; grind
    have hR : ((N * S) * (N * S)) * ((N * S) * (N * S)) = N ^ 4 * ((S * S) * (S * S)) := by simp [Int.pow_succ]; grind
    rwa [hL, hR] at h2
  have hchain : u3Sum n g * (u3Sum n g) ^ 3 ≤ u3Sum n g * (N ^ 9 * graphEnergy n ψ) := by
    have h1 := Int.le_trans hu3_4 (Int.mul_le_mul_of_nonneg_left hS4 (Int.pow_nonneg hNnn))
    have hL : u3Sum n g * (u3Sum n g) ^ 3 = (u3Sum n g) ^ 4 := by simp [Int.pow_succ]; grind
    have hR : N ^ 4 * (((N * N) * (N * N)) * (graphEnergy n ψ * (N * u3Sum n g))) =
        u3Sum n g * (N ^ 9 * graphEnergy n ψ) := by simp [Int.pow_succ]; grind
    rw [hL, ← hR]; exact h1
  exact Int.le_of_mul_le_mul_left hchain hu3_pos

/-- **UNCONDITIONAL M04 QUANTITATIVE `U^4(𝔽_2^n)` BILINEAR PHASE-GRAPH ADDITIVE ENERGY (EXACT CONSTANT 1):**
    For EVERY `n : Nat`, EVERY bounded `f : 𝔽_2^n → {-1, 0, 1}`, and EVERY bilinear phase selector
    `φ : 𝔽_2^n → 𝔽_2^n → 𝔽_2^n` choosing a Walsh peak of `Δ_{h_1} Δ_{h_2} f`:
      `(u4Sum n f)^3 ≤ (2^n)^11 * ∑_{h_1 < 2^n} graphEnergy n (φ h_1)`!
    (Tight with exact constant `1` at `f ≡ 1`, lifting Gowers–Samorodnitsky from M03 `U^3` to M04 `U^4`!) -/
theorem u4_bilinear_phase_graph_energy_exact (n : Nat) (f : Nat → Int) (φ : Nat → Nat → Nat)
    (hf : ∀ x < 2 ^ n, f x * f x ≤ 1)
    (hφ_lt : ∀ h1 < 2 ^ n, ∀ h2 < 2 ^ n, φ h1 h2 < 2 ^ n)
    (hpeak : ∀ h1 < 2 ^ n, ∀ h2 < 2 ^ n, ∀ ξ < 2 ^ n,
      walshNat n (mulDerivNat (mulDerivNat f h1) h2) ξ *
      walshNat n (mulDerivNat (mulDerivNat f h1) h2) ξ ≤
      walshNat n (mulDerivNat (mulDerivNat f h1) h2) (φ h1 h2) *
      walshNat n (mulDerivNat (mulDerivNat f h1) h2) (φ h1 h2)) :
    (u4Sum n f) ^ 3 ≤
      ((2 ^ n : Int)) ^ 11 * sumRange (2 ^ n) (fun h1 => graphEnergy n (φ h1)) := by
  have hjensen := sumRange_cube_jensen (2 ^ n) (fun h1 => u3Sum n (mulDerivNat f h1))
    (fun h1 _ => u3Sum_nonneg n (mulDerivNat f h1))
  have hfiber : sumRange (2 ^ n) (fun h1 => (u3Sum n (mulDerivNat f h1)) ^ 3) ≤
      ((2 ^ n : Int)) ^ 9 * sumRange (2 ^ n) (fun h1 => graphEnergy n (φ h1)) := by
    rw [← sumRange_mul_left]
    apply sumRange_le; intro h1 hh1
    apply u3_phase_graph_energy_exact n (mulDerivNat f h1) (φ h1)
    · intro x hx
      unfold mulDerivNat
      have h1b := hf x hx
      have h2b := hf (x ^^^ h1) (xor_lt_two_pow n x h1 hx hh1)
      have hrew : (f x * f (x ^^^ h1)) * (f x * f (x ^^^ h1)) = (f x * f x) * (f (x ^^^ h1) * f (x ^^^ h1)) := by grind
      rw [hrew]; exact Int.le_trans (Int.mul_le_mul h1b h2b (int_mul_self_nonneg _) (by omega)) (by omega)
    · exact hφ_lt h1 hh1
    · exact hpeak h1 hh1
  have hN2_nn : (0 : Int) ≤ ((2 ^ n : Int)) ^ 2 :=
    Int.pow_nonneg (Int.le_of_lt (two_pow_int_pos n))
  have hcomb := Int.le_trans hjensen (Int.mul_le_mul_of_nonneg_left hfiber hN2_nn)
  have hcast : (((2 ^ n : Nat) : Int) ^ 2) = ((2 ^ n : Int)) ^ 2 := by rw [Int.natCast_pow]; rfl
  rw [hcast] at hcomb
  have hexp : ((2 ^ n : Int)) ^ 2 * (((2 ^ n : Int)) ^ 9 * sumRange (2 ^ n) (fun h1 => graphEnergy n (φ h1))) =
      ((2 ^ n : Int)) ^ 11 * sumRange (2 ^ n) (fun h1 => graphEnergy n (φ h1)) := by
    rw [← Int.mul_assoc, ← Int.pow_add]
  rwa [hexp] at hcomb

/-- **EXACT `S_3`-SYMMETRY OF THE 3RD DISCRETE PHASE DERIVATIVE (`M04`, `U^4` INVERSE SYMMETRY):**
    For EVERY Boolean phase `θ : Nat → Bool` on `𝔽_2^n`, its 3rd discrete derivative
    `D_3 θ(x, h_1, h_2, h_3)` is unconditionally invariant under ALL 6 permutations of `(h_1, h_2, h_3)`! -/
def thirdDerivPhase (θ : Nat → Bool) (x h1 h2 h3 : Nat) : Bool :=
  xor (xor (xor (θ x) (θ (x ^^^ h1))) (xor (θ (x ^^^ h2)) (θ ((x ^^^ h1) ^^^ h2))))
      (xor (xor (θ (x ^^^ h3)) (θ ((x ^^^ h1) ^^^ h3)))
           (xor (θ ((x ^^^ h2) ^^^ h3)) (θ (((x ^^^ h1) ^^^ h2) ^^^ h3))))

theorem thirdDerivPhase_S3_symm (θ : Nat → Bool) (x h1 h2 h3 : Nat) :
    thirdDerivPhase θ x h1 h2 h3 = thirdDerivPhase θ x h2 h1 h3 ∧
    thirdDerivPhase θ x h1 h2 h3 = thirdDerivPhase θ x h1 h3 h2 ∧
    thirdDerivPhase θ x h1 h2 h3 = thirdDerivPhase θ x h3 h2 h1 := by
  have h12 : (x ^^^ h2) ^^^ h1 = (x ^^^ h1) ^^^ h2 := by rw [Nat.xor_assoc, Nat.xor_comm h2 h1, ← Nat.xor_assoc]
  have h13 : (x ^^^ h3) ^^^ h1 = (x ^^^ h1) ^^^ h3 := by rw [Nat.xor_assoc, Nat.xor_comm h3 h1, ← Nat.xor_assoc]
  have h23 : (x ^^^ h3) ^^^ h2 = (x ^^^ h2) ^^^ h3 := by rw [Nat.xor_assoc, Nat.xor_comm h3 h2, ← Nat.xor_assoc]
  have h123b : ((x ^^^ h1) ^^^ h3) ^^^ h2 = ((x ^^^ h1) ^^^ h2) ^^^ h3 := by
    rw [Nat.xor_assoc (x ^^^ h1) h3 h2, Nat.xor_comm h3 h2, ← Nat.xor_assoc]
  have h123c : ((x ^^^ h2) ^^^ h3) ^^^ h1 = ((x ^^^ h1) ^^^ h2) ^^^ h3 := by
    rw [Nat.xor_assoc (x ^^^ h2) h3 h1, Nat.xor_comm h3 h1, ← Nat.xor_assoc, h12]
  unfold thirdDerivPhase
  rw [h12, h13, h23, h123b, h123c]
  refine ⟨?_, ?_, ?_⟩ <;>
    (cases θ x <;> cases θ (x ^^^ h1) <;> cases θ (x ^^^ h2) <;> cases θ (x ^^^ h3) <;>
     cases θ ((x ^^^ h1) ^^^ h2) <;> cases θ ((x ^^^ h1) ^^^ h3) <;>
     cases θ ((x ^^^ h2) ^^^ h3) <;> cases θ (((x ^^^ h1) ^^^ h2) ^^^ h3) <;> rfl)

end M04Frontier.GowersU4AndAllOrder
