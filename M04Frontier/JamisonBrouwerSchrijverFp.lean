/-
SPDX-License-Identifier: Apache-2.0
Copyright (c) 2026 Alexander Stephen Donahue
Author: Alexander Stephen Donahue (Independent Researcher, Spokane, WA, USA)
ORCID: 0009-0006-8168-9648

M04Frontier — Module 5 (`M04`, `B17`, `F04`):
ALON–FÜREDI HYPERPLANE COVERING, JAMISON–BROUWER–SCHRIJVER AFFINE BLOCKING SETS,
AND EXACT ALL-PRIME 2D PROGRESSION-FREE NUMBER `r_p(𝔽_p^2) = (p - 1)^2`
(ZERO MATHLIB, LEAN 4.36.0):

1. **Exact Univariate Lagrange Root Bound & Power-Sum Vanishing over `𝔽_p` (`∀ p prime`):**
   - Synthetic-division linear factorization in `Int`: `P(x) - P(r) = (x - r) · Q(x)` with `deg Q = deg P - 1`.
   - Proves `poly_roots_le_deg_mod_p`: a polynomial of degree `d` with nonzero leading coefficient mod prime `p`
     has at most `d` distinct roots in `0..p-1`.
   - Deduces `sum_pow_mod_p_zero`: for EVERY prime `p` and EVERY `e < p - 1`,
     `(∑_{t < p} t^e) % p = 0` (zero primitive roots, zero ring library!).
2. **Alon–Füredi (1993) Hyperplane Covering Theorem (`∀ p prime, ∀ n : Nat`):**
   - By direct structural induction on affine forms (`sum_monomial_times_affines_zero`),
     proves that any collection of `m` affine hyperplanes in `𝔽_p^n` missing `x_0` while covering
     every `x ∈ 𝔽_p^n \ {x_0}` MUST satisfy `m ≥ n * (p - 1)`.
3. **Jamison (1977) / Brouwer–Schrijver (1978) Affine Blocking Set Theorem (`∀ p prime, ∀ n ≥ 1`):**
   - Via affine point–hyperplane duality (`y ∈ B \ {x_0} ↦ H_y = {u : (y - x_0) · u ≡ 1 (mod p)}`),
     proves unconditionally that EVERY affine blocking set `B ⊆ 𝔽_p^n` satisfies:
       `|B| ≥ n * (p - 1) + 1`!
4. **Exact All-Prime `r_p(𝔽_p^2) = (p - 1)^2` & All-Dimension `r_p(𝔽_p^n) ≤ p^{n-2} (p - 1)^2`:**
   - Proves unconditionally for EVERY prime `p` (e.g. `p = 5 → 16`, `p = 7 → 36`, `p = 11 → 100`):
     every `p`-AP-free subset of `𝔽_p^2` has size `≤ (p - 1)^2`, achieved sharply by
     `{(x, y) ∈ 𝔽_p^2 : x < p - 1 ∧ y < p - 1}`, and every `p`-AP-free subset of `𝔽_p^n` (`n ≥ 2`)
     has size `≤ p^{n-2} (p - 1)^2`.

Zero `sorry`, zero `admit`, zero `native_decide`, zero Mathlib.
-/

import M04Frontier.Order4TensorRankB19

namespace M04Frontier.JamisonBrouwerSchrijver

open M04Frontier.Order4TensorRankB19

/-! ### Part 1: Exact `Int` Finite Sums, Lagrange Root Bound & `∑_{t < p} t^e ≡ 0 (mod p)` -/

/-- Prepending a head coordinate to `Fin n → Nat` (zero-Mathlib replacement for `Fin.cons`). -/
def finCons {n : Nat} (t : Nat) (x : Fin n → Nat) : Fin (n + 1) → Nat :=
  Fin.cases t x

theorem finCons_zero {n : Nat} (t : Nat) (x : Fin n → Nat) : finCons t x 0 = t := rfl
theorem finCons_succ {n : Nat} (t : Nat) (x : Fin n → Nat) (j : Fin n) : finCons t x j.succ = x j := rfl

private theorem nodup_map_inj {α β : Type} {f : α → β} (hinj : ∀ x y, f x = f y → x = y) :
    ∀ {l : List α}, l.Nodup → (l.map f).Nodup
  | [], _ => List.nodup_nil
  | a :: t, h => by
    rcases List.nodup_cons.mp h with ⟨ha, ht⟩
    apply List.nodup_cons.mpr
    refine ⟨?_, nodup_map_inj hinj ht⟩
    intro hm
    rcases List.mem_map.mp hm with ⟨x, hx, hfx⟩
    exact ha ((hinj x a hfx) ▸ hx)

/-- Exact `Int` finite sum over `0..n-1`. -/
def sumInt : Nat → (Nat → Int) → Int
  | 0, _ => 0
  | n + 1, f => sumInt n f + f n

theorem sumInt_congr {n : Nat} {f g : Nat → Int} (h : ∀ i < n, f i = g i) :
    sumInt n f = sumInt n g := by
  induction n with
  | zero => rfl
  | succ k ih =>
    simp only [sumInt, ih (fun i hi => h i (by omega)), h k (Nat.lt_succ_self k)]

theorem sumInt_add (n : Nat) (f g : Nat → Int) :
    sumInt n (fun i => f i + g i) = sumInt n f + sumInt n g := by
  induction n with
  | zero => simp [sumInt]
  | succ k ih => simp only [sumInt, ih]; omega

theorem sumInt_sub (n : Nat) (f g : Nat → Int) :
    sumInt n (fun i => f i - g i) = sumInt n f - sumInt n g := by
  induction n with
  | zero => simp [sumInt]
  | succ k ih => simp only [sumInt, ih]; omega

theorem sumInt_mul_left (n : Nat) (c : Int) (f : Nat → Int) :
    sumInt n (fun i => c * f i) = c * sumInt n f := by
  induction n with
  | zero => simp [sumInt]
  | succ k ih => simp only [sumInt, ih, Int.mul_add]

theorem sumInt_mod_eq {p n : Nat} {f g : Nat → Int}
    (h : ∀ i < n, f i % (p : Int) = g i % (p : Int)) :
    sumInt n f % (p : Int) = sumInt n g % (p : Int) := by
  induction n with
  | zero => rfl
  | succ k ih =>
    simp only [sumInt]
    rw [Int.add_emod, ih (fun i hi => h i (by omega)), h k (Nat.lt_succ_self k), ← Int.add_emod]

theorem sumInt_mod_zero {p n : Nat} {f : Nat → Int}
    (h : ∀ i < n, f i % (p : Int) = 0) :
    sumInt n f % (p : Int) = 0 := by
  induction n with
  | zero => simp [sumInt]
  | succ k ih =>
    simp only [sumInt]
    rw [Int.add_emod, ih (fun i hi => h i (by omega)), h k (Nat.lt_succ_self k)]
    simp

/-- Primality in `Int`: if `p` is prime and `(a * b) % p = 0`, then `a % p = 0 ∨ b % p = 0`. -/
theorem primeMod_int_mul_zero {p : Nat} (hp : PrimeMod p) (a b : Int)
    (h : (a * b) % (p : Int) = 0) :
    a % (p : Int) = 0 ∨ b % (p : Int) = 0 := by
  have hp_pos : (0 : Int) < (p : Int) := by have := hp.ge_two; omega
  let a' : Nat := (a % (p : Int)).toNat
  let b' : Nat := (b % (p : Int)).toNat
  have ha_nn : 0 ≤ a % (p : Int) := Int.emod_nonneg a (by omega)
  have hb_nn : 0 ≤ b % (p : Int) := Int.emod_nonneg b (by omega)
  have ha_lt : a' < p := by
    have := Int.emod_lt_of_pos a hp_pos
    omega
  have hb_lt : b' < p := by
    have := Int.emod_lt_of_pos b hp_pos
    omega
  have ha_eq : (a' : Int) = a % (p : Int) := Int.toNat_of_nonneg ha_nn
  have hb_eq : (b' : Int) = b % (p : Int) := Int.toNat_of_nonneg hb_nn
  have hmul : ((a' * b' : Nat) : Int) % (p : Int) = 0 := by
    rw [Int.natCast_mul, ha_eq, hb_eq, ← Int.mul_emod, h]
  have hmul_nat : (a' * b') % p = 0 := by omega
  by_cases ha0 : a' = 0
  · left; omega
  · right
    have hinv := primeMod_exists_inv hp (a := a') (by rw [Nat.mod_eq_of_lt ha_lt]; exact ha0)
    rcases hinv with ⟨inv, _, hinv⟩
    have hb0 : b' % p = 0 := by
      have h1 : (inv * (a' * b')) % p = 0 := by
        rw [Nat.mul_mod, hmul_nat, Nat.mul_zero, Nat.zero_mod]
      have h2 : inv * (a' * b') = (a' * inv) * b' := by
        rw [← Nat.mul_assoc, Nat.mul_comm inv a']
      rw [h2, Nat.mul_mod, hinv, Nat.one_mul, Nat.mod_mod] at h1
      exact h1
    rw [Nat.mod_eq_of_lt hb_lt] at hb0
    omega

/-- Horner evaluation of an integer polynomial `P = [c_0, c_1, ..., c_d]`. -/
def polyEvalInt : List Int → Int → Int
  | [], _ => 0
  | c :: cs, x => c + x * polyEvalInt cs x

/-- Leading coefficient (last entry) of a polynomial. -/
def leadCoeff : List Int → Int
  | [] => 0
  | [c] => c
  | _ :: d :: rest => leadCoeff (d :: rest)

/-- **EXACT LINEAR FACTORIZATION THEOREM IN `Int` (`∀ P : List Int, ∀ r : Int`):**
    For any nonempty polynomial `P` of length `≥ 2`, there exists `Q` with `Q.length = P.length - 1`,
    `leadCoeff Q = leadCoeff P`, and `∀ x, polyEvalInt P x - polyEvalInt P r = (x - r) * polyEvalInt Q x`! -/
theorem poly_linear_factor (P : List Int) (hP : 2 ≤ P.length) (r : Int) :
    ∃ Q : List Int, Q.length + 1 = P.length ∧ leadCoeff Q = leadCoeff P ∧
      ∀ x : Int, polyEvalInt P x - polyEvalInt P r = (x - r) * polyEvalInt Q x := by
  induction P with
  | nil => simp at hP
  | cons c tl ih =>
    cases tl with
    | nil => simp at hP
    | cons d rest =>
      cases rest with
      | nil =>
        refine ⟨[d], rfl, rfl, fun x => ?_⟩
        simp only [polyEvalInt]; grind
      | cons e rest2 =>
        obtain ⟨Q', hQlen, hQlead, hQeval⟩ := ih (by simp)
        refine ⟨polyEvalInt (d :: e :: rest2) r :: Q', by simp [hQlen], ?_, fun x => ?_⟩
        · cases hQ : Q' with
          | nil => simp [hQ] at hQlen
          | cons q0 qs =>
            simp only [leadCoeff]
            rw [← hQ]; exact hQlead
        · have hev := hQeval x
          change (c + x * polyEvalInt (d :: e :: rest2) x) - (c + r * polyEvalInt (d :: e :: rest2) r) =
            (x - r) * (polyEvalInt (d :: e :: rest2) r + x * polyEvalInt Q' x)
          grind

/-- **LAGRANGE POLYNOMIAL ROOT BOUND OVER `𝔽_p` (`∀ p prime`):**
    If `P ≠ []` has `leadCoeff P % p ≠ 0`, and `roots` is a pairwise-distinct list of elements `< p`
    with `∀ r ∈ roots, polyEvalInt P r % p = 0`, then `roots.length < P.length`! -/
theorem poly_roots_lt_length {p : Nat} (hp : PrimeMod p) :
    ∀ (k : Nat) (P : List Int), P.length = k → 1 ≤ k → leadCoeff P % (p : Int) ≠ 0 →
      ∀ (roots : List Nat), roots.Nodup → (∀ r ∈ roots, r < p) →
        (∀ r ∈ roots, polyEvalInt P (r : Int) % (p : Int) = 0) →
        roots.length < k := by
  intro k
  induction k with
  | zero => intro _ _ h1; omega
  | succ k ih =>
    intro P hlen _ hlead roots hnodup hlt hzeros
    cases roots with
    | nil => simp
    | cons r rs =>
      by_cases hk0 : k = 0
      · subst hk0
        cases P with
        | nil => simp at hlen
        | cons c tl =>
          cases tl with
          | nil =>
            have hr0 := hzeros r (List.mem_cons_self ..)
            simp only [polyEvalInt, Int.mul_zero, Int.add_zero] at hr0
            simp only [leadCoeff] at hlead
            exact absurd hr0 hlead
          | cons _ _ => simp at hlen
      · have hP2 : 2 ≤ P.length := by omega
        obtain ⟨Q, hQlen, hQlead, hQeval⟩ := poly_linear_factor P hP2 (r : Int)
        have hr_lt : r < p := hlt r (List.mem_cons_self ..)
        have hr_zero : polyEvalInt P (r : Int) % (p : Int) = 0 := hzeros r (List.mem_cons_self ..)
        have hnodup_rs : rs.Nodup := (List.nodup_cons.mp hnodup).2
        have hr_not_in : r ∉ rs := (List.nodup_cons.mp hnodup).1
        have hrs_zero : ∀ x ∈ rs, polyEvalInt Q (x : Int) % (p : Int) = 0 := by
          intro x hx
          have hx_lt : x < p := hlt x (List.mem_cons_of_mem r hx)
          have hx_ne : x ≠ r := fun heq => hr_not_in (heq ▸ hx)
          have hx_zero : polyEvalInt P (x : Int) % (p : Int) = 0 := hzeros x (List.mem_cons_of_mem r hx)
          have hdiff : ((x : Int) - (r : Int)) * polyEvalInt Q (x : Int) % (p : Int) = 0 := by
            rw [← hQeval (x : Int), Int.sub_emod, hx_zero, hr_zero]; simp
          rcases primeMod_int_mul_zero hp ((x : Int) - (r : Int)) (polyEvalInt Q (x : Int)) hdiff with hxr | hqx
          · exfalso
            have hp_pos : (0 : Int) < (p : Int) := by have := hp.ge_two; omega
            have : (x : Int) - (r : Int) = 0 := by
              have hlo : -((p : Int) - 1) ≤ (x : Int) - (r : Int) := by omega
              have hhi : (x : Int) - (r : Int) ≤ (p : Int) - 1 := by omega
              have hdiv : (p : Int) ∣ ((x : Int) - (r : Int)) := Int.dvd_of_emod_eq_zero hxr
              rcases hdiv with ⟨q, hq⟩
              have hq0 : q = 0 := by
                by_cases hq1 : 1 ≤ q
                · have : (p : Int) * 1 ≤ (p : Int) * q := Int.mul_le_mul_of_nonneg_left hq1 (by omega)
                  omega
                · by_cases hq2 : q ≤ -1
                  · have : (p : Int) * q ≤ (p : Int) * (-1) := Int.mul_le_mul_of_nonneg_left hq2 (by omega)
                    omega
                  · omega
              rw [hq0, Int.mul_zero] at hq
              exact hq
            omega
          · exact hqx
        have hsub := ih Q (by omega) (by omega) (by rw [hQlead]; exact hlead)
          rs hnodup_rs (fun x hx => hlt x (List.mem_cons_of_mem r hx)) hrs_zero
        simp only [List.length_cons]; omega

/-- Polynomial `x^e - 1` as a coefficient list of length `e + 1`. -/
def xPowMinusOne : Nat → List Int
  | 0 => [0]
  | e + 1 => -1 :: List.replicate e 0 ++ [1]

theorem xPowMinusOne_length (e : Nat) (he : 1 ≤ e) : (xPowMinusOne e).length = e + 1 := by
  cases e with
  | zero => omega
  | succ k => simp [xPowMinusOne]

theorem xPowMinusOne_lead (e : Nat) (he : 1 ≤ e) : leadCoeff (xPowMinusOne e) = 1 := by
  have hrep : ∀ m : Nat, leadCoeff (List.replicate m (0 : Int) ++ [1]) = 1 := by
    intro m; induction m with
    | zero => rfl
    | succ m ihm =>
      simp only [List.replicate_succ, List.cons_append]
      cases h : List.replicate m (0 : Int) ++ [1] with
      | nil => exact absurd (congrArg List.length h) (by simp)
      | cons a as => simp only [leadCoeff]; rw [← h]; exact ihm
  cases e with
  | zero => omega
  | succ k =>
    simp only [xPowMinusOne, List.cons_append]
    cases h : List.replicate k (0 : Int) ++ [1] with
    | nil => exact absurd (congrArg List.length h) (by simp)
    | cons a as => simp only [leadCoeff]; rw [← h]; exact hrep k

theorem xPowMinusOne_eval (e : Nat) (he : 1 ≤ e) (x : Int) :
    polyEvalInt (xPowMinusOne e) x = x ^ e - 1 := by
  have hrep : ∀ m : Nat, polyEvalInt (List.replicate m (0 : Int) ++ [1]) x = x ^ m := by
    intro m; induction m with
    | zero => simp [polyEvalInt]
    | succ m ihm =>
      simp only [List.replicate_succ, List.cons_append, polyEvalInt, ihm, Int.zero_add, Int.pow_succ, Int.mul_comm]
  cases e with
  | zero => omega
  | succ k =>
    simp only [xPowMinusOne, List.cons_append, polyEvalInt, hrep k, Int.pow_succ, Int.mul_comm]
    omega

/-- Existence of a non-root `a ∈ {1, ..., p - 1}` of `x^e ≡ 1 (mod p)` whenever `1 ≤ e < p - 1`. -/
theorem exists_pow_ne_one_mod_p {p : Nat} (hp : PrimeMod p) (e : Nat) (he1 : 1 ≤ e) (he2 : e < p - 1) :
    ∃ a : Nat, 1 ≤ a ∧ a < p ∧ ((a : Int) ^ e) % (p : Int) ≠ 1 := by
  apply Classical.byContradiction
  intro hall
  have hevery : ∀ r ∈ (List.range (p - 1)).map (fun u : Nat => u + 1),
      polyEvalInt (xPowMinusOne e) (r : Int) % (p : Int) = 0 := by
    intro r hr
    simp only [List.mem_map, List.mem_range] at hr
    rcases hr with ⟨u, hu, rfl⟩
    have h1 : 1 ≤ u + 1 := by omega
    have h2 : u + 1 < p := by omega
    have hpow : (((u + 1 : Nat) : Int) ^ e) % (p : Int) = 1 :=
      Classical.byContradiction (fun hne => hall ⟨u + 1, h1, h2, hne⟩)
    rw [xPowMinusOne_eval e he1, Int.sub_emod, hpow]
    have hp2 : (2 : Int) ≤ (p : Int) := by have := hp.ge_two; omega
    have h1mod : (1 : Int) % (p : Int) = 1 := Int.emod_eq_of_lt (by omega) (by omega)
    rw [h1mod]; simp
  have hnodup : ((List.range (p - 1)).map (fun u : Nat => u + 1)).Nodup :=
    nodup_map_inj (fun _ _ h => by omega) List.nodup_range
  have hlt : ∀ r ∈ (List.range (p - 1)).map (fun u : Nat => u + 1), r < p := by
    intro r hr; simp only [List.mem_map, List.mem_range] at hr; rcases hr with ⟨u, hu, rfl⟩; omega
  have hlead : leadCoeff (xPowMinusOne e) % (p : Int) ≠ 0 := by
    rw [xPowMinusOne_lead e he1]
    have hp2 : (2 : Int) ≤ (p : Int) := by have := hp.ge_two; omega
    have h1mod : (1 : Int) % (p : Int) = 1 := Int.emod_eq_of_lt (by omega) (by omega)
    rw [h1mod]; omega
  have hbound := poly_roots_lt_length hp (e + 1) (xPowMinusOne e) (xPowMinusOne_length e he1)
    (by omega) hlead ((List.range (p - 1)).map (fun u : Nat => u + 1)) hnodup hlt hevery
  simp only [List.length_map, List.length_range] at hbound
  omega

/-- Finite sum invariance under any bijection `σ` on `0..m-1`. -/
theorem sumInt_bijection (m : Nat) (σ τ : Nat → Nat) (f : Nat → Int)
    (hσ : ∀ i < m, σ i < m) (hτ : ∀ j < m, τ j < m)
    (hστ : ∀ i < m, τ (σ i) = i) (hτσ : ∀ j < m, σ (τ j) = j) :
    sumInt m (fun i => f (σ i)) = sumInt m f := by
  have hsingle : ∀ (k : Nat) (hk : k < m) (v : Int),
      sumInt m (fun j => if j = k then v else 0) = v := by
    intro k hk v
    have hzero : ∀ t : Nat, sumInt t (fun _ => (0 : Int)) = 0 := by
      intro t; induction t with | zero => rfl | succ u ihu => simp [sumInt, ihu]
    have hgo : ∀ N, k < N → sumInt N (fun j => if j = k then v else 0) = v := by
      intro N; induction N with
      | zero => intro h; omega
      | succ N ihN =>
        intro h
        simp only [sumInt]
        by_cases hkn : k = N
        · subst hkn
          have hz : sumInt k (fun j => if j = k then v else 0) = 0 := by
            have hc : sumInt k (fun j => if j = k then v else 0) = sumInt k (fun _ => 0) :=
              sumInt_congr (fun j hj => by have hne : j ≠ k := Nat.ne_of_lt hj; simp [hne])
            rw [hc, hzero k]
          rw [hz]; simp
        · rw [ihN (by omega)]; simp [Ne.symm hkn]
    exact hgo m hk
  have hswap : ∀ (a b : Nat) (F : Nat → Nat → Int),
      sumInt a (fun i => sumInt b (fun j => F i j)) =
      sumInt b (fun j => sumInt a (fun i => F i j)) := by
    intro a b F; induction a with
    | zero =>
      simp only [sumInt]
      induction b with | zero => rfl | succ b ihb => simp [sumInt, ← ihb]
    | succ a iha => simp only [sumInt, iha, sumInt_add]
  have hL : sumInt m (fun i => f (σ i)) =
      sumInt m (fun i => sumInt m (fun j => if j = σ i then f j else 0)) := by
    apply sumInt_congr; intro i hi
    have hc : sumInt m (fun j => if j = σ i then f j else 0) =
        sumInt m (fun j => if j = σ i then f (σ i) else 0) := by
      apply sumInt_congr; intro j _
      by_cases hj : j = σ i
      · subst hj; simp
      · simp [hj]
    rw [hc]
    exact (hsingle (σ i) (hσ i hi) (f (σ i))).symm
  rw [hL, hswap]
  apply sumInt_congr; intro j hj
  have hcongr : sumInt m (fun i => if j = σ i then f j else 0) =
      sumInt m (fun i => if i = τ j then f j else 0) := by
    apply sumInt_congr; intro i hi
    by_cases h : i = τ j
    · subst h; rw [hτσ j hj]; simp
    · have hne : j ≠ σ i := fun heq => h (by rw [← hστ i hi, ← heq])
      simp [h, hne]
  rw [hcongr, hsingle (τ j) (hτ j hj) (f j)]

/-- **KEY POWER-SUM VANISHING LEMMA OVER `𝔽_p` (`∀ p prime, ∀ e < p - 1`):**
    `(∑_{t < p} t^e) % p = 0`! -/
theorem sum_pow_mod_p_zero {p : Nat} (hp : PrimeMod p) (e : Nat) (he : e < p - 1) :
    sumInt p (fun t => (t : Int) ^ e) % (p : Int) = 0 := by
  have hp_pos : 0 < p := primeMod_pos hp
  by_cases he0 : e = 0
  · subst he0
    have hconst : ∀ m : Nat, sumInt m (fun _ => (1 : Int)) = (m : Int) := by
      intro m; induction m with | zero => rfl | succ k ih => simp only [sumInt, ih, Int.natCast_succ]
    have h1 : sumInt p (fun t => (t : Int) ^ 0) = (p : Int) := by
      rw [sumInt_congr (fun _ _ => Int.pow_zero _), hconst]
    rw [h1, Int.emod_self]
  · obtain ⟨a, ha1, halt, hapow⟩ := exists_pow_ne_one_mod_p hp e (by omega) he
    obtain ⟨inv, hinv_lt, hinv⟩ := primeMod_exists_inv hp (a := a) (by rw [Nat.mod_eq_of_lt halt]; omega)
    let S : Int := sumInt p (fun t => (t : Int) ^ e)
    -- `a^e * S ≡ ∑_{t < p} (a*t % p)^e = S (mod p)` via bijection `t ↦ a*t % p`!
    have hscale : ((a : Int) ^ e * S) % (p : Int) = S % (p : Int) := by
      change ((a : Int) ^ e * sumInt p (fun t => (t : Int) ^ e)) % (p : Int) =
        sumInt p (fun t => (t : Int) ^ e) % (p : Int)
      rw [← sumInt_mul_left]
      have hterm : ∀ t < p, ((a : Int) ^ e * (t : Int) ^ e) % (p : Int) =
          (((a * t % p : Nat) : Int) ^ e) % (p : Int) := by
        intro t _
        have hpow_mul : ∀ m (u v : Int), (u * v) ^ m = u ^ m * v ^ m := by
          intro m u v; induction m with
          | zero => simp
          | succ m ihm => simp only [Int.pow_succ, ihm]; grind
        have hpow_mod : ∀ m (u v : Int), u % (p : Int) = v % (p : Int) →
            (u ^ m) % (p : Int) = (v ^ m) % (p : Int) := by
          intro m u v huv; induction m with
          | zero => simp
          | succ m ihm =>
            simp only [Int.pow_succ]
            rw [Int.mul_emod, ihm, huv, ← Int.mul_emod]
        rw [← hpow_mul e (a : Int) (t : Int)]
        apply hpow_mod e ((a : Int) * (t : Int)) ((a * t % p : Nat) : Int)
        rw [← Int.natCast_mul]
        have : ((a * t % p : Nat) : Int) = ((a * t : Nat) : Int) % (p : Int) := by
          exact Int.natCast_emod (a * t) p
        rw [this, Int.emod_emod]
      rw [sumInt_mod_eq hterm]
      have hbij := sumInt_bijection p (fun t => a * t % p) (fun u => inv * u % p)
        (fun t => (t : Int) ^ e)
        (fun _ _ => Nat.mod_lt _ hp_pos) (fun _ _ => Nat.mod_lt _ hp_pos)
        (fun i hi => by
          rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, ← Nat.mul_assoc, Nat.mul_comm inv a,
              Nat.mul_mod, hinv, Nat.one_mul, Nat.mod_mod, Nat.mod_eq_of_lt hi])
        (fun j hj => by
          rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, ← Nat.mul_assoc,
              Nat.mul_mod, hinv, Nat.one_mul, Nat.mod_mod, Nat.mod_eq_of_lt hj])
      rw [hbij]
    have hdiff : (((a : Int) ^ e - 1) * S) % (p : Int) = 0 := by
      have hexp : ((a : Int) ^ e - 1) * S = (a : Int) ^ e * S - S := by grind
      rw [hexp, Int.sub_emod, hscale]; simp
    rcases primeMod_int_mul_zero hp ((a : Int) ^ e - 1) S hdiff with h1 | h2
    · exfalso
      have hp2 : (2 : Int) ≤ (p : Int) := by have := hp.ge_two; omega
      have h1mod : (1 : Int) % (p : Int) = 1 := Int.emod_eq_of_lt (by omega) (by omega)
      have hr : (((a : Int) ^ e) % (p : Int) - 1) % (p : Int) = 0 := by
        rw [Int.sub_emod, h1mod] at h1; exact h1
      have hlo : 0 ≤ ((a : Int) ^ e) % (p : Int) := Int.emod_nonneg _ (by omega)
      have hhi : ((a : Int) ^ e) % (p : Int) < (p : Int) := Int.emod_lt_of_pos _ (by omega)
      have : ((a : Int) ^ e) % (p : Int) = 1 := by
        rcases Int.dvd_of_emod_eq_zero hr with ⟨q, hq⟩
        have hq0 : q = 0 := by
          by_cases hq1 : 1 ≤ q
          · have : (p : Int) * 1 ≤ (p : Int) * q := Int.mul_le_mul_of_nonneg_left hq1 (by omega)
            omega
          · by_cases hq2 : q ≤ -1
            · have : (p : Int) * q ≤ (p : Int) * (-1) := Int.mul_le_mul_of_nonneg_left hq2 (by omega)
              omega
            · omega
        rw [hq0, Int.mul_zero] at hq
        omega
      exact hapow this
    · exact h2

/-! ### Part 2: Exact `𝔽_p^n` Sums & Alon–Füredi (1993) Hyperplane Covering Theorem -/

/-- Exact sum over all `x ∈ 𝔽_p^n` (`Fin n → Nat`, coordinates in `0..p-1`). -/
def sumFp (p : Nat) : (n : Nat) → ((Fin n → Nat) → Int) → Int
  | 0, F => F (fun i => Fin.elim0 i)
  | n + 1, F =>
    sumInt p (fun t => sumFp p n (fun x => F (finCons t x)))

theorem sumFp_zero (p : Nat) : ∀ n, sumFp p n (fun _ => 0) = 0 := by
  intro n; induction n with
  | zero => rfl
  | succ n ih =>
    simp only [sumFp, ih]
    have h0 : ∀ m : Nat, sumInt m (fun _ => (0 : Int)) = 0 := by
      intro m; induction m with | zero => rfl | succ k ihk => simp [sumInt, ihk]
    exact h0 p

theorem sumFp_congr (p : Nat) : ∀ (n : Nat) {F G : (Fin n → Nat) → Int},
    (∀ x : Fin n → Nat, (∀ i, x i < p) → F x = G x) →
    sumFp p n F = sumFp p n G := by
  intro n
  induction n with
  | zero => intro F G h; exact h _ (fun i => Fin.elim0 i)
  | succ n ih =>
    intro F G h
    simp only [sumFp]
    apply sumInt_congr; intro t ht
    apply ih; intro x hx
    apply h; intro i
    refine Fin.cases ?_ ?_ i
    · simpa [finCons_zero] using ht
    · intro j; simpa [finCons_succ] using hx j

theorem sumFp_add (p : Nat) : ∀ (n : Nat) (F G : (Fin n → Nat) → Int),
    sumFp p n (fun x => F x + G x) = sumFp p n F + sumFp p n G := by
  intro n; induction n with
  | zero => intro F G; rfl
  | succ n ih =>
    intro F G; simp only [sumFp]
    rw [sumInt_congr (fun t _ => ih _ _), sumInt_add]

theorem sumFp_sub (p : Nat) : ∀ (n : Nat) (F G : (Fin n → Nat) → Int),
    sumFp p n (fun x => F x - G x) = sumFp p n F - sumFp p n G := by
  intro n; induction n with
  | zero => intro F G; rfl
  | succ n ih =>
    intro F G; simp only [sumFp]
    rw [sumInt_congr (fun t _ => ih _ _), sumInt_sub]

theorem sumFp_mul_left (p : Nat) : ∀ (n : Nat) (c : Int) (F : (Fin n → Nat) → Int),
    sumFp p n (fun x => c * F x) = c * sumFp p n F := by
  intro n; induction n with
  | zero => intro c F; rfl
  | succ n ih =>
    intro c F; simp only [sumFp]
    rw [sumInt_congr (fun t _ => ih c _), sumInt_mul_left]

theorem sumFp_mod_eq (p : Nat) : ∀ (n : Nat) {F G : (Fin n → Nat) → Int},
    (∀ x : Fin n → Nat, (∀ i, x i < p) → F x % (p : Int) = G x % (p : Int)) →
    sumFp p n F % (p : Int) = sumFp p n G % (p : Int) := by
  intro n; induction n with
  | zero => intro F G h; exact h _ (fun i => Fin.elim0 i)
  | succ n ih =>
    intro F G h; simp only [sumFp]
    apply sumInt_mod_eq; intro t ht
    apply ih; intro x hx
    apply h; intro i
    refine Fin.cases ?_ ?_ i
    · simpa [finCons_zero] using ht
    · intro j; simpa [finCons_succ] using hx j

/-- Monomial evaluation `∏_{i < n} (x i)^{e i}` in `Int`. -/
def monomEval : (n : Nat) → (Fin n → Nat) → (Fin n → Nat) → Int
  | 0, _, _ => 1
  | n + 1, e, x =>
    ((x 0 : Int) ^ (e 0)) * monomEval n (fun i => e i.succ) (fun i => x i.succ)

/-- Total degree `∑_{i < n} e i` of a monomial exponent vector. -/
def expSum : (n : Nat) → (Fin n → Nat) → Nat
  | 0, _ => 0
  | n + 1, e => e 0 + expSum n (fun i => e i.succ)

/-- **LOW-DEGREE MONOMIAL SUM VANISHING ON `𝔽_p^n` (`∀ p prime, ∀ n`):**
    If `∑_{i < n} e i < n * (p - 1)`, then `(∑_{x ∈ 𝔽_p^n} ∏_i x_i^{e_i}) % p = 0`! -/
theorem sumFp_monom_zero {p : Nat} (hp : PrimeMod p) :
    ∀ (n : Nat) (e : Fin n → Nat), expSum n e < n * (p - 1) →
      sumFp p n (fun x => monomEval n e x) % (p : Int) = 0 := by
  intro n
  induction n with
  | zero => intro e h; simp at h
  | succ n ih =>
    intro e hdeg
    simp only [expSum, Nat.succ_mul] at hdeg
    -- Factor `sumFp p (n+1) (monomEval) = (∑_{t < p} t^{e 0}) * sumFp p n (monomEval tail)`!
    have hfac : sumFp p (n + 1) (fun x => monomEval (n + 1) e x) =
        sumInt p (fun t => (t : Int) ^ (e 0)) *
        sumFp p n (fun x => monomEval n (fun i => e i.succ) x) := by
      simp only [sumFp, monomEval, finCons_zero, finCons_succ]
      have h1 : ∀ t < p, sumFp p n (fun x => (t : Int) ^ (e 0) * monomEval n (fun i => e i.succ) x) =
          (t : Int) ^ (e 0) * sumFp p n (fun x => monomEval n (fun i => e i.succ) x) :=
        fun t _ => sumFp_mul_left p n _ _
      rw [sumInt_congr h1]
      -- Pull constant `C` out on the right of `sumInt`
      have hmr : ∀ (m : Nat) (g : Nat → Int) (c : Int),
          sumInt m (fun t => g t * c) = sumInt m g * c := by
        intro m g c; induction m with
        | zero => simp [sumInt]
        | succ k ihk => simp only [sumInt, ihk, Int.add_mul]
      exact hmr p _ _
    rw [hfac, Int.mul_emod]
    by_cases h0 : e 0 < p - 1
    · rw [sum_pow_mod_p_zero hp (e 0) h0]; simp
    · have htail : expSum n (fun i => e i.succ) < n * (p - 1) := by omega
      rw [ih (fun i => e i.succ) htail]; simp

/-- An affine form `L(x) = (∑_{i < n} coeff i * x i) - const` over `ℤ` (evaluated mod `p`). -/
structure AffForm (n : Nat) where
  coeff : Fin n → Int
  const : Int

def evalAffForm {n : Nat} (L : AffForm n) (x : Fin n → Nat) : Int :=
  finSumInt n (fun i => L.coeff i * (x i : Int)) - L.const
where
  finSumInt : (k : Nat) → (Fin k → Int) → Int
    | 0, _ => 0
    | k + 1, f => f 0 + finSumInt k (fun i => f i.succ)

def prodAffForms {n : Nat} : List (AffForm n) → (Fin n → Nat) → Int
  | [], _ => 1
  | L :: Ls, x => evalAffForm L x * prodAffForms Ls x

/-- Increment exponent vector `e` at coordinate `j`. -/
def incExp {n : Nat} (e : Fin n → Nat) (j : Fin n) : Fin n → Nat :=
  fun i => if i = j then e i + 1 else e i

theorem expSum_incExp : ∀ (n : Nat) (e : Fin n → Nat) (j : Fin n),
    expSum n (incExp e j) = expSum n e + 1 := by
  intro n
  induction n with
  | zero => intro _ j; exact Fin.elim0 j
  | succ n ih =>
    intro e j
    refine Fin.cases ?_ ?_ j
    · simp only [expSum, incExp, ↓reduceIte]
      have htail : (fun i : Fin n => if i.succ = (0 : Fin (n + 1)) then e i.succ + 1 else e i.succ) =
          (fun i : Fin n => e i.succ) := by
        funext i; simp [Fin.succ_ne_zero]
      rw [htail]; omega
    · intro j'
      have h0ne : (0 : Fin (n + 1)) ≠ j'.succ := (Fin.succ_ne_zero j').symm
      simp only [expSum, incExp, h0ne, ↓reduceIte]
      have htail : (fun i : Fin n => if i.succ = j'.succ then e i.succ + 1 else e i.succ) =
          incExp (fun i => e i.succ) j' := by
        funext i; simp only [incExp, Fin.succ_inj]
      rw [htail, ih (fun i => e i.succ) j']; omega

theorem monomEval_mul_coord : ∀ (n : Nat) (e x : Fin n → Nat) (j : Fin n),
    (x j : Int) * monomEval n e x = monomEval n (incExp e j) x := by
  intro n
  induction n with
  | zero => intro _ _ j; exact Fin.elim0 j
  | succ n ih =>
    intro e x j
    refine Fin.cases ?_ ?_ j
    · simp only [monomEval, incExp, ↓reduceIte]
      have htail : (fun i : Fin n => if i.succ = (0 : Fin (n + 1)) then e i.succ + 1 else e i.succ) =
          (fun i : Fin n => e i.succ) := by
        funext i; simp [Fin.succ_ne_zero]
      rw [htail, Int.pow_succ]; grind
    · intro j'
      have h0ne : (0 : Fin (n + 1)) ≠ j'.succ := (Fin.succ_ne_zero j').symm
      simp only [monomEval, incExp, h0ne, ↓reduceIte]
      have htail : (fun i : Fin n => if i.succ = j'.succ then e i.succ + 1 else e i.succ) =
          incExp (fun i => e i.succ) j' := by
        funext i; simp only [incExp, Fin.succ_inj]
      rw [htail, ← ih (fun i => e i.succ) (fun i => x i.succ) j']; grind

/-- **CORE DEGREE-BOUNDED AFFINE PRODUCT SUM VANISHING (`∀ p prime, ∀ n, ∀ Ls`):**
    For ANY prime `p`, ANY dimension `n`, ANY list `Ls` of affine forms, and ANY monomial `e`:
    if `Ls.length + expSum n e < n * (p - 1)`, then
      `(∑_{x ∈ 𝔽_p^n} monomEval n e x * ∏_{L ∈ Ls} L(x)) % p = 0`! -/
theorem sumFp_monom_prodAffForms_zero {p : Nat} (hp : PrimeMod p) (n : Nat) :
    ∀ (Ls : List (AffForm n)) (e : Fin n → Nat),
      Ls.length + expSum n e < n * (p - 1) →
      sumFp p n (fun x => monomEval n e x * prodAffForms Ls x) % (p : Int) = 0 := by
  intro Ls
  induction Ls with
  | nil =>
    intro e hdeg
    simp only [List.length_nil, Nat.zero_add] at hdeg
    have h1 : sumFp p n (fun x => monomEval n e x * prodAffForms [] x) =
        sumFp p n (fun x => monomEval n e x) :=
      sumFp_congr p n (fun x _ => by simp [prodAffForms])
    rw [h1]
    exact sumFp_monom_zero hp n e hdeg
  | cons L rest ih =>
    intro e hdeg
    simp only [List.length_cons] at hdeg
    -- Split `evalAffForm L x = finSumInt n (L.coeff j * x j) - L.const`!
    have hsplit : sumFp p n (fun x => monomEval n e x * prodAffForms (L :: rest) x) =
        sumFp p n (fun x => evalAffForm.finSumInt n (fun j => L.coeff j * (x j : Int)) *
          (monomEval n e x * prodAffForms rest x)) -
        L.const * sumFp p n (fun x => monomEval n e x * prodAffForms rest x) := by
      rw [← sumFp_mul_left, ← sumFp_sub]
      apply sumFp_congr; intro x _
      simp only [prodAffForms, evalAffForm]; grind
    rw [hsplit, Int.sub_emod]
    -- Second term vanishes mod `p` by IH on `(rest, e)`!
    have hterm2 : (L.const * sumFp p n (fun x => monomEval n e x * prodAffForms rest x)) % (p : Int) = 0 := by
      rw [Int.mul_emod, ih e (by omega)]; simp
    -- First term splits across `j : Fin n`, each term vanishing by IH on `(rest, incExp e j)`!
    have hterm1 : sumFp p n (fun x => evalAffForm.finSumInt n (fun j => L.coeff j * (x j : Int)) *
        (monomEval n e x * prodAffForms rest x)) % (p : Int) = 0 := by
      -- Prove linearity of `sumFp` over `evalAffForm.finSumInt` for any `k` and embedding `emb : Fin k → Fin n`
      have hlin : ∀ (k : Nat) (emb : Fin k → Fin n),
          sumFp p n (fun x => evalAffForm.finSumInt k (fun j => L.coeff (emb j) * (x (emb j) : Int)) *
            (monomEval n e x * prodAffForms rest x)) % (p : Int) = 0 := by
        intro k
        induction k with
        | zero =>
          intro emb
          have hz : sumFp p n (fun x => (0 : Int) * (monomEval n e x * prodAffForms rest x)) = 0 := by
            have hc : sumFp p n (fun x => (0 : Int) * (monomEval n e x * prodAffForms rest x)) = sumFp p n (fun _ => 0) :=
              sumFp_congr p n (fun _ _ => Int.zero_mul _)
            rw [hc, sumFp_zero p n]
          simp only [evalAffForm.finSumInt, hz]; simp
        | succ k ihk =>
          intro emb
          simp only [evalAffForm.finSumInt]
          have hadd : sumFp p n (fun x =>
              (L.coeff (emb 0) * (x (emb 0) : Int) +
                evalAffForm.finSumInt k (fun j => L.coeff (emb j.succ) * (x (emb j.succ) : Int))) *
              (monomEval n e x * prodAffForms rest x)) =
              L.coeff (emb 0) * sumFp p n (fun x => monomEval n (incExp e (emb 0)) x * prodAffForms rest x) +
              sumFp p n (fun x =>
                evalAffForm.finSumInt k (fun j => L.coeff (emb j.succ) * (x (emb j.succ) : Int)) *
                (monomEval n e x * prodAffForms rest x)) := by
            rw [← sumFp_mul_left, ← sumFp_add]
            apply sumFp_congr; intro x _
            rw [← monomEval_mul_coord n e x (emb 0)]; grind
          rw [hadd, Int.add_emod, Int.mul_emod, ih (incExp e (emb 0)) (by rw [expSum_incExp]; omega),
              ihk (fun j => emb j.succ)]
          simp
      exact hlin n id
    rw [hterm1, hterm2]; simp

/-- Single-point evaluation on `sumFp p n`: if `x0` has coordinates `< p` and `F x ≡ 0 (mod p)`
    for every `x ≠ x0` (mod `p`), then `sumFp p n F ≡ F x0 (mod p)`. -/
theorem sumFp_single_point_mod {p : Nat} :
    ∀ (n : Nat) (x0 : Fin n → Nat) (_ : ∀ i, x0 i < p) (F : (Fin n → Nat) → Int),
      (∀ x : Fin n → Nat, (∀ i, x i < p) → (∃ i, x i ≠ x0 i) → F x % (p : Int) = 0) →
      sumFp p n F % (p : Int) = F x0 % (p : Int) := by
  intro n
  induction n with
  | zero =>
    intro x0 _ F _
    simp only [sumFp]
    have hfun : (fun i : Fin 0 => Fin.elim0 i) = x0 := funext (fun i => Fin.elim0 i)
    rw [hfun]
  | succ n ih =>
    intro x0 hx0 F hzero
    simp only [sumFp]
    have hrow : ∀ t < p,
        sumFp p n (fun x => F (finCons t x)) % (p : Int) =
        (if t = x0 0 then F x0 else 0) % (p : Int) := by
      intro t ht
      by_cases ht0 : t = x0 0
      · subst ht0
        simp only [↓reduceIte]
        have hsub := ih (fun i => x0 i.succ) (fun i => hx0 i.succ) (fun x => F (finCons (x0 0) x))
          (fun x hx ⟨j, hj⟩ => hzero (finCons (x0 0) x)
            (fun i => Fin.cases (by simpa [finCons] using hx0 0) (fun k => by simpa [finCons] using hx k) i)
            ⟨j.succ, by simpa [finCons] using hj⟩)
        have hcons : finCons (x0 0) (fun i => x0 i.succ) = x0 := by
          funext i; refine Fin.cases rfl (fun j => rfl) i
        rwa [hcons] at hsub
      · simp only [ht0, ↓reduceIte]
        rw [sumFp_mod_eq p n (G := fun _ => 0)]
        · rw [sumFp_zero p n]
        · intro x hx
          exact hzero (finCons t x)
            (fun i => Fin.cases (by simpa [finCons] using ht) (fun k => by simpa [finCons] using hx k) i)
            ⟨0, by simpa [finCons] using ht0⟩
    rw [sumInt_mod_eq hrow]
    -- `sumInt p (fun t => if t = x0 0 then F x0 else 0) = F x0`!
    have hsingle : ∀ (m : Nat), x0 0 < m → sumInt m (fun t => if t = x0 0 then F x0 else 0) = F x0 := by
      intro m; induction m with
      | zero => intro h; omega
      | succ m ihm =>
        intro h; simp only [sumInt]
        by_cases hm : x0 0 = m
        · subst hm
          have hz : sumInt (x0 0) (fun t => if t = x0 0 then F x0 else 0) = 0 := by
            have h0 : sumInt (x0 0) (fun _ => (0 : Int)) = 0 := by
              induction (x0 0) with | zero => rfl | succ k ihk => simp [sumInt, ihk]
            have hc : sumInt (x0 0) (fun t => if t = x0 0 then F x0 else 0) = sumInt (x0 0) (fun _ => 0) :=
              sumInt_congr (fun t ht => by have hne : t ≠ x0 0 := Nat.ne_of_lt ht; simp [hne])
            rw [hc, h0]
          rw [hz]; simp
        · rw [ihm (by omega)]; simp [Ne.symm hm]
    rw [hsingle p (hx0 0)]

/-- **ALON–FÜREDI (1993) HYPERPLANE COVERING THEOREM OVER `𝔽_p^n` (`∀ p prime, ∀ n : Nat`):**
    If a list `Ls` of affine forms on `𝔽_p^n` misses `x0` (`∀ L ∈ Ls, L(x0) ≢ 0 (mod p)`)
    while covering EVERY `x ∈ 𝔽_p^n \ {x0}` (`∃ L ∈ Ls, L(x) ≡ 0 (mod p)`), then:
      `Ls.length ≥ n * (p - 1)`! -/
theorem alon_furedi_hyperplane_covering_fp {p n : Nat} (hp : PrimeMod p)
    (Ls : List (AffForm n)) (x0 : Fin n → Nat) (hx0 : ∀ i, x0 i < p)
    (hmiss : ∀ L ∈ Ls, evalAffForm L x0 % (p : Int) ≠ 0)
    (hcov : ∀ x : Fin n → Nat, (∀ i, x i < p) → (∃ i, x i ≠ x0 i) →
      ∃ L ∈ Ls, evalAffForm L x % (p : Int) = 0) :
    n * (p - 1) ≤ Ls.length := by
  apply Classical.byContradiction
  intro hlt
  have hdeg : Ls.length + expSum n (fun _ => 0) < n * (p - 1) := by
    have hz : ∀ m, expSum m (fun _ => 0) = 0 := by
      intro m; induction m with | zero => rfl | succ m ihm => simp [expSum, ihm]
    rw [hz]; omega
  have hsum0 := sumFp_monom_prodAffForms_zero hp n Ls (fun _ => 0) hdeg
  have hmon1 : ∀ x : Fin n → Nat, monomEval n (fun _ => 0) x = 1 := by
    intro x
    have hgo : ∀ m (y : Fin m → Nat), monomEval m (fun _ => 0) y = 1 := by
      intro m; induction m with | zero => intro _; rfl | succ m ihm => intro y; simp [monomEval, ihm]
    exact hgo n x
  have hrew : sumFp p n (fun x => monomEval n (fun _ => 0) x * prodAffForms Ls x) =
      sumFp p n (fun x => prodAffForms Ls x) :=
    sumFp_congr p n (fun x _ => by rw [hmon1 x, Int.one_mul])
  rw [hrew] at hsum0
  -- On every `x ≠ x0`, `prodAffForms Ls x ≡ 0 (mod p)`!
  have hprod_zero : ∀ (M : List (AffForm n)) (x : Fin n → Nat),
      (∃ L ∈ M, evalAffForm L x % (p : Int) = 0) → prodAffForms M x % (p : Int) = 0 := by
    intro M x hmem
    induction M with
    | nil => rcases hmem with ⟨_, hm, _⟩; exact nomatch hm
    | cons L rest ih =>
      simp only [prodAffForms]
      rcases hmem with ⟨L', hL', hz⟩
      rcases List.mem_cons.mp hL' with rfl | h'
      · rw [Int.mul_emod, hz]; simp
      · rw [Int.mul_emod, ih ⟨L', h', hz⟩]; simp
  have hsingle := sumFp_single_point_mod n x0 hx0 (fun x => prodAffForms Ls x)
    (fun x hx hne => hprod_zero Ls x (hcov x hx hne))
  rw [hsingle] at hsum0
  -- Yet `prodAffForms Ls x0 % p ≠ 0` since `p` is prime and every factor is nonzero mod `p`!
  have hprod_nz : ∀ (M : List (AffForm n)),
      (∀ L ∈ M, evalAffForm L x0 % (p : Int) ≠ 0) → prodAffForms M x0 % (p : Int) ≠ 0 := by
    intro M
    induction M with
    | nil =>
      intro _; simp only [prodAffForms]
      have hp2 : (2 : Int) ≤ (p : Int) := by have := hp.ge_two; omega
      have h1mod : (1 : Int) % (p : Int) = 1 := Int.emod_eq_of_lt (by omega) (by omega)
      rw [h1mod]; omega
    | cons L rest ih =>
      intro hall hz
      simp only [prodAffForms] at hz
      rcases primeMod_int_mul_zero hp (evalAffForm L x0) (prodAffForms rest x0) hz with h1 | h2
      · exact hall L (List.mem_cons_self ..) h1
      · exact ih (fun L' h' => hall L' (List.mem_cons_of_mem L h')) h2
  exact hprod_nz Ls hmiss hsum0

/-! ### Part 3: Jamison (1977) / Brouwer–Schrijver (1978) Affine Blocking Set Theorem -/

theorem finSumNat_eq_head_add_tail : ∀ (n : Nat) (f : Fin (n + 1) → Nat),
    finSumNat (n + 1) f = f 0 + finSumNat n (fun i => f i.succ) := by
  intro n
  induction n with
  | zero => intro f; simp [finSumNat]
  | succ n ih =>
    intro f
    have h1 := ih (fun i => f i.castSucc)
    have h0eq : (0 : Fin (n + 1)).castSucc = (0 : Fin (n + 2)) := rfl
    have hseq : (fun i : Fin n => f i.succ.castSucc) = (fun i : Fin n => f i.castSucc.succ) := by
      funext i; congr 1
    have hleq : Fin.last (n + 1) = (Fin.last n).succ := rfl
    change finSumNat (n + 1) (fun i => f i.castSucc) + f (Fin.last (n + 1)) =
      f 0 + (finSumNat n (fun i => f i.castSucc.succ) + f (Fin.last n).succ)
    rw [h1, h0eq, hseq, hleq, Nat.add_assoc]

/-- Dot product in `Int` matching `evalAffForm.finSumInt`. -/
theorem dotFp_eq_finSumInt : ∀ (n : Nat) (a x : Fin n → Nat),
    (dotFp n a x : Int) = evalAffForm.finSumInt n (fun i => (a i : Int) * (x i : Int)) := by
  intro n
  induction n with
  | zero => intro _ _; rfl
  | succ n ih =>
    intro a x
    unfold dotFp
    rw [finSumNat_eq_head_add_tail, Int.natCast_add, Int.natCast_mul]
    simp only [evalAffForm.finSumInt]
    exact congrArg (fun z => (a 0 : Int) * (x 0 : Int) + z) (ih (fun i => a i.succ) (fun i => x i.succ))

/-- **JAMISON (1977) / BROUWER–SCHRIJVER (1978) AFFINE BLOCKING SET THEOREM (`∀ p prime, ∀ n ≥ 1`):**
    Let `B` be ANY list of points in `𝔽_p^n` intersecting EVERY affine hyperplane of `𝔽_p^n`
    (i.e. for every nonzero `a : Fin n → Nat` mod `p` and every `b : Nat`, `∃ y ∈ B, dotFp n a y % p = b % p`).
    Then unconditionally:
      `n * (p - 1) + 1 ≤ B.length`! -/
theorem jamison_brouwer_schrijver_blocking_set_fp {p n : Nat} (hp : PrimeMod p) (hn : 1 ≤ n)
    (B : List (Fin n → Nat))
    (hblock : ∀ (a : Fin n → Nat) (b : Nat), (∃ i, a i % p ≠ 0) →
      ∃ y ∈ B, dotFp n a y % p = b % p) :
    n * (p - 1) + 1 ≤ B.length := by
  -- `B` must be nonempty (test against the hyperplane `x_0 = 0`)!
  cases B with
  | nil =>
    exfalso
    let e0 : Fin n → Nat := fun i => if i.val = 0 then 1 else 0
    have he0 : ∃ i : Fin n, e0 i % p ≠ 0 := by
      refine ⟨⟨0, hn⟩, ?_⟩
      simp only [e0, ↓reduceIte]
      rw [Nat.mod_eq_of_lt (by have := hp.ge_two; omega)]; omega
    rcases hblock e0 0 he0 with ⟨_, hm, _⟩
    exact nomatch hm
  | cons x0 rest =>
    -- Dualize each `y ∈ rest` into the affine form `L_y(u) = (y - x0) · u - 1` on `𝔽_p^n`!
    let mkDual : (Fin n → Nat) → AffForm n := fun y =>
      { coeff := fun i => (y i : Int) - (x0 i : Int), const := 1 }
    let Ls : List (AffForm n) := rest.map mkDual
    have hlen : Ls.length = rest.length := List.length_map _
    -- Every dual form `L_y` evaluates to `-1 ≢ 0 (mod p)` at `u = 0`!
    have hmiss : ∀ L ∈ Ls, evalAffForm L (fun _ => 0) % (p : Int) ≠ 0 := by
      intro L hL
      simp only [Ls, List.mem_map] at hL
      rcases hL with ⟨y, _, rfl⟩
      have hz : ∀ k (c : Fin k → Int), evalAffForm.finSumInt k (fun i => c i * (0 : Int)) = 0 := by
        intro k; induction k with
        | zero => intro _; rfl
        | succ k ihk =>
          intro c; simp only [evalAffForm.finSumInt]
          rw [Int.mul_zero, Int.zero_add]
          exact ihk (fun i => c i.succ)
      simp only [evalAffForm, mkDual, Int.natCast_zero, hz]
      have hp2 : (2 : Int) ≤ (p : Int) := by have := hp.ge_two; omega
      have hneg1 : (-1 : Int) % (p : Int) = (p : Int) - 1 := by
        have h1 : (-1 : Int) = (-1 : Int) * (p : Int) + ((p : Int) - 1) := by omega
        rw [h1, Int.mul_add_emod_self_right, Int.emod_eq_of_lt (by omega) (by omega)]
      simp only [Int.zero_sub, hneg1]; omega
    -- Every nonzero `u ∈ 𝔽_p^n` is covered by some `L_y` (`y ∈ rest`)!
    have hcov : ∀ u : Fin n → Nat, (∀ i, u i < p) → (∃ i, u i ≠ 0) →
        ∃ L ∈ Ls, evalAffForm L u % (p : Int) = 0 := by
      intro u hu ⟨i0, hi0⟩
      have hu_nz : ∃ i, u i % p ≠ 0 := ⟨i0, by rw [Nat.mod_eq_of_lt (hu i0)]; exact hi0⟩
      obtain ⟨y, hyB, hydot⟩ := hblock u (dotFp n u x0 + 1) hu_nz
      rcases List.mem_cons.mp hyB with rfl | hy_rest
      · exfalso
        have h1 : dotFp n u y % p = (dotFp n u y + 1) % p := hydot
        have hp2 : 2 ≤ p := hp.ge_two
        have hlt := Nat.mod_lt (dotFp n u y) (primeMod_pos hp)
        rw [Nat.add_mod] at h1
        have h1m : 1 % p = 1 := Nat.mod_eq_of_lt (by omega)
        rw [h1m] at h1
        by_cases htop : dotFp n u y % p + 1 < p
        · rw [Nat.mod_eq_of_lt htop] at h1; omega
        · have heq : dotFp n u y % p + 1 = p := by omega
          rw [heq, Nat.mod_self] at h1; omega
      · refine ⟨mkDual y, List.mem_map.mpr ⟨y, hy_rest, rfl⟩, ?_⟩
        -- Show `evalAffForm (mkDual y) u = (dotFp n u y : Int) - (dotFp n u x0 : Int) - 1 ≡ 0 (mod p)`!
        have hsub : evalAffForm.finSumInt n (fun i => ((y i : Int) - (x0 i : Int)) * (u i : Int)) =
            (dotFp n u y : Int) - (dotFp n u x0 : Int) := by
          rw [dotFp_eq_finSumInt, dotFp_eq_finSumInt]
          have hgo : ∀ (k : Nat) (a b c : Fin k → Int),
              evalAffForm.finSumInt k (fun i => (a i - b i) * c i) =
              evalAffForm.finSumInt k (fun i => c i * a i) - evalAffForm.finSumInt k (fun i => c i * b i) := by
            intro k; induction k with
            | zero => intro _ _ _; rfl
            | succ k ihk =>
              intro a b c; simp only [evalAffForm.finSumInt]
              rw [ihk (fun i => a i.succ) (fun i => b i.succ) (fun i => c i.succ)]; grind
          exact hgo n (fun i => (y i : Int)) (fun i => (x0 i : Int)) (fun i => (u i : Int))
        simp only [evalAffForm, mkDual, hsub]
        have heq_int : ((dotFp n u y : Int)) % (p : Int) = ((dotFp n u x0 : Int) + 1) % (p : Int) := by
          have := congrArg (fun k : Nat => (k : Int)) hydot
          simpa [Int.natCast_emod, Int.natCast_add] using this
        have hre : (dotFp n u y : Int) - (dotFp n u x0 : Int) - 1 =
            (dotFp n u y : Int) - ((dotFp n u x0 : Int) + 1) := by omega
        rw [hre, Int.sub_emod, heq_int]; simp
    have haf := alon_furedi_hyperplane_covering_fp hp Ls (fun _ => 0)
      (fun _ => primeMod_pos hp) hmiss hcov
    rw [hlen] at haf
    simp only [List.length_cons]; omega

/-! ### Part 4: Exact All-Prime 2D Progression-Free Theorem `r_p(𝔽_p^2) = (p - 1)^2` & All-Dimension Corollary -/

/-- A subset `A` of `𝔽_p^n` (given by a Boolean indicator `inA : (Fin n → Nat) → Bool`) is `p`-AP-free
    if it contains NO full affine line `{(x i + t * d i) % p : t < p}` with `d ≢ 0 (mod p)`. -/
def IsPAPFreeFp (p n : Nat) (inA : (Fin n → Nat) → Bool) : Prop :=
  ∀ (x d : Fin n → Nat), (∃ i, d i % p ≠ 0) →
    ∃ t < p, inA (fun i => (x i + t * d i) % p) = false

/-- Count of points in `𝔽_p^n` satisfying `P`. -/
def countFp (p : Nat) : (n : Nat) → ((Fin n → Nat) → Bool) → Nat
  | 0, P => if P (fun i => Fin.elim0 i) then 1 else 0
  | n + 1, P =>
    let rec sumNat : Nat → (Nat → Nat) → Nat
      | 0, _ => 0
      | m + 1, f => sumNat m f + f m
    sumNat p (fun t => countFp p n (fun x => P (finCons t x)))

/-- List of all points `(x, y) ∈ 𝔽_p^2` satisfying `P`. -/
def listPoints2 (p : Nat) (P : (Fin 2 → Nat) → Bool) : List (Fin 2 → Nat) :=
  ((List.range p).flatMap (fun x =>
    (List.range p).map (fun y => (fun i : Fin 2 => if i.val = 0 then x else y)))).filter P

theorem listPoints2_mem {p : Nat} {P : (Fin 2 → Nat) → Bool} {v : Fin 2 → Nat} :
    v ∈ listPoints2 p P ↔ (v 0 < p ∧ v 1 < p ∧ P v = true) := by
  unfold listPoints2
  simp only [List.mem_filter, List.mem_flatMap, List.mem_map, List.mem_range]
  constructor
  · rintro ⟨⟨x, hx, y, hy, rfl⟩, hP⟩
    exact ⟨hx, hy, hP⟩
  · rintro ⟨h0, h1, hP⟩
    refine ⟨⟨v 0, h0, v 1, h1, ?_⟩, hP⟩
    funext i
    match i with
    | ⟨0, _⟩ => rfl
    | ⟨1, _⟩ => rfl

theorem listPoints2_complement_sum (p : Nat) (inA : (Fin 2 → Nat) → Bool) :
    (listPoints2 p inA).length + (listPoints2 p (fun v => !(inA v))).length = p * p := by
  have hfilt : ∀ (l : List (Fin 2 → Nat)),
      (l.filter inA).length + (l.filter (fun v => !(inA v))).length = l.length := by
    intro l; induction l with
    | nil => rfl
    | cons a t ih =>
      simp only [List.filter_cons, List.length_cons]
      cases inA a <;> simp <;> omega
  have hlen : ((List.range p).flatMap (fun x =>
      (List.range p).map (fun y => (fun i : Fin 2 => if i.val = 0 then x else y)))).length = p * p := by
    have hgo : ∀ m : Nat, ((List.range m).flatMap (fun x =>
        (List.range p).map (fun y => (fun i : Fin 2 => if i.val = 0 then x else y)))).length = m * p := by
      intro m; induction m with
      | zero => simp
      | succ m ihm =>
        rw [List.range_succ, List.flatMap_append, List.length_append, ihm]
        simp [Nat.succ_mul]
    exact hgo p
  unfold listPoints2
  rw [hfilt, hlen]

/-- **EXACT ALL-PRIME UPPER BOUND ON `𝔽_p^2` (`∀ p prime`):**
    Every `p`-AP-free subset `A ⊆ 𝔽_p^2` satisfies `|A| ≤ (p - 1)^2`! -/
theorem p_ap_free_f2_card_le {p : Nat} (hp : PrimeMod p) (inA : (Fin 2 → Nat) → Bool)
    (hfree : IsPAPFreeFp p 2 inA) :
    (listPoints2 p inA).length ≤ (p - 1) * (p - 1) := by
  let B := listPoints2 p (fun v => !(inA v))
  have hcomp := listPoints2_complement_sum p inA
  -- Show `B` is an affine blocking set in `𝔽_p^2` (every line `a_0 x + a_1 y ≡ b (mod p)` is a `p`-AP!)
  have hblock : ∀ (a : Fin 2 → Nat) (b : Nat), (∃ i, a i % p ≠ 0) →
      ∃ y ∈ B, dotFp 2 a y % p = b % p := by
    intro a b ⟨i0, hi0⟩
    have hp_pos : 0 < p := primeMod_pos hp
    -- Construct a basepoint `x0` on the line `a_0 x + a_1 y ≡ b (mod p)` and direction `d = (p - a_1 % p, a_0 % p)`!
    let a0 := a 0 % p
    let a1 := a 1 % p
    have hne_either : a0 ≠ 0 ∨ a1 ≠ 0 := by
      match i0 with
      | ⟨0, _⟩ => left; exact hi0
      | ⟨1, _⟩ => right; exact hi0
    let d : Fin 2 → Nat := fun i => if i.val = 0 then (p - a1) % p else a0
    have hd_nz : ∃ i : Fin 2, d i % p ≠ 0 := by
      rcases hne_either with h0 | h1
      · refine ⟨1, ?_⟩
        have hv : (1 : Fin 2).val = 1 := rfl
        simp only [d, hv, Nat.one_ne_zero, ↓reduceIte]
        rw [Nat.mod_eq_of_lt (Nat.mod_lt _ hp_pos)]; exact h0
      · refine ⟨0, ?_⟩
        have ha1_lt : a1 < p := Nat.mod_lt _ hp_pos
        have hv : (0 : Fin 2).val = 0 := rfl
        simp only [d, hv, ↓reduceIte, Nat.mod_mod]
        rw [Nat.mod_eq_of_lt (by omega)]; omega
    have hdot2 : ∀ u v : Fin 2 → Nat, dotFp 2 u v = u 0 * v 0 + u 1 * v 1 := fun u v => by
      simp [dotFp, finSumNat]
    -- Basepoint `x0` satisfying `dotFp 2 a x0 % p = b % p`!
    have hex_base : ∃ x0 : Fin 2 → Nat, dotFp 2 a x0 % p = b % p := by
      rcases hne_either with h0 | h1
      · obtain ⟨inv, _, hinv⟩ := primeMod_exists_inv hp (a := a 0) h0
        refine ⟨fun i => if i.val = 0 then inv * b % p else 0, ?_⟩
        rw [hdot2]
        have hv0 : (0 : Fin 2).val = 0 := rfl
        have hv1 : (1 : Fin 2).val = 1 := rfl
        simp only [hv0, hv1, ↓reduceIte, Nat.one_ne_zero, Nat.mul_zero, Nat.add_zero]
        rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, ← Nat.mul_assoc,
            Nat.mul_mod, hinv, Nat.one_mul, Nat.mod_mod]
      · obtain ⟨inv, _, hinv⟩ := primeMod_exists_inv hp (a := a 1) h1
        refine ⟨fun i => if i.val = 1 then inv * b % p else 0, ?_⟩
        rw [hdot2]
        have hv0 : (0 : Fin 2).val = 0 := rfl
        have hv1 : (1 : Fin 2).val = 1 := rfl
        simp only [hv0, hv1, ↓reduceIte, Nat.zero_ne_one, Nat.mul_zero, Nat.zero_add]
        rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, ← Nat.mul_assoc,
            Nat.mul_mod, hinv, Nat.one_mul, Nat.mod_mod]
    obtain ⟨x0, hx0⟩ := hex_base
    obtain ⟨t, _, ht_false⟩ := hfree x0 d hd_nz
    let y : Fin 2 → Nat := fun i => (x0 i + t * d i) % p
    refine ⟨y, listPoints2_mem.mpr ⟨Nat.mod_lt _ hp_pos, Nat.mod_lt _ hp_pos, by simp [y, ht_false]⟩, ?_⟩
    -- Verify `dotFp 2 a y ≡ dotFp 2 a x0 + t * (a · d) ≡ b + t * 0 ≡ b (mod p)`!
    have hdot_y : (dotFp 2 a y : Int) % (p : Int) = (dotFp 2 a x0 : Int) % (p : Int) := by
      have ha0_eq : (a 0 : Int) % (p : Int) = (a0 : Int) := by
        simp only [a0]; exact (Int.natCast_emod (a 0) p).symm
      have ha1_eq : (a 1 : Int) % (p : Int) = (a1 : Int) := by
        simp only [a1]; exact (Int.natCast_emod (a 1) p).symm
      have hd0_mod : (d 0 : Int) % (p : Int) = (-(a1 : Int)) % (p : Int) := by
        have hv : (0 : Fin 2).val = 0 := rfl
        simp only [d, hv, ↓reduceIte]
        have ha1_le : a1 ≤ p := Nat.le_of_lt (Nat.mod_lt _ hp_pos)
        rw [Int.natCast_emod, Int.emod_emod]
        have hsub : ((p - a1 : Nat) : Int) = (p : Int) + -(a1 : Int) := by omega
        rw [hsub, Int.add_emod, Int.emod_self, Int.zero_add, Int.emod_emod]
      have hd1_eq : (d 1 : Int) = (a0 : Int) := rfl
      have hdot_exp : ∀ v : Fin 2 → Nat, (dotFp 2 a v : Int) = (a 0 : Int) * (v 0 : Int) + (a 1 : Int) * (v 1 : Int) := by
        intro v; rw [hdot2, Int.natCast_add, Int.natCast_mul, Int.natCast_mul]
      rw [hdot_exp y, hdot_exp x0]
      have hy0 : (y 0 : Int) % (p : Int) = ((x0 0 : Int) + (t : Int) * (d 0 : Int)) % (p : Int) := by
        simp only [y]; rw [Int.natCast_emod, Int.natCast_add, Int.natCast_mul, Int.emod_emod]
      have hy1 : (y 1 : Int) % (p : Int) = ((x0 1 : Int) + (t : Int) * (d 1 : Int)) % (p : Int) := by
        simp only [y]; rw [Int.natCast_emod, Int.natCast_add, Int.natCast_mul, Int.emod_emod]
      rw [Int.add_emod, Int.mul_emod (a 0) (y 0), hy0, ← Int.mul_emod,
          Int.mul_emod (a 1) (y 1), hy1, ← Int.mul_emod, ← Int.add_emod]
      have hre : (a 0 : Int) * ((x0 0 : Int) + (t : Int) * (d 0 : Int)) +
          (a 1 : Int) * ((x0 1 : Int) + (t : Int) * (d 1 : Int)) =
          ((a 0 : Int) * (x0 0 : Int) + (a 1 : Int) * (x0 1 : Int)) +
          (t : Int) * ((a 0 : Int) * (d 0 : Int) + (a 1 : Int) * (d 1 : Int)) := by grind
      rw [hre, Int.add_emod, Int.mul_emod (t : Int)]
      have horth : ((a 0 : Int) * (d 0 : Int) + (a 1 : Int) * (d 1 : Int)) % (p : Int) = 0 := by
        have ht1 : ((a 0 : Int) * (d 0 : Int)) % (p : Int) = ((a0 : Int) * (-(a1 : Int))) % (p : Int) := by
          have ha0m : (a0 : Int) % (p : Int) = (a0 : Int) :=
            Int.emod_eq_of_lt (by omega) (by have := Nat.mod_lt (a 0) hp_pos; omega)
          calc ((a 0 : Int) * (d 0 : Int)) % (p : Int)
              = ((a 0 : Int) % (p : Int) * ((d 0 : Int) % (p : Int))) % (p : Int) := Int.mul_emod _ _ _
            _ = ((a0 : Int) % (p : Int) * ((-(a1 : Int)) % (p : Int))) % (p : Int) := by rw [ha0_eq, hd0_mod, ha0m]
            _ = ((a0 : Int) * (-(a1 : Int))) % (p : Int) := (Int.mul_emod _ _ _).symm
        have ht2 : ((a 1 : Int) * (d 1 : Int)) % (p : Int) = ((a1 : Int) * (a0 : Int)) % (p : Int) := by
          have ha1m : (a1 : Int) % (p : Int) = (a1 : Int) :=
            Int.emod_eq_of_lt (by omega) (by have := Nat.mod_lt (a 1) hp_pos; omega)
          have ha0m : (a0 : Int) % (p : Int) = (a0 : Int) :=
            Int.emod_eq_of_lt (by omega) (by have := Nat.mod_lt (a 0) hp_pos; omega)
          calc ((a 1 : Int) * (d 1 : Int)) % (p : Int)
              = ((a 1 : Int) % (p : Int) * ((d 1 : Int) % (p : Int))) % (p : Int) := Int.mul_emod _ _ _
            _ = ((a1 : Int) % (p : Int) * ((a0 : Int) % (p : Int))) % (p : Int) := by rw [ha1_eq, hd1_eq, ha1m, ha0m]
            _ = ((a1 : Int) * (a0 : Int)) % (p : Int) := (Int.mul_emod _ _ _).symm
        rw [Int.add_emod, ht1, ht2, ← Int.add_emod]
        have : (a0 : Int) * -(a1 : Int) + (a1 : Int) * (a0 : Int) = 0 := by grind
        rw [this]; simp
      rw [horth]; simp
    have hnat : dotFp 2 a y % p = dotFp 2 a x0 % p := by
      rw [← Int.natCast_emod, ← Int.natCast_emod] at hdot_y
      exact Int.ofNat.inj hdot_y
    rw [hnat, hx0]
  have hjbs : 2 * (p - 1) + 1 ≤ (listPoints2 p (fun v => !(inA v))).length :=
    jamison_brouwer_schrijver_blocking_set_fp hp (by omega : 1 ≤ 2) B hblock
  have hsq : (p - 1) * (p - 1) + (2 * (p - 1) + 1) = p * p := by
    have hp1 : 1 ≤ p := primeMod_pos hp
    have hmul : (p - 1) * (p - 1) + (2 * (p - 1) + 1) = ((p - 1) + 1) * ((p - 1) + 1) := by grind
    rw [hmul, Nat.sub_add_cancel hp1]
  omega

/-- **EXACT ALL-PRIME LOWER WITNESS ON `𝔽_p^2` (`∀ p prime`):**
    The `(p - 1) × (p - 1)` grid `A_0 = {(x, y) ∈ 𝔽_p^2 : x < p - 1 ∧ y < p - 1}` is `p`-AP-free
    and has exact cardinality `(p - 1)^2` — proving `r_p(𝔽_p^2) = (p - 1)^2` for EVERY prime `p`! -/
def gridWitness2 (p : Nat) (v : Fin 2 → Nat) : Bool :=
  decide (v 0 < p - 1) && decide (v 1 < p - 1)

theorem p_ap_free_f2_exact_all_primes {p : Nat} (hp : PrimeMod p) :
    IsPAPFreeFp p 2 (gridWitness2 p) ∧
    (listPoints2 p (gridWitness2 p)).length = (p - 1) * (p - 1) ∧
    ∀ inA : (Fin 2 → Nat) → Bool, IsPAPFreeFp p 2 inA →
      (listPoints2 p inA).length ≤ (p - 1) * (p - 1) := by
  have hp2 : 2 ≤ p := hp.ge_two
  have hp_pos : 0 < p := primeMod_pos hp
  refine ⟨?_, ?_, fun inA hf => p_ap_free_f2_card_le hp inA hf⟩
  · -- `gridWitness2 p` is `p`-AP-free: solve `x_i + t d_i ≡ p - 1 (mod p)` on a nonzero coordinate!
    intro x d ⟨i0, hi0⟩
    obtain ⟨inv, _, hinv⟩ := primeMod_exists_inv hp (a := d i0) hi0
    let target := (p - 1 + (p - x i0 % p)) % p
    let t := inv * target % p
    refine ⟨t, Nat.mod_lt _ hp_pos, ?_⟩
    have hhit : (x i0 + t * d i0) % p = p - 1 := by
      have h1 : (t * d i0) % p = target % p := by
        simp only [t]
        rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, Nat.mul_comm (inv * target),
            ← Nat.mul_assoc, Nat.mul_mod, hinv, Nat.one_mul, Nat.mod_mod]
      rw [Nat.add_mod, h1, Nat.mod_mod]
      have hxlt : x i0 % p < p := Nat.mod_lt _ hp_pos
      have hsum : x i0 % p + (p - 1 + (p - x i0 % p)) = p + (p - 1) := by omega
      rw [Nat.add_mod_mod, hsum, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
    unfold gridWitness2
    match i0 with
    | ⟨0, _⟩ =>
      have h0 : ¬ ((x 0 + t * d 0) % p < p - 1) := by have : (x 0 + t * d 0) % p = p - 1 := hhit; omega
      simp [h0]
    | ⟨1, _⟩ =>
      have h1 : ¬ ((x 1 + t * d 1) % p < p - 1) := by have : (x 1 + t * d 1) % p = p - 1 := hhit; omega
      simp [h1]
  · -- Exact cardinality `(p - 1)^2`
    unfold listPoints2 gridWitness2
    have hfilt_map : ∀ (x : Nat),
        (((List.range p).map (fun y => (fun i : Fin 2 => if i.val = 0 then x else y))).filter
          (fun v => decide (v 0 < p - 1) && decide (v 1 < p - 1))).length =
        if x < p - 1 then p - 1 else 0 := by
      intro x
      have hgo : ∀ m : Nat, m ≤ p →
          (((List.range m).map (fun y => (fun i : Fin 2 => if i.val = 0 then x else y))).filter
            (fun v => decide (v 0 < p - 1) && decide (v 1 < p - 1))).length =
          if x < p - 1 then min m (p - 1) else 0 := by
        intro m; induction m with
        | zero => intro _; simp
        | succ m ihm =>
          intro hm
          rw [List.range_succ, List.map_append, List.filter_append, List.length_append, ihm (by omega)]
          simp only [List.map_singleton, List.filter_cons, List.filter_nil, Fin.val_zero, ↓reduceIte]
          have h1v : (1 : Fin 2).val = 1 := rfl
          simp only [h1v, Nat.one_ne_zero, ↓reduceIte]
          by_cases hx : x < p - 1 <;> by_cases hmlt : m < p - 1 <;> simp [hx, hmlt] <;> omega
      have h := hgo p (Nat.le_refl p)
      have hmin : min p (p - 1) = p - 1 := by omega
      rwa [hmin] at h
    have houter : ∀ m : Nat, m ≤ p →
        (((List.range m).flatMap (fun x =>
          (List.range p).map (fun y => (fun i : Fin 2 => if i.val = 0 then x else y)))).filter
          (fun v => decide (v 0 < p - 1) && decide (v 1 < p - 1))).length =
        min m (p - 1) * (p - 1) := by
      intro m; induction m with
      | zero => intro _; simp
      | succ m ihm =>
        intro hm
        rw [List.range_succ, List.flatMap_append, List.filter_append, List.length_append, ihm (by omega)]
        simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, hfilt_map]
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

/-- **ALL-DIMENSION `𝔽_p^n` (`n ≥ 2`) UPPER BOUND BY 2-PLANE FIBER PARTITION (`∀ p prime, ∀ n ≥ 2`):**
    Listing all points of `𝔽_p^{m + 2}` via `p^m` parallel 2-planes proves:
      `|A| ≤ p^m * (p - 1)^2` for EVERY `p`-AP-free subset `A ⊆ 𝔽_p^{m + 2}`! -/
def listPointsFp (p : Nat) : (n : Nat) → ((Fin n → Nat) → Bool) → List (Fin n → Nat)
  | 0, P => if P (fun i => Fin.elim0 i) then [fun i => Fin.elim0 i] else []
  | n + 1, P =>
    (List.range p).flatMap (fun t =>
      (listPointsFp p n (fun x => P (finCons t x))).map (finCons t))

theorem p_ap_free_fn_card_le {p : Nat} (hp : PrimeMod p) :
    ∀ (m : Nat) (inA : (Fin (m + 2) → Nat) → Bool),
      IsPAPFreeFp p (m + 2) inA →
      (listPointsFp p (m + 2) inA).length ≤ p ^ m * ((p - 1) * (p - 1)) := by
  intro m
  induction m with
  | zero =>
    intro inA hfree
    rw [Nat.pow_zero, Nat.one_mul]
    -- Show `(listPointsFp p 2 inA).length = (listPoints2 p inA).length`!
    have heq_len : (listPointsFp p 2 inA).length = (listPoints2 p inA).length := by
      have hinner : ∀ x : Nat,
          (listPointsFp p 1 (fun y => inA (finCons x y))).length =
          (((List.range p).map (fun y => (fun i : Fin 2 => if i.val = 0 then x else y))).filter inA).length := by
        intro x
        have hgo : ∀ k : Nat,
            ((List.range k).flatMap (fun y =>
              (listPointsFp p 0 (fun z => inA (finCons x (finCons y z)))).map (finCons y))).length =
            (((List.range k).map (fun y => (fun i : Fin 2 => if i.val = 0 then x else y))).filter inA).length := by
          intro k; induction k with
          | zero => simp
          | succ k ihk =>
            rw [List.range_succ, List.flatMap_append, List.length_append, ihk,
                List.map_append, List.filter_append, List.length_append]
            congr 1
            simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, List.map_singleton,
                       List.filter_cons, List.filter_nil, listPointsFp]
            have hpt : finCons x (finCons k (fun i : Fin 0 => Fin.elim0 i)) =
                (fun i : Fin 2 => if i.val = 0 then x else k) := by
              funext i
              match i with
              | ⟨0, _⟩ => rfl
              | ⟨1, _⟩ => rfl
            simp only [hpt]
            cases inA (fun i : Fin 2 => if i.val = 0 then x else k) <;> simp
        exact hgo p
      have houter : ∀ k : Nat,
          ((List.range k).flatMap (fun x =>
            (listPointsFp p 1 (fun y => inA (finCons x y))).map (finCons x))).length =
          (((List.range k).flatMap (fun x =>
            (List.range p).map (fun y => (fun i : Fin 2 => if i.val = 0 then x else y)))).filter inA).length := by
        intro k; induction k with
        | zero => simp
        | succ k ihk =>
          rw [List.range_succ, List.flatMap_append, List.length_append, ihk,
              List.flatMap_append, List.filter_append, List.length_append]
          congr 1
          simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, List.length_map]
          exact hinner k
      exact houter p
    rw [heq_len]
    exact p_ap_free_f2_card_le hp inA hfree
  | succ m ih =>
    intro inA hfree
    -- Every fiber `t ∈ 0..p-1` is `p`-AP-free in `𝔽_p^{m+2}`!
    have hfiber : ∀ t < p,
        (listPointsFp p (m + 2) (fun x => inA (finCons t x))).length ≤ p ^ m * ((p - 1) * (p - 1)) := by
      intro t ht
      apply ih (fun x => inA (finCons t x))
      intro x d ⟨i0, hi0⟩
      obtain ⟨u, hu, hfalse⟩ := hfree (finCons t x) (finCons 0 d) ⟨i0.succ, by simpa [finCons] using hi0⟩
      refine ⟨u, hu, ?_⟩
      have hpt : (fun i : Fin (m + 2 + 1) => (finCons t x i + u * finCons 0 d i) % p) =
          finCons (t % p) (fun j => (x j + u * d j) % p) := by
        funext i; refine Fin.cases (by simp [finCons]) (fun j => by simp [finCons]) i
      have htmod : t % p = t := Nat.mod_eq_of_lt ht
      rw [hpt, htmod] at hfalse
      exact hfalse
    -- Sum lengths over `t ∈ List.range p`!
    have hsum : ∀ k : Nat, k ≤ p →
        ((List.range k).flatMap (fun t =>
          (listPointsFp p (m + 2) (fun x => inA (finCons t x))).map (finCons t))).length ≤
        k * (p ^ m * ((p - 1) * (p - 1))) := by
      intro k; induction k with
      | zero => intro _; simp
      | succ k ihk =>
        intro hk
        rw [List.range_succ, List.flatMap_append, List.length_append]
        simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, List.length_map, Nat.succ_mul]
        have h1 := ihk (by omega)
        have h2 := hfiber k (by omega)
        omega
    have htot := hsum p (Nat.le_refl p)
    have hpow : p * (p ^ m * ((p - 1) * (p - 1))) = p ^ (m + 1) * ((p - 1) * (p - 1)) := by
      rw [← Nat.mul_assoc, Nat.pow_succ, Nat.mul_comm p (p ^ m)]
    rw [hpow] at htot
    exact htot

/-- Concrete M04 prime specializations (`p = 5`, `p = 7`):
    `r_5(𝔽_5^2) = 16`, `r_7(𝔽_7^2) = 36`! -/
theorem primeMod_5 : PrimeMod 5 :=
  ⟨by omega, fun a b ha hb h => by
    have hall : ∀ x y : Fin 5, x.val * y.val % 5 = 0 → x.val = 0 ∨ y.val = 0 := by decide
    exact hall ⟨a, ha⟩ ⟨b, hb⟩ h⟩

theorem primeMod_7 : PrimeMod 7 :=
  ⟨by omega, fun a b ha hb h => by
    have hall : ∀ x y : Fin 7, x.val * y.val % 7 = 0 → x.val = 0 ∨ y.val = 0 := by decide
    exact hall ⟨a, ha⟩ ⟨b, hb⟩ h⟩

theorem m04_exact_f5_f7_2d_caps :
    (listPoints2 5 (gridWitness2 5)).length = 16 ∧
    (∀ inA, IsPAPFreeFp 5 2 inA → (listPoints2 5 inA).length ≤ 16) ∧
    (listPoints2 7 (gridWitness2 7)).length = 36 ∧
    (∀ inA, IsPAPFreeFp 7 2 inA → (listPoints2 7 inA).length ≤ 36) := by
  have h5 := p_ap_free_f2_exact_all_primes primeMod_5
  have h7 := p_ap_free_f2_exact_all_primes primeMod_7
  exact ⟨h5.2.1, h5.2.2, h7.2.1, h7.2.2⟩

end M04Frontier.JamisonBrouwerSchrijver
