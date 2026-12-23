/-
SPDX-License-Identifier: Apache-2.0
Copyright (c) 2026 Alexander Stephen Donahue
Author: Alexander Stephen Donahue (Independent Researcher, Spokane, WA, USA)
ORCID: 0009-0006-8168-9648

M04Frontier — Module 1 (`M04`, `F04`, `B03`, `OP-15`, `OP-15B`, `S4`):
UNCONDITIONAL 3-STEP & ALL-s UNIPOTENT NILGROUPS, EXACT STEP-3 BAKER–CAMPBELL–HAUSDORFF,
SAFE-INTERIOR CUBIC BRACKET POLYNOMIALS, AND BOURGAIN REGULAR NIL-BOHR EXISTENCE
(ZERO MATHLIB, LEAN 4.36.0):

1. **Exact 3-Step Unipotent Group `U_4(ℤ)` (Model Nilmanifold for M04 / 5-APs / `U^4`):**
   - Full group laws (`mul_assoc`, `mul_one`, `one_mul`, `mul_inv_right`, `inv_mul_left`).
   - Explicit witness `unitri4_not_two_step_nilpotent` (`[[g, h], k] ≠ 1`), strictly separating
     3-step M04 nilgroups from 2-step M03 Heisenberg `H_3(ℤ)`.
   - Unconditional 3-step nilpotency `unitri4_three_step_nilpotent` (`∀ g h k l, [[[g,h],k],l] = 1`).
2. **Exact Step-3 Baker–Campbell–Hausdorff Identity on `u_4(ℤ)` (Leng 2024 Blueprint B):**
   - Proves identically for ALL strictly upper-triangular `4 × 4` integer matrices `X, Y ∈ u_4(ℤ)`:
       `6·36²·W - 3·36·W² + 2·W³ = 23328 · (12·X + 12·Y + 6·[X,Y] + [X,[X,Y]] - [Y,[X,Y]])`
     where `W = 6·exp6(X) + 6·exp6(Y) + exp6(X)·exp6(Y)` (`exp6(X) = 6X + 3X² + X³`), i.e.,
     the exact denominator-cleared identity `log(exp(X)exp(Y)) = X + Y + ½[X,Y] + 1/12([X,[X,Y]] - [Y,[X,Y]])`!
3. **Unconditional All-`s` Hall–Witt Filtration & `s`-Step Nilpotency of `U_{s+1}(ℤ)` (`∀ s ≥ 1`):**
   - For EVERY `m = s + 1`, proves multiplication closure of strict upper-triangular shifts
     `StrictShift m a N`, exact nilpotency `N^m = 0`, exact polynomial inverse
     `(I + N)^{-1} = I + ∑_{r=1}^{m-1} (-1)^r N^r`, exact commutator filtration jump
     `[G_a, G_b] ⊆ G_{a+b}` (`unipotent_all_s_commutator_filtration`), and unconditional
     all-`s` nilpotency (`unipotent_all_s_nilpotent`: every `s`-fold commutator equals `I_{s+1}`)!
4. **3-Step Cubic Bracket Polynomials on Safe Nil-Bohr Interiors (`B03`, `OP-15B`):**
   - Exact quotient carry cocycle & safe-interior linearity across 5-AP stencils, proving that
     nested cubic brackets `Φ_3(x) = ⌊αx/P⌋ · ⌊βx/Q⌋ · (γx)` have vanishing 4th difference
     `Δ_d^4 Φ_3(x) = 0` AND non-vanishing 3rd difference `Δ_d^3 Φ_3(x) = 6·(αd/P)(βd/Q)(γd)`.
5. **Unconditional Bourgain / Green–Tao Regular Nil-Bohr Radius Existence (`B03`, `OP-15B`):**
   - Using exact Bernoulli `(m + 1)^m ≥ 2 · m^m` and multiplicative shell telescoping, proves
     unconditionally for ALL dimensions `D ≥ 1`, resolutions `m ≥ 1`, and monotone shell volumes
     `0 < V_0 ≤ V_1 ≤ ... ≤ V_{2Dm} ≤ 2^D · V_0` that there exists a regular radius index
     `j < D * m` satisfying `m * (V_{2j+2} - V_{2j}) ≤ V_{2j+1}` (exact boundary-thickness regularity
     `|B(ρ + η) \ B(ρ - η)| ≤ (1/m) |B(ρ)| = (D η / R) |B(ρ)|`)!

Zero `sorry`, zero `admit`, zero `native_decide`, zero Mathlib.
-/

namespace M04Frontier.AllStepNilgroupsBCH

/-! ### Part 1: Exact 3-Step Unipotent Group `U_4(ℤ)` (Model Nilmanifold for M04 / 5-APs) -/

/-- Upper-triangular unipotent `4 × 4` integer matrix:
    `[[1, a, d, f], [0, 1, b, e], [0, 0, 1, c], [0, 0, 0, 1]]`. -/
structure Unitri4 where
  a : Int
  b : Int
  c : Int
  d : Int
  e : Int
  f : Int
deriving DecidableEq

namespace Unitri4

def one : Unitri4 := ⟨0, 0, 0, 0, 0, 0⟩

def mul (g h : Unitri4) : Unitri4 :=
  ⟨g.a + h.a,
   g.b + h.b,
   g.c + h.c,
   g.d + h.d + g.a * h.b,
   g.e + h.e + g.b * h.c,
   g.f + h.f + g.a * h.e + g.d * h.c⟩

def inv (g : Unitri4) : Unitri4 :=
  ⟨-g.a,
   -g.b,
   -g.c,
   -g.d + g.a * g.b,
   -g.e + g.b * g.c,
   -g.f + g.a * g.e + g.d * g.c - g.a * g.b * g.c⟩

def comm (g h : Unitri4) : Unitri4 :=
  mul (mul (mul g h) (inv g)) (inv h)

theorem mul_one (g : Unitri4) : mul g one = g := by
  cases g; simp [mul, one]

theorem one_mul (g : Unitri4) : mul one g = g := by
  cases g; simp [mul, one]

theorem mul_assoc (g h k : Unitri4) : mul (mul g h) k = mul g (mul h k) := by
  cases g; cases h; cases k
  simp only [mul, Unitri4.mk.injEq]
  refine ⟨by omega, by omega, by omega, ?_, ?_, ?_⟩ <;> grind

theorem mul_inv_right (g : Unitri4) : mul g (inv g) = one := by
  cases g
  simp only [mul, inv, one, Unitri4.mk.injEq]
  refine ⟨by omega, by omega, by omega, ?_, ?_, ?_⟩ <;> grind

theorem inv_mul_left (g : Unitri4) : mul (inv g) g = one := by
  cases g
  simp only [mul, inv, one, Unitri4.mk.injEq]
  refine ⟨by omega, by omega, by omega, ?_, ?_, ?_⟩ <;> grind

/-- Exact closed-form commutator in `U_4(ℤ)`: superdiagonal entries `(a, b, c)` vanish identically,
    placing `[g, h]` strictly inside the 2nd lower central subgroup `G_2`. -/
theorem comm_superdiag_zero (g h : Unitri4) :
    (comm g h).a = 0 ∧ (comm g h).b = 0 ∧ (comm g h).c = 0 ∧
    (comm g h).d = g.a * h.b - h.a * g.b ∧
    (comm g h).e = g.b * h.c - h.b * g.c := by
  cases g; cases h
  simp only [comm, mul, inv]
  refine ⟨by omega, by omega, by omega, ?_, ?_⟩ <;> grind

/-- Every commutator `[g, h]` with `g ∈ G_2` (`g.a = g.b = g.c = 0`) lands strictly in the center `G_3`! -/
theorem comm_of_G2_in_center (g h : Unitri4)
    (ha : g.a = 0) (hb : g.b = 0) (hc : g.c = 0) :
    comm g h = ⟨0, 0, 0, 0, 0, g.d * h.c - h.a * g.e⟩ := by
  cases g; cases h
  simp only at ha hb hc
  subst ha; subst hb; subst hc
  simp only [comm, mul, inv, Unitri4.mk.injEq]
  refine ⟨by omega, by omega, by omega, by grind, by grind, by grind⟩

/-- **STRICT 3-STEP SEPARATION FROM 2-STEP HEISENBERG (`M04` vs `M03`):**
    Unlike `H_3(ℤ)` (where `[[g, h], k] = 1` unconditionally), `U_4(ℤ)` is NOT 2-step nilpotent:
    the elementary generators `E_{01}, E_{12}, E_{23}` satisfy `[[E_{01}, E_{12}], E_{23}] = E_{03} ≠ 1`! -/
theorem unitri4_not_two_step_nilpotent :
    ∃ g h k : Unitri4, comm (comm g h) k ≠ one := by
  refine ⟨⟨1, 0, 0, 0, 0, 0⟩, ⟨0, 1, 0, 0, 0, 0⟩, ⟨0, 0, 1, 0, 0, 0⟩, ?_⟩
  decide

/-- **UNCONDITIONAL 3-STEP NILPOTENCY OF `U_4(ℤ)` (`∀ g h k l, [[[g, h], k], l] = 1`):**
    Exact algebraic core of 3-step nilmanifolds controlling 5-APs and `U^4`! -/
theorem unitri4_three_step_nilpotent (g h k l : Unitri4) :
    comm (comm (comm g h) k) l = one := by
  have h1 := comm_superdiag_zero g h
  have h2 := comm_of_G2_in_center (comm g h) k h1.1 h1.2.1 h1.2.2.1
  rw [h2]
  have h3 := comm_of_G2_in_center ⟨0, 0, 0, 0, 0, (comm g h).d * k.c - k.a * (comm g h).e⟩ l rfl rfl rfl
  rw [h3]
  simp [one]

end Unitri4

/-! ### Part 2: Exact Step-3 Baker–Campbell–Hausdorff Identity on `u_4(ℤ)` (Leng 2024) -/

/-- Strictly upper-triangular `4 × 4` integer matrix `X ∈ u_4(ℤ)`:
    `[[0, a, d, f], [0, 0, b, e], [0, 0, 0, c], [0, 0, 0, 0]]`. -/
structure Lie4 where
  a : Int
  b : Int
  c : Int
  d : Int
  e : Int
  f : Int
deriving DecidableEq

namespace Lie4

def zero : Lie4 := ⟨0, 0, 0, 0, 0, 0⟩

def add (X Y : Lie4) : Lie4 :=
  ⟨X.a + Y.a, X.b + Y.b, X.c + Y.c, X.d + Y.d, X.e + Y.e, X.f + Y.f⟩

def sub (X Y : Lie4) : Lie4 :=
  ⟨X.a - Y.a, X.b - Y.b, X.c - Y.c, X.d - Y.d, X.e - Y.e, X.f - Y.f⟩

def smul (k : Int) (X : Lie4) : Lie4 :=
  ⟨k * X.a, k * X.b, k * X.c, k * X.d, k * X.e, k * X.f⟩

/-- Exact associative matrix product `X · Y` in the nilpotent Lie algebra `u_4(ℤ)`. -/
def matMul (X Y : Lie4) : Lie4 :=
  ⟨0, 0, 0, X.a * Y.b, X.b * Y.c, X.a * Y.e + X.d * Y.c⟩

/-- Exact Lie bracket `[X, Y] = X · Y - Y · X` in `u_4(ℤ)`. -/
def bracket (X Y : Lie4) : Lie4 :=
  sub (matMul X Y) (matMul Y X)

/-- Every strictly upper-triangular `4 × 4` matrix is 4-nilpotent: `X⁴ = 0`. -/
theorem pow4_zero (X : Lie4) : matMul (matMul (matMul X X) X) X = zero := by
  cases X; simp [matMul, zero]

/-- Exact denominator-cleared matrix exponential `6 · (exp(X) - I) = 6X + 3X² + X³`. -/
def exp6 (X : Lie4) : Lie4 :=
  let X2 := matMul X X
  let X3 := matMul X2 X
  add (add (smul 6 X) (smul 3 X2)) X3

/-- Exact denominator-cleared group product `36 · (exp(X) exp(Y) - I) = 6 exp6(X) + 6 exp6(Y) + exp6(X) exp6(Y)`. -/
def prod36 (X Y : Lie4) : Lie4 :=
  let U := exp6 X
  let V := exp6 Y
  add (add (smul 6 U) (smul 6 V)) (matMul U V)

/-- Exact denominator-cleared logarithm `279936 · log(exp(X) exp(Y)) = 6·36² W - 3·36 W² + 2 W³`
    where `W = prod36 X Y` (since `6 · 36³ = 279936 = 23328 · 12`). -/
def logExpMul279936 (X Y : Lie4) : Lie4 :=
  let W := prod36 X Y
  let W2 := matMul W W
  let W3 := matMul W2 W
  add (sub (smul 7776 W) (smul 108 W2)) (smul 2 W3)

/-- Exact denominator-cleared step-3 Baker–Campbell–Hausdorff polynomial:
    `12·X + 12·Y + 6·[X, Y] + [X, [X, Y]] - [Y, [X, Y]]`. -/
def bch12 (X Y : Lie4) : Lie4 :=
  let br := bracket X Y
  add (add (add (smul 12 X) (smul 12 Y)) (smul 6 br))
      (sub (bracket X br) (bracket Y br))

/-- **EXACT STEP-3 BAKER–CAMPBELL–HAUSDORFF THEOREM ON `u_4(ℤ)` (UNCONDITIONAL, ZERO MATHLIB):**
    For ALL `X, Y ∈ u_4(ℤ)`:
      `279936 · log(exp(X) exp(Y)) = 23328 · (12 X + 12 Y + 6 [X, Y] + [X, [X, Y]] - [Y, [X, Y]])`,
    equivalently over `ℚ`:
      `log(exp(X) exp(Y)) = X + Y + (1/2)[X, Y] + (1/12)([X, [X, Y]] - [Y, [X, Y]])`! -/
theorem unitri4_exact_step3_bch_identity (X Y : Lie4) :
    logExpMul279936 X Y = smul 23328 (bch12 X Y) := by
  cases X; cases Y
  simp only [logExpMul279936, prod36, exp6, bch12, bracket, matMul, add, sub, smul, Lie4.mk.injEq]
  refine ⟨by omega, by omega, by omega, ?_, ?_, ?_⟩ <;> grind

end Lie4

/-! ### Part 3: Unconditional All-`s` Hall–Witt Filtration & `s`-Step Nilpotency of `U_{s+1}(ℤ)` -/

/-- Square `m × m` integer matrix represented as a function `Fin m → Fin m → Int`. -/
abbrev Mat (m : Nat) := Fin m → Fin m → Int

def finSumInt : (m : Nat) → (Fin m → Int) → Int
  | 0, _ => 0
  | m + 1, f => finSumInt m (fun i => f i.castSucc) + f (Fin.last m)

theorem finSumInt_zero (m : Nat) : finSumInt m (fun _ => 0) = 0 := by
  induction m with
  | zero => rfl
  | succ m ih => simp [finSumInt, ih]

theorem finSumInt_congr {m : Nat} {f g : Fin m → Int} (h : ∀ i, f i = g i) :
    finSumInt m f = finSumInt m g := by
  induction m with
  | zero => rfl
  | succ m ih =>
    simp only [finSumInt, h (Fin.last m), ih (fun i => h i.castSucc)]

theorem finSumInt_add {m : Nat} (f g : Fin m → Int) :
    finSumInt m (fun i => f i + g i) = finSumInt m f + finSumInt m g := by
  induction m with
  | zero => rfl
  | succ m ih =>
    simp only [finSumInt, ih (fun i => f i.castSucc) (fun i => g i.castSucc)]
    omega

theorem finSumInt_sub {m : Nat} (f g : Fin m → Int) :
    finSumInt m (fun i => f i - g i) = finSumInt m f - finSumInt m g := by
  induction m with
  | zero => rfl
  | succ m ih =>
    simp only [finSumInt, ih (fun i => f i.castSucc) (fun i => g i.castSucc)]
    omega

theorem finSumInt_mul_left {m : Nat} (c : Int) (f : Fin m → Int) :
    finSumInt m (fun i => c * f i) = c * finSumInt m f := by
  induction m with
  | zero => simp [finSumInt]
  | succ m ih =>
    simp only [finSumInt, ih (fun i => f i.castSucc), Int.mul_add]

theorem finSumInt_mul_right {m : Nat} (f : Fin m → Int) (c : Int) :
    finSumInt m (fun i => f i * c) = finSumInt m f * c := by
  induction m with
  | zero => simp [finSumInt]
  | succ m ih =>
    simp only [finSumInt, ih (fun i => f i.castSucc), Int.add_mul]

theorem finSumInt_swap {m : Nat} (f : Fin m → Fin m → Int) :
    finSumInt m (fun i => finSumInt m (fun j => f i j)) =
    finSumInt m (fun j => finSumInt m (fun i => f i j)) := by
  suffices hgen : ∀ (a b : Nat) (g : Fin a → Fin b → Int),
      finSumInt a (fun i => finSumInt b (fun j => g i j)) =
      finSumInt b (fun j => finSumInt a (fun i => g i j)) from hgen m m f
  intro a
  induction a with
  | zero =>
    intro b g
    simp only [finSumInt]
    exact (finSumInt_zero b).symm
  | succ a iha =>
    intro b g
    simp only [finSumInt, iha b (fun i j => g i.castSucc j), finSumInt_add]

theorem finSumInt_single {m : Nat} (k : Fin m) (v : Int) :
    finSumInt m (fun i => if i = k then v else 0) = v := by
  induction m with
  | zero => exact Fin.elim0 k
  | succ m ih =>
    simp only [finSumInt]
    by_cases hk : k.val < m
    · let k' : Fin m := ⟨k.val, hk⟩
      have hne : Fin.last m ≠ k := by intro h; have := congrArg Fin.val h; simp [Fin.last] at this; omega
      have hmatch : ∀ i : Fin m, (i.castSucc = k) ↔ (i = k') := by
        intro i; constructor
        · intro h; exact Fin.ext (by simpa [k'] using congrArg Fin.val h)
        · intro h; exact Fin.ext (by simpa [k'] using congrArg Fin.val h)
      have hcongr : finSumInt m (fun i => if i.castSucc = k then v else 0) =
          finSumInt m (fun i => if i = k' then v else 0) := by
        apply finSumInt_congr; intro i
        by_cases hi : i = k'
        · subst hi
          have hk' : k'.castSucc = k := Fin.ext rfl
          simp only [hk', ↓reduceIte]
        · have hne' : i.castSucc ≠ k := fun h => hi ((hmatch i).mp h)
          simp only [hi, hne', ↓reduceIte]
      rw [hcongr, ih k']
      simp [hne]
    · have hkeq : k = Fin.last m := Fin.ext (by have := k.isLt; simp [Fin.last]; omega)
      subst hkeq
      have hz : finSumInt m (fun i => if i.castSucc = Fin.last m then v else 0) = 0 := by
        rw [finSumInt_congr (g := fun _ => 0)]
        · exact finSumInt_zero m
        · intro i
          have hne : i.castSucc ≠ Fin.last m := by intro h; have := congrArg Fin.val h; simp at this; omega
          simp [hne]
      rw [hz]; simp

def matId (m : Nat) : Mat m := fun i j => if i = j then 1 else 0
def matZero (m : Nat) : Mat m := fun _ _ => 0
def matAdd {m : Nat} (A B : Mat m) : Mat m := fun i j => A i j + B i j
def matSub {m : Nat} (A B : Mat m) : Mat m := fun i j => A i j - B i j
def matNeg {m : Nat} (A : Mat m) : Mat m := fun i j => -(A i j)
def matMul {m : Nat} (A B : Mat m) : Mat m :=
  fun i j => finSumInt m (fun k => A i k * B k j)

def matPow {m : Nat} (A : Mat m) : Nat → Mat m
  | 0 => matId m
  | r + 1 => matMul (matPow A r) A

theorem matMul_assoc {m : Nat} (A B C : Mat m) :
    matMul (matMul A B) C = matMul A (matMul B C) := by
  funext i j
  simp only [matMul]
  have hL : finSumInt m (fun k => finSumInt m (fun l => A i l * B l k) * C k j) =
      finSumInt m (fun k => finSumInt m (fun l => A i l * B l k * C k j)) := by
    apply finSumInt_congr; intro k; rw [← finSumInt_mul_right]
  have hR : finSumInt m (fun l => A i l * finSumInt m (fun k => B l k * C k j)) =
      finSumInt m (fun l => finSumInt m (fun k => A i l * (B l k * C k j))) := by
    apply finSumInt_congr; intro l; rw [← finSumInt_mul_left]
  rw [hL, hR, finSumInt_swap]
  apply finSumInt_congr; intro l
  apply finSumInt_congr; intro k
  exact Int.mul_assoc _ _ _

theorem matMul_id_left {m : Nat} (A : Mat m) : matMul (matId m) A = A := by
  funext i j
  simp only [matMul, matId]
  have hc : finSumInt m (fun k => (if i = k then (1 : Int) else 0) * A k j) =
      finSumInt m (fun k => if k = i then A i j else 0) := by
    apply finSumInt_congr; intro k
    by_cases h : k = i
    · subst h; simp
    · have h' : i ≠ k := fun he => h he.symm
      simp [h, h']
  rw [hc, finSumInt_single i (A i j)]

theorem matMul_id_right {m : Nat} (A : Mat m) : matMul A (matId m) = A := by
  funext i j
  simp only [matMul, matId]
  have hc : finSumInt m (fun k => A i k * (if k = j then (1 : Int) else 0)) =
      finSumInt m (fun k => if k = j then A i j else 0) := by
    apply finSumInt_congr; intro k
    by_cases h : k = j
    · subst h; simp
    · simp [h]
  rw [hc, finSumInt_single j (A i j)]

theorem matMul_add_left {m : Nat} (A B C : Mat m) :
    matMul (matAdd A B) C = matAdd (matMul A C) (matMul B C) := by
  funext i j
  simp only [matMul, matAdd, Int.add_mul, finSumInt_add]

theorem matMul_add_right {m : Nat} (A B C : Mat m) :
    matMul A (matAdd B C) = matAdd (matMul A B) (matMul A C) := by
  funext i j
  simp only [matMul, matAdd, Int.mul_add, finSumInt_add]

theorem matMul_sub_left {m : Nat} (A B C : Mat m) :
    matMul (matSub A B) C = matSub (matMul A C) (matMul B C) := by
  funext i j
  simp only [matMul, matSub, Int.sub_mul, finSumInt_sub]

theorem matMul_zero_left {m : Nat} (A : Mat m) : matMul (matZero m) A = matZero m := by
  funext i j
  simp only [matMul, matZero, Int.zero_mul, finSumInt_zero]

theorem matMul_zero_right {m : Nat} (A : Mat m) : matMul A (matZero m) = matZero m := by
  funext i j
  simp only [matMul, matZero, Int.mul_zero, finSumInt_zero]

theorem matMul_neg_left {m : Nat} (A B : Mat m) :
    matMul (matNeg A) B = matNeg (matMul A B) := by
  funext i j
  simp only [matMul, matNeg, Int.neg_mul]
  have hneg : ∀ (n : Nat) (f : Fin n → Int), finSumInt n (fun k => -(f k)) = -(finSumInt n f) := by
    intro n f; induction n with
    | zero => rfl
    | succ n ih => simp only [finSumInt, ih (fun k => f k.castSucc)]; omega
  exact hneg m (fun k => A i k * B k j)

theorem matMul_neg_right {m : Nat} (A B : Mat m) :
    matMul A (matNeg B) = matNeg (matMul A B) := by
  funext i j
  simp only [matMul, matNeg, Int.mul_neg]
  have hneg : ∀ (n : Nat) (f : Fin n → Int), finSumInt n (fun k => -(f k)) = -(finSumInt n f) := by
    intro n f; induction n with
    | zero => rfl
    | succ n ih => simp only [finSumInt, ih (fun k => f k.castSucc)]; omega
  exact hneg m (fun k => A i k * B k j)

/-- Strict upper-triangular shift `d`: `N i j = 0` whenever `j < i + d`.
    For `d = 0`, this is upper-triangular (`j < i → N i j = 0`);
    for `d = 1`, strictly upper-triangular; for general `d`, `d`-th lower central ideal! -/
def StrictShift (m d : Nat) (N : Mat m) : Prop :=
  ∀ i j : Fin m, j.val < i.val + d → N i j = 0

/-- Lower central filtration subgroup `G_d ⊆ U_m(ℤ)`: `A = I + N` with `StrictShift m d N`. -/
def InFiltration (m d : Nat) (A : Mat m) : Prop :=
  StrictShift m d (matSub A (matId m))

theorem strictShift_mono {m a b : Nat} {N : Mat m} (hab : a ≤ b) (h : StrictShift m b N) :
    StrictShift m a N :=
  fun i j hlt => h i j (by omega)

theorem strictShift_add {m d : Nat} {N M : Mat m}
    (hN : StrictShift m d N) (hM : StrictShift m d M) :
    StrictShift m d (matAdd N M) := by
  intro i j hlt
  simp [matAdd, hN i j hlt, hM i j hlt]

theorem strictShift_sub {m d : Nat} {N M : Mat m}
    (hN : StrictShift m d N) (hM : StrictShift m d M) :
    StrictShift m d (matSub N M) := by
  intro i j hlt
  simp [matSub, hN i j hlt, hM i j hlt]

theorem strictShift_neg {m d : Nat} {N : Mat m} (hN : StrictShift m d N) :
    StrictShift m d (matNeg N) := by
  intro i j hlt
  simp [matNeg, hN i j hlt]

theorem strictShift_id (m : Nat) : StrictShift m 0 (matId m) := by
  intro i j hlt
  have hne : i ≠ j := by intro h; subst h; omega
  simp [matId, hne]

/-- **KEY FILTRATION MULTIPLICATION LEMMA (`∀ m a b`):**
    If `N` has strict shift `a` and `M` has strict shift `b`, then `N · M` has strict shift `a + b`! -/
theorem strictShift_mul {m a b : Nat} {N M : Mat m}
    (hN : StrictShift m a N) (hM : StrictShift m b M) :
    StrictShift m (a + b) (matMul N M) := by
  intro i j hlt
  simp only [matMul]
  rw [finSumInt_congr (g := fun _ => 0)]
  · exact finSumInt_zero m
  · intro k
    by_cases hk : k.val < i.val + a
    · rw [hN i k hk, Int.zero_mul]
    · have hkj : j.val < k.val + b := by omega
      rw [hM k j hkj, Int.mul_zero]

theorem strictShift_pow {m a : Nat} {N : Mat m} (hN : StrictShift m a N) :
    ∀ r : Nat, StrictShift m (r * a) (matPow N r)
  | 0 => by simpa [matPow] using strictShift_id m
  | r + 1 => by
    have ih := strictShift_pow hN r
    have hmul := strictShift_mul ih hN
    have hexp : r * a + a = (r + 1) * a := by rw [Nat.add_mul, Nat.one_mul]
    simpa [matPow, hexp] using hmul

/-- Every strictly upper-triangular `m × m` matrix satisfies `N^m = 0` unconditionally. -/
theorem strictShift_nilpotent_pow {m : Nat} {N : Mat m} (hN : StrictShift m 1 N) :
    matPow N m = matZero m := by
  funext i j
  have h := strictShift_pow hN m i j (by have := j.isLt; omega)
  exact h

/-- Alternating geometric series `∑_{r=0}^{t-1} (-1)^r N^r` computing `(I + N)^{-1}` in `U_m(ℤ)`. -/
def geomAltSum {m : Nat} (N : Mat m) : Nat → Mat m
  | 0 => matZero m
  | t + 1 =>
      let term := if t % 2 = 0 then matPow N t else matNeg (matPow N t)
      matAdd (geomAltSum N t) term

theorem geomAltSum_mul_id_add {m : Nat} (N : Mat m) :
    ∀ t : Nat,
      matMul (geomAltSum N t) (matAdd (matId m) N) =
        if t = 0 then matZero m
        else if t % 2 = 0 then matSub (matId m) (matPow N t)
        else matAdd (matId m) (matPow N t) := by
  intro t
  induction t with
  | zero => simp [geomAltSum, matMul_zero_left]
  | succ k ih =>
    simp only [geomAltSum, matMul_add_left, ih]
    cases k with
    | zero =>
      simp only [Nat.zero_mod, ↓reduceIte, matPow, matMul_id_left]
      funext i j; simp [matAdd, matZero, matId]
    | succ r =>
      by_cases hr : (r + 1) % 2 = 0
      · have hr2 : (r + 2) % 2 = 1 := by omega
        have hr2ne : (r + 2) % 2 ≠ 0 := by omega
        simp only [hr, hr2ne, Nat.succ_ne_zero, ↓reduceIte, matMul_add_right, matMul_id_right]
        funext i j
        simp only [matAdd, matSub, matPow]
        omega
      · have hr2 : (r + 2) % 2 = 0 := by omega
        simp only [hr, hr2, Nat.succ_ne_zero, ↓reduceIte, matMul_add_right, matMul_neg_left, matMul_id_right]
        funext i j
        simp only [matAdd, matSub, matNeg, matPow]
        omega

theorem matPow_comm_self {m : Nat} (N : Mat m) : ∀ r : Nat, matMul N (matPow N r) = matMul (matPow N r) N
  | 0 => by simp [matPow, matMul_id_left, matMul_id_right]
  | r + 1 => by
    simp only [matPow]
    rw [← matMul_assoc, matPow_comm_self N r]

theorem geomAltSum_comm_N {m : Nat} (N : Mat m) :
    ∀ t : Nat, matMul (matAdd (matId m) N) (geomAltSum N t) = matMul (geomAltSum N t) (matAdd (matId m) N)
  | 0 => by simp [geomAltSum, matMul_zero_left, matMul_zero_right]
  | t + 1 => by
    have ih := geomAltSum_comm_N N t
    simp only [geomAltSum]
    rw [matMul_add_right (matAdd (matId m) N) (geomAltSum N t),
        matMul_add_left (geomAltSum N t) _ (matAdd (matId m) N), ih]
    congr 1
    by_cases ht : t % 2 = 0
    · simp only [ht, ↓reduceIte, matMul_add_left, matMul_add_right, matMul_id_left, matMul_id_right,
                 matPow_comm_self N t]
    · simp only [ht, ↓reduceIte, matMul_add_left, matMul_add_right, matMul_neg_left, matMul_neg_right,
                 matMul_id_left, matMul_id_right, matPow_comm_self N t]
      funext i j; simp [matNeg, matAdd]; omega

theorem geomAltSum_strictShift0 {m : Nat} {N : Mat m} (hN : StrictShift m 1 N) :
    ∀ t : Nat, StrictShift m 0 (geomAltSum N t)
  | 0 => fun _ _ _ => rfl
  | t + 1 => by
    apply strictShift_add (geomAltSum_strictShift0 hN t)
    have hp : StrictShift m 0 (matPow N t) :=
      strictShift_mono (Nat.zero_le _) (strictShift_pow hN t)
    by_cases ht : t % 2 = 0
    · simpa [ht] using hp
    · simpa [ht] using strictShift_neg hp

/-- Exact inverse of any unipotent matrix `A ∈ U_m(ℤ)` (`A = I + N` with `N` strictly upper-triangular). -/
def unipInv {m : Nat} (A : Mat m) : Mat m :=
  geomAltSum (matSub A (matId m)) m

theorem unipInv_mul_left {m : Nat} (hm : 1 ≤ m) {A : Mat m} (hA : InFiltration m 1 A) :
    matMul (unipInv A) A = matId m := by
  let N := matSub A (matId m)
  have hAeq : A = matAdd (matId m) N := by
    funext i j; simp only [N, matAdd, matSub]; omega
  unfold unipInv
  have hstep : matMul (geomAltSum N m) A = matMul (geomAltSum N m) (matAdd (matId m) N) :=
    congrArg (matMul (geomAltSum N m)) hAeq
  rw [show matSub A (matId m) = N from rfl, hstep, geomAltSum_mul_id_add N m]
  have hpow0 : matPow N m = matZero m := strictShift_nilpotent_pow hA
  have hm0 : m ≠ 0 := by omega
  simp only [hm0, ↓reduceIte, hpow0]
  by_cases he : m % 2 = 0 <;> simp only [he, ↓reduceIte] <;>
    (funext i j; simp [matSub, matAdd, matZero])

theorem unipInv_mul_right {m : Nat} (hm : 1 ≤ m) {A : Mat m} (hA : InFiltration m 1 A) :
    matMul A (unipInv A) = matId m := by
  let N := matSub A (matId m)
  have hAeq : A = matAdd (matId m) N := by
    funext i j; simp only [N, matAdd, matSub]; omega
  unfold unipInv
  have h1 : matMul A (geomAltSum N m) = matMul (matAdd (matId m) N) (geomAltSum N m) :=
    congrArg (fun X => matMul X (geomAltSum N m)) hAeq
  have h2 : matMul (geomAltSum N m) (matAdd (matId m) N) = matMul (geomAltSum N m) A :=
    congrArg (matMul (geomAltSum N m)) hAeq.symm
  rw [show matSub A (matId m) = N from rfl, h1, geomAltSum_comm_N N m, h2]
  exact unipInv_mul_left hm hA

/-- Group commutator `[A, B] = A · B · A⁻¹ · B⁻¹` in `U_m(ℤ)`. -/
def unipComm {m : Nat} (A B : Mat m) : Mat m :=
  matMul (matMul (matMul A B) (unipInv A)) (unipInv B)

/-- **UNCONDITIONAL ALL-`s` HALL–WITT COMMUTATOR FILTRATION THEOREM (`[G_a, G_b] ⊆ G_{a+b}`):**
    For EVERY `m ≥ 1`, EVERY `a, b ≥ 1`, and ALL `A ∈ G_a, B ∈ G_b ⊆ U_m(ℤ)`:
      `unipComm A B ∈ G_{a + b}`!
    This is the exact all-step Lie/Mal'cev commutator theorem covering ALL `k`-APs (`k = s + 2 ≥ 3`)! -/
theorem unipotent_all_s_commutator_filtration {m a b : Nat} (hm : 1 ≤ m) (ha : 1 ≤ a) (hb : 1 ≤ b)
    {A B : Mat m} (hA : InFiltration m a A) (hB : InFiltration m b B) :
    InFiltration m (a + b) (unipComm A B) := by
  have hA1 : InFiltration m 1 A := strictShift_mono ha hA
  have hB1 : InFiltration m 1 B := strictShift_mono hb hB
  let N := matSub A (matId m)
  let M := matSub B (matId m)
  have hAeq : A = matAdd (matId m) N := by funext i j; simp only [N, matAdd, matSub]; omega
  have hBeq : B = matAdd (matId m) M := by funext i j; simp only [M, matAdd, matSub]; omega
  -- Key algebraic identity: `[A, B] - I = (A B - B A) · (A⁻¹ B⁻¹)`!
  have hBA_inv : matMul (matMul B A) (matMul (unipInv A) (unipInv B)) = matId m := by
    rw [matMul_assoc B A, ← matMul_assoc A (unipInv A), unipInv_mul_right hm hA1,
        matMul_id_left, unipInv_mul_right hm hB1]
  have hdiff_id : matSub (unipComm A B) (matId m) =
      matMul (matSub (matMul A B) (matMul B A)) (matMul (unipInv A) (unipInv B)) := by
    rw [matMul_sub_left, hBA_inv]
    unfold unipComm
    rw [matMul_assoc (matMul A B) (unipInv A) (unipInv B)]
  -- Second identity: `A B - B A = N M - M N`!
  have hAB_BA : matSub (matMul A B) (matMul B A) = matSub (matMul N M) (matMul M N) := by
    rw [hAeq, hBeq, matMul_add_left, matMul_add_right, matMul_add_right,
        matMul_add_left, matMul_add_right, matMul_add_right,
        matMul_id_left, matMul_id_left, matMul_id_right, matMul_id_right, matMul_id_left]
    funext i j; simp only [matAdd, matSub]; omega
  -- `N M - M N` has `StrictShift m (a + b)`, and `A⁻¹ B⁻¹` has `StrictShift m 0`!
  have hNM : StrictShift m (a + b) (matMul N M) := strictShift_mul hA hB
  have hMN : StrictShift m (a + b) (matMul M N) := by
    have h := strictShift_mul hB hA
    rwa [Nat.add_comm] at h
  have hcomm_ab : StrictShift m (a + b) (matSub (matMul A B) (matMul B A)) := by
    rw [hAB_BA]; exact strictShift_sub hNM hMN
  have hinv0 : StrictShift m 0 (matMul (unipInv A) (unipInv B)) :=
    strictShift_mul (geomAltSum_strictShift0 hA1 m) (geomAltSum_strictShift0 hB1 m)
  unfold InFiltration
  rw [hdiff_id]
  simpa using strictShift_mul hcomm_ab hinv0

/-- Left-nested iterated commutator `[[...[A_0, A_1], ...], A_t]` in `U_m(ℤ)`. -/
def iterComm {m : Nat} (A0 : Mat m) : List (Mat m) → Mat m
  | [] => A0
  | B :: Bs => iterComm (unipComm A0 B) Bs

theorem iterComm_inFiltration {m : Nat} (hm : 1 ≤ m) :
    ∀ (Bs : List (Mat m)) (d : Nat) (A0 : Mat m), 1 ≤ d →
      InFiltration m d A0 → (∀ B ∈ Bs, InFiltration m 1 B) →
      InFiltration m (d + Bs.length) (iterComm A0 Bs)
  | [], d, A0, _, hA0, _ => by simpa [iterComm] using hA0
  | B :: Bs, d, A0, hd, hA0, hBs => by
    simp only [iterComm, List.length_cons]
    have hB : InFiltration m 1 B := hBs B (List.mem_cons_self ..)
    have hnext : InFiltration m (d + 1) (unipComm A0 B) :=
      unipotent_all_s_commutator_filtration hm hd (by omega) hA0 hB
    have ih := iterComm_inFiltration hm Bs (d + 1) (unipComm A0 B) (by omega) hnext
      (fun X hX => hBs X (List.mem_cons_of_mem B hX))
    have hexp : d + 1 + Bs.length = d + (Bs.length + 1) := by omega
    rwa [hexp] at ih

/-- **UNCONDITIONAL ALL-`s` NILPOTENCY OF `U_{s+1}(ℤ)` (`∀ s ≥ 1`, COVERING ALL `k = s + 2 ≥ 3`):**
    For EVERY step `s ≥ 1`, ANY `A_0 ∈ U_{s+1}(ℤ)`, and ANY list `Bs` of length `s` in `U_{s+1}(ℤ)`,
    the `s`-fold iterated commutator `[[...[A_0, B_1], ...], B_s]` equals the identity matrix `I_{s+1}`! -/
theorem unipotent_all_s_nilpotent (s : Nat) (A0 : Mat (s + 1)) (Bs : List (Mat (s + 1)))
    (hA0 : InFiltration (s + 1) 1 A0)
    (hBs : ∀ B ∈ Bs, InFiltration (s + 1) 1 B)
    (hlen : Bs.length = s) :
    iterComm A0 Bs = matId (s + 1) := by
  have hfil := iterComm_inFiltration (m := s + 1) (by omega) Bs 1 A0 (by omega) hA0 hBs
  rw [hlen] at hfil
  funext i j
  have hz : matSub (iterComm A0 Bs) (matId (s + 1)) i j = 0 :=
    hfil i j (by have := j.isLt; omega)
  simp only [matSub] at hz
  omega

/-! ### Part 4: Safe-Interior 3-Step Cubic Bracket Polynomials (`B03`, `OP-15B`, Leng 2024) -/

/-- Exact quotient carry bit for integer division by `P > 0`. -/
def carryBit (P a b : Nat) : Nat := if P ≤ a % P + b % P then 1 else 0

theorem quot_carry_law (P a b : Nat) (hP : 0 < P) :
    (a + b) / P = a / P + b / P + carryBit P a b := by
  have ha := Nat.div_add_mod a P
  have hb := Nat.div_add_mod b P
  have hra : a % P < P := Nat.mod_lt a hP
  have hrb : b % P < P := Nat.mod_lt b hP
  unfold carryBit
  split
  · rename_i hge
    have hdecomp : a + b = P * (a / P + b / P + 1) + (a % P + b % P - P) := by
      have : P * (a / P + b / P + 1) = P * (a / P) + P * (b / P) + P := by
        rw [Nat.mul_add, Nat.mul_add, Nat.mul_one]
      omega
    have hrem : a % P + b % P - P < P := by omega
    rw [hdecomp, Nat.mul_add_div hP, Nat.div_eq_of_lt hrem, Nat.add_zero]
  · rename_i hlt
    have hdecomp : a + b = P * (a / P + b / P) + (a % P + b % P) := by
      have : P * (a / P + b / P) = P * (a / P) + P * (b / P) := Nat.mul_add P _ _
      omega
    have hrem : a % P + b % P < P := by omega
    rw [hdecomp, Nat.mul_add_div hP, Nat.div_eq_of_lt hrem, Nat.add_zero]

theorem safe_interior_quot_linear (P α x d j : Nat) (hP : 0 < P)
    (hsafe : (α * x) % P + j * ((α * d) % P) < P) :
    (α * (x + j * d)) / P = (α * x) / P + j * ((α * d) / P) := by
  induction j with
  | zero => simp
  | succ m ih =>
    have hm_safe : (α * x) % P + m * ((α * d) % P) < P := by
      have : (m + 1) * ((α * d) % P) = m * ((α * d) % P) + (α * d) % P := by rw [Nat.add_mul, Nat.one_mul]
      omega
    have hqm := ih hm_safe
    have hmod_m : (α * (x + m * d)) % P = (α * x) % P + m * ((α * d) % P) := by
      have h1 := Nat.div_add_mod (α * (x + m * d)) P
      have h2 := Nat.div_add_mod (α * x) P
      have h3 := Nat.div_add_mod (α * d) P
      have hexp : α * (x + m * d) = α * x + m * (α * d) := by
        rw [Nat.mul_add, ← Nat.mul_assoc, Nat.mul_comm α m, Nat.mul_assoc]
      have hpm : P * ((α * x) / P + m * ((α * d) / P)) =
          P * ((α * x) / P) + m * (P * ((α * d) / P)) := by
        rw [Nat.mul_add, ← Nat.mul_assoc, Nat.mul_comm P m, Nat.mul_assoc]
      have hmul3 : m * (α * d) = m * (P * ((α * d) / P)) + m * ((α * d) % P) := by
        rw [← Nat.mul_add, h3]
      rw [hqm] at h1; omega
    have hstep : α * (x + (m + 1) * d) = α * (x + m * d) + α * d := by
      have : (m + 1) * d = m * d + d := by rw [Nat.add_mul, Nat.one_mul]
      rw [this, ← Nat.add_assoc, Nat.mul_add]
    rw [hstep, quot_carry_law P _ _ hP]
    have hcarry : carryBit P (α * (x + m * d)) (α * d) = 0 := by
      unfold carryBit; rw [hmod_m]
      have : (m + 1) * ((α * d) % P) = m * ((α * d) % P) + (α * d) % P := by rw [Nat.add_mul, Nat.one_mul]
      split <;> omega
    have hmul : (m + 1) * ((α * d) / P) = m * ((α * d) / P) + (α * d) / P := by rw [Nat.add_mul, Nat.one_mul]
    omega

/-- 3-Step cubic bracket polynomial `Φ_3(n) = ⌊α n / P⌋ · ⌊β n / Q⌋ · (γ n)` (Leng 2024 bracket-cubic model). -/
def cubicBracket3 (P Q α β γ n : Nat) : Int :=
  Int.ofNat ((α * n) / P) * Int.ofNat ((β * n) / Q) * Int.ofNat (γ * n)

/-- **EXACT 3-STEP SAFE-INTERIOR CUBIC BRACKET THEOREM (`M04`, `B03`, `OP-15B`):**
    On a 2-frequency safe-interior 5-AP nil-Bohr window
    `(αx)%P + 4*((αd)%P) < P` and `(βx)%Q + 4*((βd)%Q) < Q`:
    1. Its **3rd finite difference** along `(x, x+d, x+2d, x+3d)` equals `6·(αd/P)·(βd/Q)·(γd)`
       (strictly non-vanishing whenever `(αd/P)(βd/Q)(γd) > 0`, separating 3-step M04 from 2-step M03!).
    2. Its **4th finite difference** along the 5-AP `(x, x+d, x+2d, x+3d, x+4d)` vanishes IDENTICALLY (`= 0`)! -/
theorem leng2024_cubic_bracket_safe_interior_diff3_and_diff4
    (P Q α β γ x d : Nat) (hP : 0 < P) (hQ : 0 < Q)
    (hsafeP : (α * x) % P + 4 * ((α * d) % P) < P)
    (hsafeQ : (β * x) % Q + 4 * ((β * d) % Q) < Q) :
    let F := fun j : Nat => cubicBracket3 P Q α β γ (x + j * d)
    (F 3 - 3 * F 2 + 3 * F 1 - F 0 =
      6 * Int.ofNat ((α * d) / P) * Int.ofNat ((β * d) / Q) * Int.ofNat (γ * d)) ∧
    (F 4 - 4 * F 3 + 6 * F 2 - 4 * F 1 + F 0 = 0) := by
  intro F
  have hP0 : (α * (x + 0 * d)) / P = (α * x) / P + 0 * ((α * d) / P) :=
    safe_interior_quot_linear P α x d 0 hP (by omega)
  have hP1 : (α * (x + 1 * d)) / P = (α * x) / P + 1 * ((α * d) / P) :=
    safe_interior_quot_linear P α x d 1 hP (by omega)
  have hP2 : (α * (x + 2 * d)) / P = (α * x) / P + 2 * ((α * d) / P) :=
    safe_interior_quot_linear P α x d 2 hP (by omega)
  have hP3 : (α * (x + 3 * d)) / P = (α * x) / P + 3 * ((α * d) / P) :=
    safe_interior_quot_linear P α x d 3 hP (by omega)
  have hP4 : (α * (x + 4 * d)) / P = (α * x) / P + 4 * ((α * d) / P) :=
    safe_interior_quot_linear P α x d 4 hP hsafeP
  have hQ0 : (β * (x + 0 * d)) / Q = (β * x) / Q + 0 * ((β * d) / Q) :=
    safe_interior_quot_linear Q β x d 0 hQ (by omega)
  have hQ1 : (β * (x + 1 * d)) / Q = (β * x) / Q + 1 * ((β * d) / Q) :=
    safe_interior_quot_linear Q β x d 1 hQ (by omega)
  have hQ2 : (β * (x + 2 * d)) / Q = (β * x) / Q + 2 * ((β * d) / Q) :=
    safe_interior_quot_linear Q β x d 2 hQ (by omega)
  have hQ3 : (β * (x + 3 * d)) / Q = (β * x) / Q + 3 * ((β * d) / Q) :=
    safe_interior_quot_linear Q β x d 3 hQ (by omega)
  have hQ4 : (β * (x + 4 * d)) / Q = (β * x) / Q + 4 * ((β * d) / Q) :=
    safe_interior_quot_linear Q β x d 4 hQ hsafeQ
  simp only [F, cubicBracket3, hP0, hP1, hP2, hP3, hP4, hQ0, hQ1, hQ2, hQ3, hQ4]
  simp only [Nat.zero_mul, Nat.one_mul, Nat.add_zero, Nat.mul_add]
  have hmul : ∀ (k : Nat), γ * (k * d) = k * (γ * d) := fun k => by
    rw [← Nat.mul_assoc, Nat.mul_comm γ k, Nat.mul_assoc]
  rw [hmul 2, hmul 3, hmul 4]
  simp only [Int.ofNat_eq_natCast, Int.natCast_add, Int.natCast_mul]
  constructor <;> grind

/-! ### Part 5: Unconditional Bourgain / Green–Tao Regular Nil-Bohr Radius Existence (`B03`, `OP-15B`) -/

/-- Exact integer Bernoulli inequality: `(m + 1)^k ≥ m^k + k * m^(k - 1)` for all `m, k ≥ 1`,
    giving `(m + 1)^m ≥ 2 * m^m` for EVERY `m ≥ 1`! -/
theorem bernoulli_int_pow (m : Nat) : ∀ k : Nat, m ^ k + k * m ^ (k - 1) ≤ (m + 1) ^ k
  | 0 => by simp
  | 1 => by simp
  | k + 2 => by
    have ih := bernoulli_int_pow m (k + 1)
    have hsub1 : k + 1 - 1 = k := by omega
    have hsub2 : k + 2 - 1 = k + 1 := by omega
    rw [hsub1] at ih
    rw [hsub2]
    have hmul : (m ^ (k + 1) + (k + 1) * m ^ k) * (m + 1) ≤ (m + 1) ^ (k + 1) * (m + 1) :=
      Nat.mul_le_mul_right (m + 1) ih
    have hexp : (m ^ (k + 1) + (k + 1) * m ^ k) * (m + 1) =
        m ^ (k + 2) + (k + 2) * m ^ (k + 1) + (k + 1) * m ^ k := by
      have hp1 : m ^ (k + 2) = m ^ (k + 1) * m := Nat.pow_succ m (k + 1)
      have hp2 : m ^ (k + 1) = m ^ k * m := Nat.pow_succ m k
      rw [hp1, hp2]; grind
    have hp3 : (m + 1) ^ (k + 2) = (m + 1) ^ (k + 1) * (m + 1) := Nat.pow_succ (m + 1) (k + 1)
    omega

theorem one_plus_inv_pow_ge_two (m : Nat) (hm : 1 ≤ m) : 2 * m ^ m ≤ (m + 1) ^ m := by
  have hb := bernoulli_int_pow m m
  have h1 : m * m ^ (m - 1) = m ^ m := by
    have hs : m = (m - 1) + 1 := by omega
    have hpow : m ^ m = m ^ ((m - 1) + 1) := congrArg (m ^ ·) hs
    rw [hpow, Nat.pow_succ, Nat.mul_comm]
  rw [h1] at hb
  omega

/-- Telescoping product lemma: if `m * V_{2j+2} > (m + 1) * V_{2j}` for every `j < K`,
    then `(m + 1)^K * V_0 < m^K * V_{2K}`! -/
theorem shell_growth_product (m : Nat) (hm : 1 ≤ m) (V : Nat → Nat) :
    ∀ K : Nat, (∀ j < K, (m + 1) * V (2 * j) < m * V (2 * j + 2)) →
      (m + 1) ^ K * V 0 ≤ m ^ K * V (2 * K) ∧
      (1 ≤ K → (m + 1) ^ K * V 0 < m ^ K * V (2 * K)) := by
  intro K
  induction K with
  | zero => intro _; exact ⟨by simp, fun h => by omega⟩
  | succ k ih =>
    intro hstep
    have ⟨ih_le, _⟩ := ih (fun j hj => hstep j (by omega))
    have hlast : (m + 1) * V (2 * k) < m * V (2 * k + 2) := hstep k (Nat.lt_succ_self k)
    have hpos_m : 0 < m ^ k := Nat.pow_pos hm
    have hpos_mp1 : 0 < m + 1 := by omega
    have h1 : (m + 1) ^ (k + 1) * V 0 ≤ (m + 1) * (m ^ k * V (2 * k)) := by
      rw [Nat.pow_succ, Nat.mul_comm ((m + 1) ^ k) (m + 1), Nat.mul_assoc]
      exact Nat.mul_le_mul_left (m + 1) ih_le
    have h2 : (m + 1) * (m ^ k * V (2 * k)) < m ^ k * (m * V (2 * k + 2)) := by
      have hre : (m + 1) * (m ^ k * V (2 * k)) = m ^ k * ((m + 1) * V (2 * k)) := by grind
      rw [hre]
      exact Nat.mul_lt_mul_of_pos_left hlast hpos_m
    have h3 : m ^ k * (m * V (2 * k + 2)) = m ^ (k + 1) * V (2 * (k + 1)) := by
      rw [Nat.pow_succ, Nat.mul_assoc]; rfl
    rw [h3] at h2
    exact ⟨Nat.le_of_lt (Nat.lt_of_le_of_lt h1 h2), fun _ => Nat.lt_of_le_of_lt h1 h2⟩

/-- **UNCONDITIONAL BOURGAIN / GREEN–TAO REGULAR NIL-BOHR RADIUS EXISTENCE THEOREM (`B03`, `OP-15B`):**
    Let `D ≥ 1` (nil-Bohr rank/doubling dimension), `m ≥ 1` (boundary precision `1/m`), and
    `K = D * m` shells covering `[R, 2R)` with monotone volumes `V 0 ≤ V 1 ≤ ... ≤ V (2*K)`
    satisfying the doubling volume bound `V (2*K) ≤ 2^D * V 0` (`V 0 ≥ 1`).
    Then there UNCONDITIONALLY EXISTS a regular radius shell `j < D * m` whose symmetric
    boundary `|B(ρ + η) \ B(ρ - η)| = V (2*j + 2) - V (2*j)` satisfies:
      `m * (V (2*j + 2) - V (2*j)) ≤ V (2*j + 1)`,
    i.e., `|B(ρ + η) \ B(ρ - η)| ≤ (1 / m) · |B(ρ)| = (D · η / R) · |B(ρ)|`! -/
theorem regular_nilbohr_radius_exists (D m : Nat) (hD : 1 ≤ D) (hm : 1 ≤ m)
    (V : Nat → Nat)
    (hmono : ∀ a b, a ≤ b → V a ≤ V b)
    (hdbl : V (2 * (D * m)) ≤ 2 ^ D * V 0) :
    ∃ j < D * m, m * (V (2 * j + 2) - V (2 * j)) ≤ V (2 * j + 1) := by
  by_cases hex : ∃ j < D * m, m * V (2 * j + 2) ≤ (m + 1) * V (2 * j)
  · rcases hex with ⟨j, hj, hle⟩
    refine ⟨j, hj, ?_⟩
    have hVle1 : V (2 * j) ≤ V (2 * j + 1) := hmono _ _ (by omega)
    have hVle2 : V (2 * j) ≤ V (2 * j + 2) := hmono _ _ (by omega)
    have hsub : m * (V (2 * j + 2) - V (2 * j)) = m * V (2 * j + 2) - m * V (2 * j) :=
      Nat.mul_sub_left_distrib m _ _
    have hmp1 : (m + 1) * V (2 * j) = m * V (2 * j) + V (2 * j) := by rw [Nat.add_mul, Nat.one_mul]
    omega
  · exfalso
    have hall : ∀ j < D * m, (m + 1) * V (2 * j) < m * V (2 * j + 2) := by
      intro j hj
      have hnot : ¬ (m * V (2 * j + 2) ≤ (m + 1) * V (2 * j)) := fun h => hex ⟨j, hj, h⟩
      omega
    have hKpos : 1 ≤ D * m := Nat.mul_pos hD hm
    have hlt := (shell_growth_product m hm V (D * m) hall).2 hKpos
    -- By Bernoulli: `(m + 1)^(D * m) = ((m + 1)^m)^D ≥ (2 * m^m)^D = 2^D * m^(D * m)`!
    have hbern : 2 ^ D * m ^ (D * m) ≤ (m + 1) ^ (D * m) := by
      have h1 := one_plus_inv_pow_ge_two m hm
      have h2 := Nat.pow_le_pow_left h1 D
      rw [Nat.mul_pow, ← Nat.pow_mul, ← Nat.pow_mul, Nat.mul_comm m D] at h2
      exact h2
    have hlow : 2 ^ D * m ^ (D * m) * V 0 ≤ (m + 1) ^ (D * m) * V 0 :=
      Nat.mul_le_mul_right (V 0) hbern
    have hhi : m ^ (D * m) * V (2 * (D * m)) ≤ m ^ (D * m) * (2 ^ D * V 0) :=
      Nat.mul_le_mul_left _ hdbl
    have heq : 2 ^ D * m ^ (D * m) * V 0 = m ^ (D * m) * (2 ^ D * V 0) := by grind
    omega

end M04Frontier.AllStepNilgroupsBCH
