import WikiPhysics.Basic

/-!
# Quantum foundations (יסודות מכניקת הקוונטים)

Checks of the worked examples of the article.

* **CHSH, local bound**: for every deterministic assignment `a₀,a₁,b₀,b₁ ∈ {±1}` the CHSH
  combination `a₀b₀ + a₀b₁ + a₁b₀ - a₁b₁` is `±2` (all 16 cases, by `decide`), and any average
  of numbers in `[-2, 2]` with probability weights lies in `[-2, 2]` (`lhv_average`).
* **CHSH, quantum value**: with `E(α,β) = -cos(α-β)` and the angles `0, π/2` (Alice),
  `π/4, -π/4` (Bob), `S = -2√2`; and `2.82 < 2√2 < 2.83`.
* **PR box**: `S = 4`.
* **Mermin–Peres square**: no assignment of `±1` values (encoded as Booleans, `true = -1`) to the
  nine entries makes all three row products `+1`, the first two column products `+1` and the
  third `-1` (512 cases, by `decide`). The operator identities of the square are *not* checked.
* **Parameter counting**: `N + N(N-1) = N²`; `K = 16 = 4·4` for two qubits, and for real
  quantum theory `K = N(N+1)/2` gives `10 ≠ 3·3`.
* **GRW**: `10²³ · 10⁻¹⁶ = 10⁷` hits per second.

**Experimental axiom**: the CHSH value of the loophole-free Delft experiment (Hensen et al.
2015), `S = 2.42 ± 0.20` (published value and bar, quoted from memory). We prove
`local_bound_excluded` (every value in the bar exceeds 2) and that the bar lies below the
Tsirelson bound `2√2` and far below the PR-box value 4. The ideal quantum value `2√2` lies
*outside* the bar (above it); we state that too.
-/

namespace WikiPhysics.QuantumFoundations

open WikiPhysics

noncomputable section

/-! ## Local hidden variables -/

/-- `true ↦ +1`, `false ↦ -1`. -/
def pm1 (x : Bool) : ℤ := if x then 1 else -1

theorem chsh_deterministic : ∀ a₀ a₁ b₀ b₁ : Bool,
    pm1 a₀ * pm1 b₀ + pm1 a₀ * pm1 b₁ + pm1 a₁ * pm1 b₀ - pm1 a₁ * pm1 b₁ = 2 ∨
    pm1 a₀ * pm1 b₀ + pm1 a₀ * pm1 b₁ + pm1 a₁ * pm1 b₀ - pm1 a₁ * pm1 b₁ = -2 := by
  decide

theorem chsh_factor (a₀ a₁ b₀ b₁ : ℝ) :
    a₀ * b₀ + a₀ * b₁ + a₁ * b₀ - a₁ * b₁ = a₀ * (b₀ + b₁) + a₁ * (b₀ - b₁) := by ring

/-- Averaging over hidden variables keeps `|S| ≤ 2`. -/
theorem lhv_average {ι : Type*} (s : Finset ι) (p x : ι → ℝ) (hp : ∀ i, 0 ≤ p i)
    (hsum : ∑ i ∈ s, p i = 1) (hx : ∀ i, |x i| ≤ 2) : |∑ i ∈ s, p i * x i| ≤ 2 := by
  calc |∑ i ∈ s, p i * x i| ≤ ∑ i ∈ s, |p i * x i| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ i ∈ s, p i * |x i| := by
        apply Finset.sum_congr rfl
        intro i _
        rw [abs_mul, abs_of_nonneg (hp i)]
    _ ≤ ∑ i ∈ s, p i * 2 := by
        apply Finset.sum_le_sum
        intro i _
        exact mul_le_mul_of_nonneg_left (hx i) (hp i)
    _ = 2 := by rw [← Finset.sum_mul, hsum, one_mul]

/-! ## Quantum value -/

def E (α β : ℝ) : ℝ := -Real.cos (α - β)

def Squantum : ℝ :=
  E 0 (Real.pi / 4) + E 0 (-(Real.pi / 4)) + E (Real.pi / 2) (Real.pi / 4)
    - E (Real.pi / 2) (-(Real.pi / 4))

theorem Squantum_value : Squantum = -2 * Real.sqrt 2 := by
  unfold Squantum E
  have h1 : (0 : ℝ) - Real.pi / 4 = -(Real.pi / 4) := by ring
  have h2 : (0 : ℝ) - -(Real.pi / 4) = Real.pi / 4 := by ring
  have h3 : Real.pi / 2 - Real.pi / 4 = Real.pi / 4 := by ring
  have h4 : Real.pi / 2 - -(Real.pi / 4) = Real.pi - Real.pi / 4 := by ring
  rw [h1, h2, h3, h4, Real.cos_neg, Real.cos_pi_sub, Real.cos_pi_div_four]
  ring

theorem tsirelson_numeric : 2.82 < 2 * Real.sqrt 2 ∧ 2 * Real.sqrt 2 < 2.83 := by
  have a : 1.41 < Real.sqrt 2 := (Real.lt_sqrt (by norm_num)).mpr (by norm_num)
  have b : Real.sqrt 2 < 1.415 := (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
  constructor <;> linarith

theorem quantum_violates_local : 2 < |Squantum| := by
  rw [Squantum_value]
  have a : 1.41 < Real.sqrt 2 := (Real.lt_sqrt (by norm_num)).mpr (by norm_num)
  rw [abs_of_neg (by linarith)]
  linarith

/-! ## PR box -/

theorem pr_box : (1 : ℤ) + 1 + 1 - (-1) = 4 := by norm_num

/-! ## Mermin–Peres square -/

/-- Rows: `xor = false` (product `+1`); columns 1, 2: `xor = false`; column 3: `xor = true`
(product `-1`). No assignment satisfies all six. -/
theorem mermin_peres : ∀ a b c d e f g h i : Bool,
    ¬ ((Bool.xor a (Bool.xor b c)) = false ∧ (Bool.xor d (Bool.xor e f)) = false ∧ (Bool.xor g (Bool.xor h i)) = false ∧
       (Bool.xor a (Bool.xor d g)) = false ∧ (Bool.xor b (Bool.xor e h)) = false ∧ (Bool.xor c (Bool.xor f i)) = true) := by
  decide

/-! ## Parameter counting -/

theorem density_matrix_params (N : ℕ) : N + N * (N - 1) = N ^ 2 := by
  cases N with
  | zero => simp
  | succ n =>
    have hn : n + 1 - 1 = n := by omega
    rw [hn]; ring

theorem two_qubits : (4 : ℕ) ^ 2 = 16 ∧ 2 ^ 2 * 2 ^ 2 = 16 := by decide
theorem rebits : 4 * (4 + 1) / 2 = 10 ∧ 2 * (2 + 1) / 2 = 3 ∧ (10 : ℕ) ≠ 3 * 3 := by decide

/-! ## GRW -/

theorem grw_rate : (1e23 : ℝ) * 1e-16 = 1e7 := by norm_num
theorem grw_time : (1 : ℝ) / 1e7 = 1e-7 := by norm_num

/-! ## Experiment: loophole-free CHSH test -/

/-- CHSH value measured by Hensen et al. (2015). -/
axiom S_delft : ℝ
/-- `2.42 ± 0.20` (published bar, quoted from memory). -/
axiom S_delft_bar : 2.22 ≤ S_delft ∧ S_delft ≤ 2.62

theorem local_bound_excluded : 2 < S_delft := by
  have := S_delft_bar.1; linarith

theorem below_tsirelson : S_delft < 2 * Real.sqrt 2 := by
  have := S_delft_bar.2
  have := tsirelson_numeric.1
  linarith

theorem pr_box_excluded : S_delft < 4 := by
  have := S_delft_bar.2; linarith

/-- The ideal quantum value is above the measured bar (imperfect entangled state). -/
theorem ideal_quantum_outside_error_bar : 2.62 < 2 * Real.sqrt 2 := by
  have := tsirelson_numeric.1; linarith

end

end WikiPhysics.QuantumFoundations
