import WikiPhysics.Basic

/-!
# Pauli equation (משוואת פאולי)

Checks of the derivations and worked numbers of the article.

* **Pauli matrices**: `σ_x σ_y = i σ_z` and `σ_x² = 1` as explicit 2×2 complex matrices.
* **Squared Hamiltonian**: with `π × π = iħq B`, the identity `π² + i · (iħq B) = π² − ħq B`
  (scalar algebra over ℂ).
* **Bohr magneton and ESR**: `μ_B = e h/(4π m_e)` lies between 9.273·10⁻²⁴ and 9.275·10⁻²⁴ J/T,
  and the spin-flip frequency at 1 T, `2μ_B/h = e/(2π m_e)`, between 27.98 and 28.00 GHz,
  using the CODATA bar on `m_e` from `WikiPhysics.Basic`.
* **Spin precession**: the flip probability `sin²θ sin²(ωt/2)` equals 1 for `θ = π/2, ωt = π`
  and 1/4 for `θ = π/6, ωt = π`.
* **Landau levels**: with `ħω_c = 2μ_B B`, `E(n, +) = E(n+1, −)`.
* **Stern–Gerlach** and **diamagnetic** worked numbers.
* **Fine structure**: the n = 2 contributions in units of `α⁴mc²/128` add up to −5, −5, −1, in
  agreement with `−4 (n/(j + ½) − ¾)`; the 2p splitting `α⁴ mc²/32` with `α = 1/137.035999` and
  `mc² = 510998.95 eV` (CODATA values from memory) corresponds to 10.94–10.96 GHz.

**Experimental axiom**: the measured hydrogen 2p₃/₂–2p₁/₂ fine-structure interval, about
10.969 GHz (value from memory). We use **our own** bar of ±0.03 GHz, much wider than the
experimental uncertainty, because the leading-order theory of the article omits the anomalous moment
and the reduced-mass correction (together about +0.02 GHz). `fs_within_error_bar` proves that the
leading-order value lies inside this bar.
Not checked: the Dirac reduction and the Foldy–Wouthuysen expansion themselves, which are quoted.
-/

namespace WikiPhysics.PauliEquation

open Real Matrix

noncomputable section

/-! ## Pauli matrices -/

def sx : Matrix (Fin 2) (Fin 2) ℂ := !![0, 1; 1, 0]
def sy : Matrix (Fin 2) (Fin 2) ℂ := !![0, -Complex.I; Complex.I, 0]
def sz : Matrix (Fin 2) (Fin 2) ℂ := !![1, 0; 0, -1]

theorem sx_sy : sx * sy = Complex.I • sz := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [sx, sy, sz, Matrix.mul_apply, Fin.sum_univ_two]

theorem sx_sq : sx * sx = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [sx, Matrix.mul_apply, Fin.sum_univ_two]

/-! ## The magnetic term -/

theorem squared_hamiltonian (pi2 ħ q B : ℂ) :
    pi2 + Complex.I * (Complex.I * ħ * q * B) = pi2 - ħ * q * B := by
  have : Complex.I * Complex.I = -1 := Complex.I_mul_I
  linear_combination (ħ * q * B) * this

/-! ## Bohr magneton and ESR frequency -/

theorem denom_bounds : 5.7234e-30 < 2 * π * m_e ∧ 2 * π * m_e < 5.7237e-30 := by
  have hp1 := Real.pi_gt_d4
  have hp2 := Real.pi_lt_d4
  obtain ⟨m1, m2⟩ := m_e_bar
  have hm : 0 < m_e := m_e_pos
  constructor
  · nlinarith [mul_pos (sub_pos.2 hp1) hm]
  · nlinarith [mul_pos (sub_pos.2 hp2) hm]

theorem esr_frequency : 27.98e9 < e / (2 * π * m_e) ∧ e / (2 * π * m_e) < 28.00e9 := by
  obtain ⟨d1, d2⟩ := denom_bounds
  have hd : 0 < 2 * π * m_e := by linarith
  unfold e
  constructor
  · rw [lt_div_iff₀ hd]; nlinarith
  · rw [div_lt_iff₀ hd]; nlinarith

theorem bohr_magneton : 9.273e-24 < e * h / (2 * (2 * π * m_e)) ∧
    e * h / (2 * (2 * π * m_e)) < 9.275e-24 := by
  obtain ⟨d1, d2⟩ := denom_bounds
  have hd : 0 < 2 * (2 * π * m_e) := by linarith
  unfold e h
  constructor
  · rw [lt_div_iff₀ hd]; nlinarith
  · rw [div_lt_iff₀ hd]; nlinarith

/-- ESR field at 9.5 GHz -/
theorem esr_x_band : (0.339 : ℝ) < 9.5 / 27.99 ∧ (9.5 : ℝ) / 27.99 < 0.340 := by
  constructor <;> norm_num

/-- full flip after `1/(2 · 27.99 GHz)` ≈ 17.9 ps -/
theorem flip_time : (17.8e-12 : ℝ) < 1 / (2 * 27.99e9) ∧ 1 / (2 * 27.99e9) < (18.0e-12 : ℝ) := by
  constructor <;> norm_num

/-! ## Spin precession -/

def Pflip (θ φ : ℝ) : ℝ := Real.sin θ ^ 2 * Real.sin (φ / 2) ^ 2

theorem Pflip_full : Pflip (π / 2) π = 1 := by
  unfold Pflip; rw [Real.sin_pi_div_two]; norm_num

theorem Pflip_30 : Pflip (π / 6) π = 1 / 4 := by
  unfold Pflip; rw [Real.sin_pi_div_six, Real.sin_pi_div_two]; norm_num

/-! ## Landau levels -/

def Elevel (μB B : ℝ) (n : ℕ) (σ : ℝ) : ℝ := 2 * μB * B * ((n : ℝ) + 1 / 2) + σ * μB * B

theorem landau_degeneracy (μB B : ℝ) (n : ℕ) : Elevel μB B n 1 = Elevel μB B (n + 1) (-1) := by
  unfold Elevel; push_cast; ring

/-! ## Stern–Gerlach and diamagnetism -/

theorem sg_force : (9.27e-24 : ℝ) * 1e3 = 9.27e-21 := by norm_num

theorem sg_deflection : (1.2e-4 : ℝ) < 0.5 * (9.27e-21 / (108 * 1.66e-27)) * (0.035 / 500) ^ 2 ∧
    0.5 * (9.27e-21 / (108 * 1.66e-27)) * (0.035 / 500) ^ 2 < (1.3e-4 : ℝ) := by
  constructor <;> norm_num

theorem diamagnetic : (1.9e-29 : ℝ) < (1.602e-19) ^ 2 * 2 * (5.29e-11) ^ 2 / (8 * 9.109e-31) ∧
    (1.602e-19 : ℝ) ^ 2 * 2 * (5.29e-11) ^ 2 / (8 * 9.109e-31) < 2.0e-29 := by
  constructor <;> norm_num

/-! ## Fine structure of n = 2 (units α⁴mc²/128) -/

theorem fs_2s : (-13 : ℝ) + 0 + 8 = -5 := by norm_num
theorem fs_2p12 : (-7 / 3 : ℝ) + (-8 / 3) + 0 = -5 := by norm_num
theorem fs_2p32 : (-7 / 3 : ℝ) + 4 / 3 + 0 = -1 := by norm_num

/-- `α⁴mc²/(2n⁴) = 4` units for n = 2, and the Dirac formula `−4 (n/(j+½) − ¾)` -/
theorem fs_formula : (128 : ℝ) / (2 * 2 ^ 4) = 4 ∧ -4 * (2 / (1 / 2 + 1 / 2) - 3 / 4 : ℝ) = -5 ∧
    -4 * (2 / (3 / 2 + 1 / 2) - 3 / 4 : ℝ) = -1 := by
  refine ⟨by norm_num, by norm_num, by norm_num⟩

def alpha : ℝ := 1 / 137.035999
def mc2 : ℝ := 510998.95

/-- the 2p splitting `α⁴ mc² / 32` converted to Hz with the exact `e/h` -/
def fsFreq : ℝ := alpha ^ 4 * mc2 / 32 * e / h

theorem fsFreq_bounds : 10.94e9 < fsFreq ∧ fsFreq < 10.96e9 := by
  unfold fsFreq alpha mc2 e h; constructor <;> norm_num

axiom fs_exp : ℝ
/-- our bar: ±0.03 GHz around 10.969 GHz -/
axiom fs_exp_bar : 10.939e9 ≤ fs_exp ∧ fs_exp ≤ 10.999e9

theorem fs_within_error_bar : |fsFreq - 10.969e9| ≤ 0.03e9 := by
  obtain ⟨h1, h2⟩ := fsFreq_bounds
  rw [abs_le]; constructor <;> linarith

theorem fs_theory_vs_exp : |fsFreq - fs_exp| ≤ 0.06e9 := by
  obtain ⟨h1, h2⟩ := fsFreq_bounds
  obtain ⟨e1, e2⟩ := fs_exp_bar
  rw [abs_le]; constructor <;> linarith

/-- the QED and recoil factors bring the leading-order value to about 10.969 GHz -/
theorem corrected : (10.968 : ℝ) < 10.949 * 1.0023 * 0.99946 ∧ 10.949 * 1.0023 * 0.99946 < (10.970 : ℝ) := by
  constructor <;> norm_num

end

end WikiPhysics.PauliEquation
