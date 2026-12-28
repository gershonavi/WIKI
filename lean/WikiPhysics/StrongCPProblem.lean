import Mathlib

/-!
# Strong CP problem — בעיית CP החזקה

* `theta_bar_invariant`: a chiral rotation moves the phase between θ and the mass, the sum is unchanged.
* `naive_edm`: 10⁻¹³ cm times the quark mass suppression is 1.5e-16 to 1.7e-16 e·cm.
* `theta_within_error_bar`: |d_n| ≤ 1.12e-26 (one standard deviation) and a coefficient of at least 1.4e-16
  force |θ̄| < 1e-10; `theta_one_excluded`: θ̄ = 1 is impossible.
* `theta_limit_central`: 1.8e-26/2.4e-16 = 7.5e-11.
* `precession`, `turn_days`, `earth_scale`: the illustrations.
* `vacuum_minimum`: sin² ≥ 0 makes θ̄ = 0 a minimum of V, for 0 ≤ k ≤ 1 (k = 4 m_u m_d/(m_u+m_d)²);
  `k_le_one`.
* `axion_mass`: 5.7e-6 to 5.9e-6 eV for f_a = 10¹² GeV, z = 0.47.

Experimental axioms (published values, looked up).
* d_n = (0.0 ± 1.1 ± 0.2)e-26 e·cm, published 2020; the two errors are combined in quadrature, 1.12.
* Coefficient d_n/θ̄ = (2.4 ± 1.0)e-16 e·cm: a published theoretical estimate, not a measurement.
Not proved: the anomaly, the vacuum energy formula.
* The neutron value and its published limit 1.8e-26 (90 %) were looked up (arXiv:2103.01898), and the axion mass 5.70 ± 0.07 μeV (arXiv:1511.02867), a theoretical value with a theoretical error.
* `sensitivity`: ħ/(2αET√N) lies between 0.8e-26 and 0.9e-26 e·cm; √N is bounded by squares; α = 0.76 is a rounded value from memory. `theta_pi`, `energy_scale`: V(π) − V(0). `leading_order_close`: our formula with z = 0.47 is within 4 % of 5.70 μeV.
* `axion_number`: 0.45 GeV/cm³ over 5.7 μeV. `quality`: exponents for d = 12 and d = 13.
-/

namespace WikiPhysics.StrongCPProblem

noncomputable section

open Real

theorem theta_bar_invariant (th ph al : ℝ) : (th - 2 * al) + (ph + 2 * al) = th + ph := by ring

theorem naive_edm : (1.5e-16 : ℝ) < 1e-13 * (1.5 / 940) ∧ (1e-13 : ℝ) * (1.5 / 940) < 1.7e-16 := by
  constructor <;> norm_num

axiom dn : ℝ
/-- neutron electric dipole moment in e·cm; published errors in quadrature -/
axiom dn_bar : |dn| ≤ 1.12e-26

axiom coeff : ℝ
/-- theoretical coefficient d_n/θ̄ in e·cm; published bar -/
axiom coeff_bar : |coeff - 2.4e-16| ≤ 1.0e-16

theorem theta_within_error_bar (th : ℝ) (h : dn = coeff * th) : |th| < 1e-10 := by
  have c := abs_le.mp coeff_bar
  have l : (1.4e-16 : ℝ) ≤ coeff := by linarith [c.1]
  have p : 0 < coeff := by linarith
  have d := dn_bar
  rw [h, abs_mul, abs_of_pos p] at d
  by_contra hn
  have g : (1e-10 : ℝ) ≤ |th| := not_lt.mp hn
  have k : (1.4e-16 : ℝ) * 1e-10 ≤ coeff * |th| := mul_le_mul l g (by norm_num) p.le
  norm_num at k d
  linarith

theorem theta_one_excluded : dn ≠ coeff * 1 := by
  intro h
  have t := theta_within_error_bar 1 h
  norm_num at t

theorem theta_limit_central : (1.8e-26 : ℝ) / 2.4e-16 = 7.5e-11 := by norm_num

theorem quadrature : (1.1 : ℝ) ^ 2 + 0.2 ^ 2 < 1.12 ^ 2 := by norm_num

theorem precession : (5.4e-7 : ℝ) < 2 * 1.8e-26 * 1e4 / 6.582e-16 ∧
    (2 : ℝ) * 1.8e-26 * 1e4 / 6.582e-16 < 5.5e-7 := by constructor <;> norm_num

theorem turn_days : (132 : ℝ) < 2 * π / (2 * 1.8e-26 * 1e4 / 6.582e-16) / 86400 ∧
    2 * π / (2 * 1.8e-26 * 1e4 / 6.582e-16) / 86400 < (134 : ℝ) := by
  have h1 := Real.pi_gt_d4
  have h2 := Real.pi_lt_d4
  have e : 2 * π / (2 * 1.8e-26 * 1e4 / 6.582e-16) / 86400
      = π * (2 / (2 * 1.8e-26 * 1e4 / 6.582e-16) / 86400) := by ring
  rw [e]
  constructor <;> norm_num <;> linarith

/-- the bound scaled from a radius of 1e-13 cm to the radius of the Earth, in metres -/
theorem earth_scale : (1.1e-6 : ℝ) < 1.8e-26 / 1e-13 * 6.371e6 ∧
    (1.8e-26 : ℝ) / 1e-13 * 6.371e6 < 1.2e-6 := by constructor <;> norm_num

/-- vacuum energy in units of m_π² f_π², as a function of s = sin²(θ̄/2) -/
def V (k s : ℝ) : ℝ := -Real.sqrt (1 - k * s)

theorem vacuum_minimum (k x : ℝ) (hk : 0 ≤ k) : V k 0 ≤ V k (Real.sin (x / 2) ^ 2) := by
  unfold V
  have h : Real.sqrt (1 - k * Real.sin (x / 2) ^ 2) ≤ Real.sqrt (1 - k * 0) := by
    apply Real.sqrt_le_sqrt
    have : 0 ≤ k * Real.sin (x / 2) ^ 2 := mul_nonneg hk (sq_nonneg _)
    linarith
  linarith

theorem k_le_one (a b : ℝ) (ha : 0 < a) (hb : 0 < b) : 4 * a * b / (a + b) ^ 2 ≤ 1 := by
  rw [div_le_one (by positivity)]
  nlinarith [sq_nonneg (a - b)]

/-- axion mass in eV: m_π = 135 MeV, f_π = 92 MeV, f_a = 10¹⁵ MeV, and 10⁶ eV per MeV -/
def mAxion : ℝ := Real.sqrt 0.47 * (135 * 92 / 1.47 * 1e-9)

theorem axion_mass : (5.7e-6 : ℝ) < mAxion ∧ mAxion < (5.9e-6 : ℝ) := by
  have l : (0.685 : ℝ) < Real.sqrt 0.47 := by
    rw [Real.lt_sqrt (by norm_num)]; norm_num
  have u : Real.sqrt 0.47 < (0.686 : ℝ) := by
    rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have k : (0 : ℝ) < 135 * 92 / 1.47 * 1e-9 := by norm_num
  unfold mAxion
  constructor
  · calc (5.7e-6 : ℝ) < 0.685 * (135 * 92 / 1.47 * 1e-9) := by norm_num
      _ < Real.sqrt 0.47 * (135 * 92 / 1.47 * 1e-9) := mul_lt_mul_of_pos_right l k
  · calc Real.sqrt 0.47 * (135 * 92 / 1.47 * 1e-9) < 0.686 * (135 * 92 / 1.47 * 1e-9) :=
        mul_lt_mul_of_pos_right u k
      _ < (5.9e-6 : ℝ) := by norm_num

theorem axion_frequency : (1.3e9 : ℝ) < 5.8e-6 / 4.135667696e-15 ∧
    (5.8e-6 : ℝ) / 4.135667696e-15 < 1.5e9 := by constructor <;> norm_num

theorem sensitivity (r : ℝ) (hr : 0 < r) (h : r ^ 2 = 11400 * 54068) :
    (0.8e-26 : ℝ) < 6.582e-16 / (2 * 0.76 * 1.1e4 * 180 * r) ∧ 6.582e-16 / (2 * 0.76 * 1.1e4 * 180 * r) < (0.9e-26 : ℝ) := by
  have a : (24800 : ℝ) < r := by nlinarith
  have b : r < (24900 : ℝ) := by nlinarith
  constructor
  · rw [lt_div_iff₀ (by positivity)]; nlinarith
  · rw [div_lt_iff₀ (by positivity)]; nlinarith

theorem theta_pi (a b : ℝ) (h : a + b ≠ 0) : 1 - 4 * a * b / (a + b) ^ 2 = ((b - a) / (a + b)) ^ 2 := by
  rw [div_pow, eq_div_iff (pow_ne_zero 2 h), sub_mul, div_mul_cancel₀ _ (pow_ne_zero 2 h)]
  ring

theorem energy_scale : |((1 - (1 - 0.48) / (1 + 0.48)) * (135 * 92) ^ 2 : ℝ) - 1.0e8| < 0.01e8 ∧
    |(1.0e8 / 197.327 ^ 3 : ℝ) - 13| < 0.1 := by
  constructor <;> (rw [abs_lt]; constructor <;> norm_num)

theorem leading_order_close : |mAxion - 5.70e-6| < 0.04 * 5.70e-6 := by
  obtain ⟨a, b⟩ := axion_mass
  rw [abs_lt]; constructor <;> linarith

theorem axion_number : |(0.45e9 / 5.7e-6 : ℝ) - 7.9e13| < 0.05e13 := by rw [abs_lt]; constructor <;> norm_num

theorem quality : (76.3 - 7.08 * 13 : ℝ) < -14.5 ∧ -14.5 < (76.3 - 7.08 * 12 : ℝ) := by constructor <;> norm_num

end

end WikiPhysics.StrongCPProblem
