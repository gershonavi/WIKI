import WikiPhysics.Basic

/-!
# Neutron electric dipole moment (מומנט דיפול חשמלי של הנייטרון)

**Experimental axiom** (unit `10⁻²⁶ e·cm`): `d_n = 0.0 ± 1.1 (stat) ± 0.2 (sys)` (Abel et al., Phys. Rev. Lett. 124,
081803, 2020). Both errors are published; adding them linearly to `± 1.3` is **our** choice.
* `standard_model_within_error_bar`: the estimate `10⁻³¹ e·cm` lies inside the bar (compatible, far from tested);
* `naive_size_excluded`: a charge separation of one femtometre, `10⁻¹³ e·cm`, is excluded;
* `large_susy_excluded`: `10⁻²⁵ e·cm`, the upper end quoted for supersymmetric models, is excluded;
* `theta_bound`: if `d_n = 1·10⁻¹⁶ θ e·cm` (the low end of the model estimates), then `|θ| ≤ 1.3 × 10⁻¹⁰`.

Worked numbers: `dipole_from_frequencies` (extracting `d` from two frequencies), the shift 0.19 μHz, the equivalent
drift of the magnetic field, the statistical sensitivity of one cycle and of one day, the speed of ultracold neutrons.

Not checked: the theoretical estimates themselves, the Ramsey resonance formula, and the figure.
-/

namespace WikiPhysics.NeutronElectricDipole

open WikiPhysics

noncomputable section

axiom d : ℝ
axiom d_measured : (pm 0 1.3).mem d

lemma d_lo : (-1.3 : ℝ) ≤ d := by
  have h : (0 : ℝ) - 1.3 ≤ d := d_measured.1
  linarith
lemma d_hi : d ≤ (1.3 : ℝ) := by
  have h : d ≤ (0 : ℝ) + 1.3 := d_measured.2
  linarith

/-- `10⁻³¹ = 10⁻⁵ × 10⁻²⁶` -/
theorem standard_model_within_error_bar : (pm 0 1.3).mem (1e-31 / 1e-26 : ℝ) := by
  constructor
  · show (0 : ℝ) - 1.3 ≤ 1e-31 / 1e-26
    norm_num
  · show (1e-31 / 1e-26 : ℝ) ≤ 0 + 1.3
    norm_num

theorem naive_size_excluded : d < (1e-13 / 1e-26 : ℝ) := by
  have h : (1.3 : ℝ) < 1e-13 / 1e-26 := by norm_num
  linarith [d_hi]

theorem large_susy_excluded : d < (1e-25 / 1e-26 : ℝ) := by
  have h : (1.3 : ℝ) < 1e-25 / 1e-26 := by norm_num
  linarith [d_hi]

theorem theta_bound (θ : ℝ) (h : d = 1e-16 * θ / 1e-26) : |θ| ≤ (1.3e-10 : ℝ) := by
  have h1 := d_lo
  have h2 := d_hi
  have e : d = 1e10 * θ := by rw [h]; ring
  rw [e] at h1 h2
  rw [abs_le]
  constructor
  · norm_num at *; linarith
  · norm_num at *; linarith

/-- parallel and antiparallel fields: the magnetic part cancels in the difference -/
theorem dipole_from_frequencies (h' μ B E d f1 f2 : ℝ) (hE : E ≠ 0)
    (h1 : h' * f1 = 2 * (μ * B + d * E)) (h2 : h' * f2 = 2 * (μ * B - d * E)) :
    d = h' * (f1 - f2) / (4 * E) := by
  rw [eq_div_iff (mul_ne_zero four_ne_zero hE)]
  linarith

/-- shift in μHz for `d = 1.8e-26 e cm`, `E = 11 kV/cm`; `h = 4.1357e-15 eV s` -/
theorem shift_value : (0.19 : ℝ) < 4 * 1.8e-26 * 11000 / 4.1357e-15 * 1e6 ∧
    4 * 1.8e-26 * 11000 / 4.1357e-15 * 1e6 < (0.193 : ℝ) := by
  constructor <;> norm_num

/-- the same shift as a change of field, in fT, with 29.16 MHz/T -/
theorem field_equivalent : (6.5 : ℝ) < 0.1915e-6 / 29.16e6 * 1e15 ∧ 0.1915e-6 / 29.16e6 * 1e15 < (6.6 : ℝ) := by
  constructor <;> norm_num

/-- one cycle, unit `10⁻²⁴ e·cm`: α = 0.75, E = 11 kV/cm, T = 180 s, N = 15000 -/
theorem cycle_sensitivity (r : ℝ) (hr : 0 < r) (h : r ^ 2 = 15000) :
    (1.80 : ℝ) < 6.582e-16 / (2 * 0.75 * 11000 * 180 * r) * 1e24 ∧
    6.582e-16 / (2 * 0.75 * 11000 * 180 * r) * 1e24 < (1.82 : ℝ) := by
  have a : (122.4 : ℝ) < r := by nlinarith
  have b : r < (122.5 : ℝ) := by nlinarith
  have e : 6.582e-16 / (2 * 0.75 * 11000 * 180 * r) * 1e24 = (6.582e-16 / (2 * 0.75 * 11000 * 180) * 1e24) / r := by
    field_simp
  rw [e]
  constructor
  · rw [lt_div_iff₀ hr]; norm_num; linarith
  · rw [div_lt_iff₀ hr]; norm_num; linarith

/-- 288 cycles a day: divide by `√288`, unit `10⁻²⁶ e·cm` -/
theorem day_sensitivity (q : ℝ) (hq : 0 < q) (h : q ^ 2 = 288) :
    (10.6 : ℝ) < 181 / q ∧ 181 / q < (10.7 : ℝ) := by
  have a : (16.97 : ℝ) < q := by nlinarith
  have b : q < (16.98 : ℝ) := by nlinarith
  constructor
  · rw [lt_div_iff₀ hq]; linarith
  · rw [div_lt_iff₀ hq]; linarith

/-- speed of a 250 neV neutron -/
theorem ucn_speed (v : ℝ) (hv : 0 < v) (h : v ^ 2 = 2 * 250e-9 * 1.602e-19 / 1.675e-27) :
    (6.9 : ℝ) < v ∧ v < (6.93 : ℝ) := by
  norm_num at h
  constructor <;> nlinarith

/-- blown up to the size of the Earth, in micrometres (neutron radius 0.8 fm) -/
theorem earth_scale : (1.4 : ℝ) < 1.8e-26 / 0.8e-13 * 6.371e6 * 1e6 ∧ 1.8e-26 / 0.8e-13 * 6.371e6 * 1e6 < (1.5 : ℝ) := by
  constructor <;> norm_num

end

end WikiPhysics.NeutronElectricDipole
