import WikiPhysics.Basic

/-!
# Lehr (glassmaking) — annealing rates, residual stress, density of annealed glass

* Experimental axiom: the certified density of NIST SRM 1826b (annealed soda-lime glass, the
  composition of SRM 710a) at 20 °C, 2548.668 ± 0.032 kg/m³ (expanded uncertainty, 95 %).
* Within (honest note: a sensitivity check using the certificate's own expansion coefficient
  α = 9.6 × 10⁻⁶ /K, not an independent density): the same block at 20.4 °C,
  ρ₂₀/(1 + 3α·0.4), is still inside the bar.
* Excluded: the same block at 21 °C (the bar is equivalent to about ±0.4 K), a 0.2 % lower
  density typical of quenched (unannealed) glass, and 2500 kg/m³.
* Calculations: residence time in a 30 m lehr at 0.5 m/min; the slow-cool rate 50 K over 9 m;
  the allowed cooling rate q = 2κΔT/L² for 6 mm and 100 mm; the Adams–Williamson surface
  stress Eα q a²/(3κ(1 − ν)) per K/s for a 4 mm wall.
-/

namespace WikiPhysics.Lehr

axiom rho1826b : ℝ
axiom nist_srm1826b : (pm 2548.668 0.032).mem rho1826b

theorem warm_by_0_4K_within_error_bar :
    (pm 2548.668 0.032).mem ((2548.668 : ℝ) / (1 + 3 * 9.6e-6 * 0.4)) := by
  unfold pm Bar.mem; constructor <;> norm_num

theorem warm_by_1K_excluded : ¬ (pm 2548.668 0.032).mem ((2548.668 : ℝ) / (1 + 3 * 9.6e-6 * 1)) := by
  unfold pm Bar.mem; rintro ⟨h, _⟩; norm_num at h

theorem quenched_excluded : ¬ (pm 2548.668 0.032).mem ((2548.668 : ℝ) * (1 - 0.002)) := by
  unfold pm Bar.mem; rintro ⟨h, _⟩; norm_num at h

theorem round_value_excluded : ¬ (pm 2548.668 0.032).mem (2500 : ℝ) := by
  unfold pm Bar.mem; rintro ⟨h, _⟩; norm_num at h

theorem residence_time : (30 : ℝ) / 0.5 = 60 ∧ (545 - 495 : ℝ) / (9 / 0.5) > 2.7 := by
  constructor <;> norm_num

/-- q = 2 κ ΔT / L² in K/h, κ = 1/(2500·840), ΔT = 1 K. -/
theorem cooling_rates :
    (95.2 : ℝ) < 2 * (1 / (2500 * 840)) * 1 / 0.006 ^ 2 * 3600 ∧
      (2 : ℝ) * (1 / (2500 * 840)) * 1 / 0.006 ^ 2 * 3600 < 95.3 ∧
      (0.342 : ℝ) < 2 * (1 / (2500 * 840)) * 1 / 0.1 ^ 2 * 3600 ∧
      (2 : ℝ) * (1 / (2500 * 840)) * 1 / 0.1 ^ 2 * 3600 < 0.343 := by
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩

/-- Surface stress per (K/s) of cooling, a = 2 mm half-thickness (Pa). -/
theorem adams_williamson :
    (2.26e6 : ℝ) < 70e9 * 9e-6 * 1 * (2e-3) ^ 2 / (3 * (1 / (2500 * 840)) * (1 - 0.22)) ∧
      (70e9 : ℝ) * 9e-6 * 1 * (2e-3) ^ 2 / (3 * (1 / (2500 * 840)) * (1 - 0.22)) < 2.27e6 := by
  constructor <;> norm_num

end WikiPhysics.Lehr
