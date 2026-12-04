import WikiPhysics.Basic

/-!
# אנומליית הנייטרינים המהירים מהאור של OPERA (2011)

The numbers of the OPERA time-of-flight measurement, CERN → Gran Sasso.

* Measured quantities are axioms with error bars.
* The theory (special relativity, with neutrino mass ≲ 1 eV) predicts an early arrival
  `δt = 0` to far better than a nanosecond; `final_within_error_bar` shows that the final
  OPERA result contains this prediction, while `sep2011_outside_error_bar` records that the
  2011 result (before the two hardware faults were found) excluded it.
-/

namespace WikiPhysics.OPERA
open WikiPhysics

/-- Baseline from the BCT at CERN to the OPERA reference point, m (±0.20 m). -/
def L : ℝ := 731278.0

/-- Time of flight of light over the baseline, s. -/
noncomputable def tof : ℝ := L / c

theorem tof_value : 2.4392e-3 < tof ∧ tof < 2.4393e-3 := by
  unfold tof L c
  constructor <;> norm_num

/-- `v/c − 1 = δt / (L/c − δt)`: from `v = L / (L/c − δt)`, written with `T = L/c` (so `L = T c`). -/
theorem rel_speed (T δt v : ℝ) (h : T - δt ≠ 0) (hv : v ≠ 0) :
    T * v / (T - δt) / v - 1 = δt / (T - δt) := by
  have h1 : T * v / (T - δt) / v = T / (T - δt) := by
    field_simp
    try ring
  rw [h1, div_sub_one h]
  congr 1
  ring

/-- September 2011: δt = 60.7 ns gives (v − c)/c ≈ 2.49 × 10⁻⁵, about 1 part in 40 000. -/
theorem sep2011_fraction : 2.48e-5 < 60.7e-9 / (tof - 60.7e-9) ∧
    60.7e-9 / (tof - 60.7e-9) < 2.50e-5 := by
  unfold tof L c
  constructor <;> norm_num

/-- November 2011: δt = 57.8 ns gives about 1 part in 42 000. -/
theorem nov2011_fraction : 41000 < (tof - 57.8e-9) / 57.8e-9 ∧
    (tof - 57.8e-9) / 57.8e-9 < 43000 := by
  unfold tof L c
  constructor <;> norm_num

/-- Statistical and systematic errors are independent, so their variances add:
`σ² = 6.9² + 7.4² = 102.37`, `σ ≈ 10.1` ns, and `60.7/σ ≈ 6.0`. -/
theorem sep2011_sigma : (10.1 : ℝ) ^ 2 < 6.9 ^ 2 + 7.4 ^ 2 ∧ (6.9 : ℝ) ^ 2 + 7.4 ^ 2 < 10.2 ^ 2 ∧
    (5.9 : ℝ) < 60.7 / 10.2 ∧ (60.7 : ℝ) / 10.1 < 6.1 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> norm_num

/-! ## Experiment: the early-arrival time as an axiom with its error bar -/

/-- Early arrival measured in September 2011, ns. -/
axiom dt_sep2011 : ℝ
/-- 60.7 ± 10.1 ns (statistical and systematic in quadrature). -/
axiom dt_sep2011_bar : (pm 60.7 10.1).mem dt_sep2011

/-- Final OPERA result (July 2012, after the two faults were corrected), ns. -/
axiom dt_final : ℝ
/-- 6.5 ± 11.4 ns (7.4 stat. and 8.3 syst. combined in quadrature, `√(7.4² + 8.3²) < 11.4`). -/
axiom dt_final_bar : (pm 6.5 11.4).mem dt_final

theorem final_sigma : (7.4 : ℝ) ^ 2 + 8.3 ^ 2 < 11.4 ^ 2 := by norm_num

/-- Special relativity: neutrinos with E ≈ 17 GeV and m ≲ 1 eV fall behind light by
`L/c · m²c⁴/(2E²)` ≈ 4 × 10⁻¹⁵ ns — zero for this purpose. -/
def dt_theory : ℝ := 0

theorem lag_negligible : (2.44e-3 : ℝ) * (1 / 17e9) ^ 2 / 2 * 1e9 < 1e-14 := by norm_num

theorem final_within_error_bar : (pm 6.5 11.4).mem dt_theory := by
  unfold dt_theory
  constructor <;> norm_num [pm]

theorem sep2011_outside_error_bar : ¬ (pm 60.7 10.1).mem dt_theory := by
  unfold dt_theory
  intro h
  have := h.1
  norm_num [pm] at this

/-- The loose connector made the neutrinos look 73 ns early; removing it from the
September value leaves −12.3 ns, within two standard deviations (2 × 11.4 ns) of the final
result. (The second fault, a fast clock, pushed the other way.) -/
theorem cable_explains : (pm 6.5 22.8).mem (60.7 - 73) := by
  constructor <;> norm_num [pm]

/-! ## Geometry and delays -/

/-- The chord through the Earth dips `s = R − √(R² − (L/2)²)` below the surface;
`s ≈ L²/(8R) = 10.5` km. Here we check the approximation with R = 6371 km, L = 731.278 km. -/
theorem sagitta : (10.4 : ℝ) < 731.278 ^ 2 / (8 * 6371) ∧ 731.278 ^ 2 / (8 * 6371) < (10.5 : ℝ) := by
  constructor <;> norm_num

/-- Light in an 8.3 km fibre with group index 1.468 takes `n L / c` ≈ 40.6 µs. -/
theorem fibre_delay : 4.0e-5 < 1.468 * 8300 / c ∧ 1.468 * 8300 / c < 4.1e-5 := by
  unfold c
  constructor <;> norm_num

/-! ## SN 1987A
Neutrinos and light from 168 000 light-years away arrived within about 3 hours of each other,
so `|v − c|/c < 3 h / 168 000 yr ≈ 2 × 10⁻⁹` — some 12 000 times smaller than the OPERA claim. -/
theorem sn1987a_bound : (3 * 3600 : ℝ) / (168000 * 365.25 * 86400) < 2.1e-9 := by norm_num

theorem opera_vs_sn1987a : (2.48e-5 : ℝ) / 2.1e-9 > 11000 := by norm_num

/-! ## Cohen–Glashow
A neutrino faster than light by `δ = v² − 1 ≈ 2 (v − 1)` can emit an e⁺e⁻ pair above
`E_th = 2 mₑc² / √δ`. For `δ = 5 × 10⁻⁵`: `E_th ≈ 145` MeV, far below the 17 GeV of the beam. -/
theorem pair_threshold : (140 : ℝ) ^ 2 * 5e-5 < (2 * 0.511) ^ 2 ∧
    (2 * 0.511 : ℝ) ^ 2 < 150 ^ 2 * 5e-5 := by
  constructor <;> norm_num

end WikiPhysics.OPERA
