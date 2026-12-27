import WikiPhysics.Basic

/-!
# Charge density wave (גל צפיפות מטען)

* **Measured value (axiom; the bar is ours, value from memory).** In TTF-TCNQ, X-ray diffuse
  scattering shows the `2k_F` superlattice at `q ≈ 0.295 b*` along the chains. It is an axiom
  in the interval `[0.293, 0.297]` (in units of `b* = 2π/b`); the value is quoted from memory
  and the bar is **ours**.
* **Theory vs experiment.** For a spin-degenerate band with `ρ` electrons per molecule,
  `q = 2k_F = ρ b*/2`. With the charge transfer `ρ = 0.59`, `ttf_within_error_bar` proves
  `q = 0.295` lies in the bar. **Caveat:** the charge transfer `0.59` is itself inferred mainly
  from this same satellite position, so the check is one of consistency (the `2k_F` and `4k_F`
  satellites and the band picture agree), not an independent prediction.
* **Exact algebra.**
  - `wavelength_half_filling`: `k_F = π/(2a)` gives `λ = π/k_F = 2a` (period doubling).
  - `q_over_bstar`: `2k_F/(2π/a) = n/2` for `k_F = nπ/(2a)`.
  - `sliding_rate_lower`: `√(ε² − 1) > ε − 1/ε` for `ε > 1`, so the mean phase velocity
    of the overdamped model approaches free sliding at high fields.
  - `current_per_frequency`: `j = n e v` and `f = v/λ` give `j/f = n e λ`.
* **Numbers.** Mean-field gap `2Δ = 3.53 k_B T_P` for `T_P = 180 K` is between `54.7` and
  `54.8 meV`; NbSe₃ wavelengths `b/0.243` and `b/0.259` with `b = 0.3479 nm`; `√3` at `E = 2E_T`;
  `j ≈ 22.9 A/cm²` per MHz for an assumed condensed density `10²¹ cm⁻³` and `λ = 1.4317 nm`.
* **Not checked.** The Lindhard function, the Peierls energy balance, the pinning theories
  (Fukuyama–Lee–Rice, Bardeen) and the period integral `∫ dφ/(ε − sin φ) = 2π/√(ε² − 1)` are
  not formalised.
-/

namespace WikiPhysics.ChargeDensityWave
open WikiPhysics

noncomputable section

theorem wavelength_half_filling (a : ℝ) (ha : a ≠ 0) : Real.pi / (Real.pi / (2 * a)) = 2 * a := by
  have : Real.pi ≠ 0 := Real.pi_ne_zero
  field_simp

theorem q_over_bstar (n a : ℝ) (ha : a ≠ 0) :
    2 * (n * Real.pi / (2 * a)) / (2 * Real.pi / a) = n / 2 := by
  have : Real.pi ≠ 0 := Real.pi_ne_zero
  first | (field_simp; ring) | field_simp

/-- Satellite position in TTF-TCNQ, units of `b*`. -/
axiom q_TTF : ℝ
/-- Our bar around the quoted `0.295 b*`. -/
axiom q_TTF_bar : 0.293 ≤ q_TTF ∧ q_TTF ≤ 0.297

/-- Band picture with charge transfer `ρ = 0.59`. -/
def qTheory : ℝ := 0.59 / 2

theorem ttf_within_error_bar : 0.293 ≤ qTheory ∧ qTheory ≤ 0.297 := by
  unfold qTheory; constructor <;> norm_num

/-- The `4k_F` satellite is at twice the `2k_F` one. -/
theorem ttf_4kF : 2 * qTheory = 0.59 := by unfold qTheory; norm_num

/-- `2Δ = 3.53 k_B T_P` in eV for `T_P = 180 K` (K₀.₃MoO₃). -/
theorem meanfield_gap : 0.0547 < 3.53 * kB * 180 / e ∧ 3.53 * kB * 180 / e < 0.0548 := by
  unfold kB e; constructor <;> norm_num

/-- NbSe₃: `λ = b/q` with `b = 0.3479 nm`. -/
theorem nbse3_wavelengths :
    1.43 < (0.3479 : ℝ) / 0.243 ∧ (0.3479 : ℝ) / 0.243 < 1.44 ∧
    1.34 < (0.3479 : ℝ) / 0.259 ∧ (0.3479 : ℝ) / 0.259 < 1.35 := by
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩

/-- At `E = 2E_T`, `√(ε² − 1) = √3`. -/
theorem rate_at_twice_threshold : Real.sqrt ((2 : ℝ) ^ 2 - 1) = Real.sqrt 3 := by norm_num

theorem sliding_rate_lower (ε : ℝ) (h : 1 < ε) : ε - 1 / ε < Real.sqrt (ε ^ 2 - 1) := by
  have hε : 0 < ε := by linarith
  have hpos : 0 ≤ ε - 1 / ε := by
    rw [sub_nonneg, div_le_iff₀ hε]; nlinarith
  have hsq : (ε - 1 / ε) ^ 2 < ε ^ 2 - 1 := by
    have e1 : (ε - 1 / ε) ^ 2 = ε ^ 2 - 2 + 1 / ε ^ 2 := by field_simp; ring
    have e2 : 1 / ε ^ 2 < 1 := by
      rw [div_lt_one (by positivity)]; nlinarith
    rw [e1]; linarith
  have := Real.sqrt_lt_sqrt (sq_nonneg _) hsq
  rwa [Real.sqrt_sq hpos] at this

theorem sliding_rate_upper (ε : ℝ) (h : 1 < ε) : Real.sqrt (ε ^ 2 - 1) < ε := by
  have hε : 0 < ε := by linarith
  have := Real.sqrt_lt_sqrt (by nlinarith) (show ε ^ 2 - 1 < ε ^ 2 by linarith)
  rwa [Real.sqrt_sq hε.le] at this

theorem current_per_frequency (n q v lam : ℝ) (hl : lam ≠ 0) (hv : v ≠ 0) :
    (n * q * v) / (v / lam) = n * q * lam := by
  field_simp

/-- `n = 10²⁷ m⁻³`, `λ = 1.4317 nm`: `n e λ` in A/cm² per MHz (`× 10⁶ / 10⁴`). -/
theorem current_number :
    22.9 < 1e27 * e * 1.4317e-9 * 1e6 / 1e4 ∧ 1e27 * e * 1.4317e-9 * 1e6 / 1e4 < 23.0 := by
  unfold e; constructor <;> norm_num

end

end WikiPhysics.ChargeDensityWave
