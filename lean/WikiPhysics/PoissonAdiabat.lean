import WikiPhysics.Basic

/-!
# Poisson's adiabat `pV^γ = const` (משוואת פואסון בתרמודינמיקה)

* **Experimental axiom.** Speed of sound in dry air at 0 °C: `331.3 ± 0.5 m/s`. The value is the
  commonly quoted one (recalled from memory); the bar is **ours**, not a published uncertainty.
  `sound_within_error_bar` proves that `√(γRT/M)` with `γ = 7/5`, `M = 28.964 g/mol` lies in the
  bar; `newton_excluded` proves that the isothermal value (`γ = 1`, below 281 m/s) does not.
* **Derivation checks.**
  * `adiabat_differential`: from `C_V dT = -p dV` and `p dV + V dp = R dT` follows
    `(C_V + R) p dV + C_V V dp = 0`, i.e. `γ dV/V + dp/p = 0`.
  * `reech_ratio`: slope of the adiabat over slope of the isotherm is `γ`.
  * `work_adiabat`: `(R T₁ - R T₂)/(γ - 1) = C_V (T₁ - T₂)` with `C_V = R/(γ-1)`;
    `exponent_identity`: `(γ - 1)/γ = R/C_p`.
* **Worked numbers.** Real powers are avoided: a positive `x` with `x⁵ = 18²` is
  `18^0.4`, and it lies in `(3.177, 3.178)`; hence the diesel `T₂ = 300 x ∈ (953.1, 953.4)` K,
  `p₂ = 18 x ∈ (57.18, 57.21)` bar with `(18x)⁵ = 18⁷`, and the compression work
  `(5/2) R (T₂ - T₁) ∈ (13574, 13583)` J/mol. A positive `s` with `s⁷ = 0.7²` (`0.7^(2/7)`)
  lies in `(0.9031, 0.9032)`, so the parcel at 700 hPa is at `(264.74, 264.78)` K;
  `3^(2/7) ∈ (1.3687, 1.3689)` gives the pump `T₂ ∈ (401.2, 401.3)` K.
  Lapse rate `g/c_p ∈ (9.757, 9.759)` K/km; Clément–Desormes `15/10.7 ∈ (1.401, 1.402)`;
  height of an adiabatic atmosphere `T₀ c_p/g ∈ (30000, 30100)` m.
* **Not checked.** The integration step `γ ln V + ln p = const` itself, the effective-exponent
  (1.35) diesel numbers, the exact logarithmic Clément–Desormes formula (1.405), and the
  standard-atmosphere profile.
-/

namespace WikiPhysics.PoissonAdiabat
open WikiPhysics

noncomputable section

/-! ## Derivation -/

theorem adiabat_differential (Cv Rg p V dT dV dp : ℝ) (h1 : Cv * dT = -(p * dV))
    (h2 : p * dV + V * dp = Rg * dT) : (Cv + Rg) * p * dV + Cv * V * dp = 0 := by
  linear_combination Rg * h1 + Cv * h2

theorem reech_ratio (γ p V : ℝ) (hp : p ≠ 0) (hV : V ≠ 0) :
    (-(γ * p / V)) / (-(p / V)) = γ := by
  first | (field_simp; ring) | field_simp

theorem work_adiabat (Rg γ T1 T2 : ℝ) :
    (Rg * T1 - Rg * T2) / (γ - 1) = Rg / (γ - 1) * (T1 - T2) := by ring

theorem exponent_identity (Cv Rg : ℝ) (hCv : Cv ≠ 0) (hCp : Cv + Rg ≠ 0) :
    ((Cv + Rg) / Cv - 1) / ((Cv + Rg) / Cv) = Rg / (Cv + Rg) := by
  first | (field_simp; ring) | field_simp

/-! ## Diesel compression, r = 18, γ = 7/5 -/

theorem root_18_04 (x : ℝ) (hx : 0 < x) (h : x ^ 5 = 324) : 3.177 < x ∧ x < 3.178 := by
  constructor
  · by_contra hc
    push_neg at hc
    have := pow_le_pow_left₀ hx.le hc 5
    rw [h] at this; norm_num at this
  · by_contra hc
    push_neg at hc
    have := pow_le_pow_left₀ (by norm_num) hc 5
    rw [h] at this; norm_num at this

theorem diesel_T2 (x : ℝ) (hx : 0 < x) (h : x ^ 5 = 324) : 953.1 < 300 * x ∧ 300 * x < 953.4 := by
  obtain ⟨a, b⟩ := root_18_04 x hx h
  constructor <;> linarith

theorem diesel_p2 (x : ℝ) (hx : 0 < x) (h : x ^ 5 = 324) :
    57.18 < 18 * x ∧ 18 * x < 57.21 ∧ (18 * x) ^ 5 = 18 ^ 7 := by
  obtain ⟨a, b⟩ := root_18_04 x hx h
  refine ⟨by linarith, by linarith, ?_⟩
  rw [mul_pow, h]; norm_num

theorem R_bounds : (8.3144 : ℝ) < R ∧ R < 8.3145 := by
  unfold R kB NA; constructor <;> norm_num

theorem diesel_work (x : ℝ) (hx : 0 < x) (h : x ^ 5 = 324) :
    13574 < 5 / 2 * R * (300 * x - 300) ∧ 5 / 2 * R * (300 * x - 300) < 13583 := by
  obtain ⟨a, b⟩ := root_18_04 x hx h
  obtain ⟨r1, r2⟩ := R_bounds
  have e : 5 / 2 * R * (300 * x - 300) = 750 * (R * (x - 1)) := by ring
  rw [e]
  have lo := mul_lt_mul'' r1 (show (2.177 : ℝ) < x - 1 by linarith) (by norm_num) (by norm_num)
  have hi := mul_lt_mul'' r2 (show x - 1 < (2.178 : ℝ) by linarith) (by linarith) (by linarith)
  constructor <;> nlinarith

/-! ## Atmosphere -/

theorem lapse_rate : (9.757 : ℝ) < 9.80665 / 1005 * 1000 ∧ (9.80665 / 1005 * 1000 : ℝ) < 9.759 := by
  constructor <;> norm_num

theorem root_07 (s : ℝ) (hs : 0 < s) (h : s ^ 7 = 0.49) : 0.9031 < s ∧ s < 0.9032 := by
  constructor
  · by_contra hc
    push_neg at hc
    have := pow_le_pow_left₀ hs.le hc 7
    rw [h] at this; norm_num at this
  · by_contra hc
    push_neg at hc
    have := pow_le_pow_left₀ (by norm_num) hc 7
    rw [h] at this; norm_num at this

theorem parcel_700 (s : ℝ) (hs : 0 < s) (h : s ^ 7 = 0.49) :
    264.74 < 293.15 * s ∧ 293.15 * s < 264.78 := by
  obtain ⟨a, b⟩ := root_07 s hs h
  constructor <;> linarith

/-- Potential temperature is conserved: `T (1000/p)^(2/7) = 293.15 s / s`. -/
theorem potential_temperature (s : ℝ) (hs : s ≠ 0) : 293.15 * s * (1 / s) = 293.15 := by
  first | (field_simp; ring) | field_simp

theorem adiabatic_atmosphere_top :
    (30000 : ℝ) < 293.15 * 1005 / 9.80665 ∧ (293.15 * 1005 / 9.80665 : ℝ) < 30100 := by
  constructor
  · rw [lt_div_iff₀ (by norm_num)]; norm_num
  · rw [div_lt_iff₀ (by norm_num)]; norm_num

/-! ## Bicycle pump, 1 bar → 3 bar -/

theorem root_3 (s : ℝ) (hs : 0 < s) (h : s ^ 7 = 9) : 1.3687 < s ∧ s < 1.3689 := by
  constructor
  · by_contra hc
    push_neg at hc
    have := pow_le_pow_left₀ hs.le hc 7
    rw [h] at this; norm_num at this
  · by_contra hc
    push_neg at hc
    have := pow_le_pow_left₀ (by norm_num) hc 7
    rw [h] at this; norm_num at this

theorem pump_T2 (s : ℝ) (hs : 0 < s) (h : s ^ 7 = 9) : 401.2 < 293.15 * s ∧ 293.15 * s < 401.3 := by
  obtain ⟨a, b⟩ := root_3 s hs h
  constructor <;> linarith

/-! ## Clément–Desormes -/

theorem clement_desormes : (1.401 : ℝ) < 15 / (15 - 4.3) ∧ (15 / (15 - 4.3) : ℝ) < 1.402 := by
  constructor
  · rw [lt_div_iff₀ (by norm_num)]; norm_num
  · rw [div_lt_iff₀ (by norm_num)]; norm_num

/-! ## Speed of sound in air -/

def vsq (g : ℝ) : ℝ := g * R * 273.15 / 0.028964

theorem vsq_75 : (109700 : ℝ) < vsq (7 / 5) ∧ vsq (7 / 5) < 109820 := by
  unfold vsq R kB NA
  constructor
  · rw [lt_div_iff₀ (by norm_num)]; norm_num
  · rw [div_lt_iff₀ (by norm_num)]; norm_num

theorem vsq_1 : vsq 1 < 78900 := by
  unfold vsq R kB NA
  rw [div_lt_iff₀ (by norm_num)]; norm_num

theorem v_bounds : (331.2 : ℝ) < Real.sqrt (vsq (7 / 5)) ∧ Real.sqrt (vsq (7 / 5)) < 331.4 := by
  obtain ⟨a, b⟩ := vsq_75
  constructor
  · exact Real.lt_sqrt_of_sq_lt (by nlinarith)
  · rw [Real.sqrt_lt' (by norm_num)]; nlinarith

/-- Speed of sound in dry air at 0 °C, m/s. -/
axiom v_air : ℝ
/-- 331.3 m/s with **our** bar ±0.5 m/s. -/
axiom v_air_bar : (pm 331.3 0.5).mem v_air

theorem sound_within_error_bar : (pm 331.3 0.5).mem (Real.sqrt (vsq (7 / 5))) := by
  obtain ⟨a, b⟩ := v_bounds
  show (331.3 : ℝ) - 0.5 ≤ Real.sqrt (vsq (7 / 5)) ∧ Real.sqrt (vsq (7 / 5)) ≤ 331.3 + 0.5
  constructor <;> linarith

theorem newton_excluded : Real.sqrt (vsq 1) < v_air := by
  have a := vsq_1
  obtain ⟨m1, m2⟩ := v_air_bar
  have : Real.sqrt (vsq 1) < 281 := by
    rw [Real.sqrt_lt' (by norm_num)]; nlinarith
  simp only [pm] at m1
  linarith

end

end WikiPhysics.PoissonAdiabat
