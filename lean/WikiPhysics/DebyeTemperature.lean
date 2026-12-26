import WikiPhysics.Basic

/-!
# Debye temperature (טמפרטורת דביי)

* **Experimental axiom.** Calorimetric Debye temperature of copper, `Θ_D = 343 ± 5 K`. The
  central value is the textbook (Kittel) figure, recalled from memory; low-temperature
  calorimetric values in the literature range over a few kelvin (about 342–347 K). The bar
  ±5 K is **ours**, not a published uncertainty.
* **Theory.** Debye cut-off `3 · V k_D³/(6π²) = 3N` gives `k_D³ = 6π² n` (`mode_count`);
  `ω_D³ = 18π² n/(1/v_L³ + 2/v_T³) = 6π² n v_D³` with `3/v_D³ = 1/v_L³ + 2/v_T³`
  (`omega_cube`); `Θ_D³ = (ħ v_D k_D / k_B)³ = 3 n h³ v_D³ / (4π k_B³)` (`theta_cube_identity`).
* **Copper.** Inputs (not axioms, treated as data): `v_L = 4760 m/s`, `v_T = 2325 m/s`
  (room-temperature polycrystalline values, from memory) and `n = 8.4912 × 10²⁸ m⁻³`.
  `Θ_D³ ∈ (39917000, 39918000) K³` (using `π` to six decimals), hence every positive `θ` with
  `θ³ = Θ_D³` lies in `(341.7, 341.8)` K (`theta_Cu_bounds`) and inside the calorimetric bar
  (`debye_within_error_bar`). This tests the continuum model with one sound-speed average; it
  is not independent of the elastic data used.
* **T³ law.** `9 · (4π⁴/15) = 12π⁴/5` (`T3_coefficient_identity`);
  `(12π⁴/5) R ∈ (1943.76, 1943.78) J/(mol K)`; copper at 10 K: `(0.04816, 0.04817)` J/(mol K);
  the Debye frequency `k_B θ/h ∈ (7.11, 7.13) THz` for `θ ∈ (341.7, 341.8)`.
* **Not checked.** The Debye integral itself (`∫ x³/(eˣ-1) = π⁴/15` is used, not proved), the
  values of the Debye function in the table, aluminium, lead and diamond, and the Lindemann rule.
-/

namespace WikiPhysics.DebyeTemperature
open WikiPhysics

noncomputable section

/-! ## Mode counting -/

theorem mode_count (V N k : ℝ) (hV : V ≠ 0) (h : 3 * (V * k ^ 3 / (6 * Real.pi ^ 2)) = 3 * N) :
    k ^ 3 = 6 * Real.pi ^ 2 * (N / V) := by
  have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'
  have h' : V * k ^ 3 / (6 * Real.pi ^ 2) = N := by linarith
  rw [← h']
  first | (field_simp; ring) | field_simp

theorem omega_cube (n S : ℝ) (hS : S ≠ 0) :
    18 * Real.pi ^ 2 * n / S = 6 * Real.pi ^ 2 * n * (3 / S) := by
  first | (field_simp; ring) | field_simp | ring

theorem theta_cube_identity (hP kb n v : ℝ) (hk : kb ≠ 0) :
    (hP / (2 * Real.pi) / kb) ^ 3 * (6 * Real.pi ^ 2 * n) * v ^ 3 =
      3 * n * hP ^ 3 * v ^ 3 / (4 * Real.pi * kb ^ 3) := by
  have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'
  first | (field_simp; ring) | field_simp

/-! ## Copper from its sound speeds -/

/-- `v_D³ = 3/(1/v_L³ + 2/v_T³)`, m³/s³. -/
def vD3 : ℝ := 3 / (1 / 4760 ^ 3 + 2 / 2325 ^ 3)
/-- Atom density of copper, m⁻³. -/
def nCu : ℝ := 8.4912e28
/-- `Θ_D³ · π`. -/
def Kc : ℝ := 3 * nCu * h ^ 3 * vD3 / (4 * kB ^ 3)

theorem Kc_bounds : (125404000 : ℝ) < Kc ∧ Kc < 125405400 := by
  unfold Kc nCu vD3 h kB
  constructor <;> norm_num

def Theta3 : ℝ := Kc / Real.pi

theorem Theta3_bounds : (39917000 : ℝ) < Theta3 ∧ Theta3 < 39918000 := by
  obtain ⟨k1, k2⟩ := Kc_bounds
  have p1 := Real.pi_gt_d6
  have p2 := Real.pi_lt_d6
  unfold Theta3
  constructor
  · rw [lt_div_iff₀ Real.pi_pos]; nlinarith
  · rw [div_lt_iff₀ Real.pi_pos]; nlinarith

theorem theta_Cu_bounds (θ : ℝ) (hθ : 0 < θ) (h3 : θ ^ 3 = Theta3) : 341.7 < θ ∧ θ < 341.8 := by
  obtain ⟨t1, t2⟩ := Theta3_bounds
  constructor
  · by_contra hc
    push_neg at hc
    have := pow_le_pow_left₀ hθ.le hc 3
    rw [h3] at this
    have : (341.7 : ℝ) ^ 3 < 39917000 := by norm_num
    linarith
  · by_contra hc
    push_neg at hc
    have := pow_le_pow_left₀ (by norm_num) hc 3
    rw [h3] at this
    have : (39918000 : ℝ) < 341.8 ^ 3 := by norm_num
    linarith

/-- Calorimetric Debye temperature of copper, K. -/
axiom Theta_Cu_meas : ℝ
/-- 343 K with **our** bar ±5 K. -/
axiom Theta_Cu_meas_bar : (pm 343 5).mem Theta_Cu_meas

theorem debye_within_error_bar (θ : ℝ) (hθ : 0 < θ) (h3 : θ ^ 3 = Theta3) : (pm 343 5).mem θ := by
  obtain ⟨a, b⟩ := theta_Cu_bounds θ hθ h3
  show (343 : ℝ) - 5 ≤ θ ∧ θ ≤ 343 + 5
  constructor <;> linarith

theorem debye_close (θ : ℝ) (hθ : 0 < θ) (h3 : θ ^ 3 = Theta3) : |θ - Theta_Cu_meas| ≤ 7 := by
  obtain ⟨a, b⟩ := theta_Cu_bounds θ hθ h3
  obtain ⟨m1, m2⟩ := Theta_Cu_meas_bar
  simp only [pm] at m1 m2
  rw [abs_le]; constructor <;> linarith

theorem debye_frequency (θ : ℝ) (h1 : 341.7 < θ) (h2 : θ < 341.8) :
    7.11e12 < kB * θ / h ∧ kB * θ / h < 7.13e12 := by
  unfold kB h
  constructor
  · rw [lt_div_iff₀ (by norm_num)]; nlinarith
  · rw [div_lt_iff₀ (by norm_num)]; nlinarith

/-! ## The T³ law -/

theorem T3_coefficient_identity : (9 : ℝ) * (4 * Real.pi ^ 4 / 15) = 12 * Real.pi ^ 4 / 5 := by ring

theorem R_bounds : (8.314462 : ℝ) < R ∧ R < 8.314463 := by
  unfold R kB NA; constructor <;> norm_num

theorem T3_coefficient : (1943.76 : ℝ) < 12 * Real.pi ^ 4 / 5 * R ∧ 12 * Real.pi ^ 4 / 5 * R < 1943.78 := by
  obtain ⟨r1, r2⟩ := R_bounds
  have p1 := Real.pi_gt_d6
  have p2 := Real.pi_lt_d6
  have q1 : (3.141592 : ℝ) ^ 4 ≤ Real.pi ^ 4 := pow_le_pow_left₀ (by norm_num) p1.le 4
  have q2 : Real.pi ^ 4 ≤ (3.141593 : ℝ) ^ 4 := pow_le_pow_left₀ Real.pi_pos.le p2.le 4
  have e1 : (97.4090 : ℝ) < 3.141592 ^ 4 := by norm_num
  have e2 : (3.141593 : ℝ) ^ 4 < 97.40914 := by norm_num
  have hR : 0 < R := by linarith
  constructor
  · have := mul_lt_mul'' (show (97.4090 : ℝ) < Real.pi ^ 4 by linarith) r1 (by norm_num) (by norm_num)
    nlinarith
  · have := mul_lt_mul'' (show Real.pi ^ 4 < (97.40914 : ℝ) by linarith) r2 (by positivity) hR.le
    nlinarith

theorem Cu_10K : (0.04816 : ℝ) < 12 * Real.pi ^ 4 / 5 * R * (10 / 343) ^ 3 ∧
    12 * Real.pi ^ 4 / 5 * R * (10 / 343) ^ 3 < 0.04817 := by
  obtain ⟨a, b⟩ := T3_coefficient
  constructor <;> nlinarith

end

end WikiPhysics.DebyeTemperature
