import WikiPhysics.Basic

/-!
# מילון מונחים בפיזיקה (Glossary of physics): the numbers in the entries

Each theorem checks one number quoted in a glossary entry.
-/

namespace WikiPhysics.Glossary
open WikiPhysics

/-! ## Harmonic mean (entry "ממוצע הרמוני")
Half the way at 60 km/h and half at 40 km/h: the average speed is the harmonic mean,
`2 / (1/60 + 1/40) = 48` km/h, not the arithmetic mean 50. -/
theorem harmonic_mean_trip : (2 : ℝ) / (1 / 60 + 1 / 40) = 48 := by norm_num

/-- Derivation: the distance is `2d`, the time is `d/60 + d/40`, and `d` cancels. -/
theorem harmonic_mean_trip_any_d (d : ℝ) (hd : 0 < d) :
    2 * d / (d / 60 + d / 40) = 48 := by
  rw [div_eq_iff (ne_of_gt (by linarith))]
  ring

/-! ## Rydberg formula (entry "נוסחת רידברג")
Balmer H-α line: transition `n = 3 → 2`, so `1/λ = R_H (1/4 − 1/9) = 5 R_H / 36`.
`R_H = R_∞ / (1 + m_e/m_p) = 1.09677583 × 10⁷ m⁻¹` (reduced-mass correction). -/

/-- Rydberg constant for hydrogen (reduced mass), 1/m. -/
def R_H : ℝ := 1.09677583e7

/-- Theory: `λ = 36 / (5 R_H)`. -/
noncomputable def lam_Halpha_theory : ℝ := 36 / (5 * R_H)

/-- Derivation of `1/4 − 1/9 = 5/36`. -/
theorem balmer_factor : (1 : ℝ) / 2 ^ 2 - 1 / 3 ^ 2 = 5 / 36 := by norm_num

/-- Measured H-α wavelength in vacuum, m. -/
axiom lam_Halpha : ℝ
/-- Measured: 656.46 ± 0.02 nm in vacuum (the fine-structure components lie within). -/
axiom lam_Halpha_bar : (pm 656.46e-9 0.02e-9).mem lam_Halpha

theorem Halpha_within_error_bar : (pm 656.46e-9 0.02e-9).mem lam_Halpha_theory := by
  unfold lam_Halpha_theory R_H
  constructor <;> norm_num [pm]

/-! ## Specific activity (entry "פעילות סגולית")
`a = ln 2 · N_A / (T½ · M)`. For radium-226, `T½ = 1600 ± 7` years and `M = 226.025` g/mol:
one gram has an activity between 3.6 × 10¹⁰ and 3.7 × 10¹⁰ Bq — the origin of the curie
(3.7 × 10¹⁰ Bq). -/

/-- Julian year, s. -/
def yr : ℝ := 3.15576e7
/-- Molar mass of radium-226, g/mol. -/
def M_Ra : ℝ := 226.025

/-- Measured half-life of radium-226, years. -/
axiom T_Ra : ℝ
/-- Measured: 1600 ± 7 years. -/
axiom T_Ra_bar : (pm 1600 7).mem T_Ra

/-- Activity of one gram of radium-226, Bq. -/
noncomputable def a_Ra : ℝ := Real.log 2 * NA / (T_Ra * yr * M_Ra)

theorem curie_from_radium : 3.6e10 < a_Ra ∧ a_Ra < 3.7e10 := by
  obtain ⟨h1, h2⟩ := T_Ra_bar
  have h1' : (1593 : ℝ) ≤ T_Ra := by
    have := h1; simp only [pm] at this; linarith
  have h2' : T_Ra ≤ (1607 : ℝ) := by
    have := h2; simp only [pm] at this; linarith
  have l1 := Real.log_two_gt_d9
  have l2 := Real.log_two_lt_d9
  have hT : 0 < T_Ra * yr * M_Ra := by
    unfold yr M_Ra
    have : (0 : ℝ) < T_Ra := by linarith
    positivity
  unfold a_Ra
  constructor
  · rw [lt_div_iff₀ hT]
    unfold yr M_Ra NA
    nlinarith
  · rw [div_lt_iff₀ hT]
    unfold yr M_Ra NA
    nlinarith

/-! ## Speed of sound (entry "מהירות הקול")
Ideal gas: `c_s = √(γ R T / M)`. Dry air: `γ = 1.4`, `M = 0.028965` kg/mol, `T = 293.15` K. -/

/-- Theory: speed of sound in dry air at 20 °C, m/s. -/
noncomputable def c_air : ℝ := Real.sqrt (1.4 * R * 293.15 / 0.028965)

/-- Measured speed of sound in dry air at 20 °C, m/s. -/
axiom c_air_meas : ℝ
/-- Measured: 343.2 ± 0.5 m/s. -/
axiom c_air_meas_bar : (pm 343.2 0.5).mem c_air_meas

theorem sound_within_error_bar : (pm 343.2 0.5).mem c_air := by
  unfold c_air R kB NA
  constructor
  · show (343.2 : ℝ) - 0.5 ≤ _
    apply le_of_lt
    rw [Real.lt_sqrt (by norm_num)]
    norm_num
  · show _ ≤ (343.2 : ℝ) + 0.5
    apply le_of_lt
    rw [Real.sqrt_lt' (by norm_num)]
    norm_num

/-! ## Siphon (entry "גישתא")
A water siphon cannot lift water higher than `p_atm / (ρ g)`, about 10.3 m. -/
theorem siphon_limit : (10.3 : ℝ) < 101325 / (1000 * 9.80665) ∧
    101325 / (1000 * 9.80665) < (10.4 : ℝ) := by
  constructor <;> norm_num

/-! ## Shear modulus (entry "מודול גזירה")
Isotropic solid: `G = E / (2 (1 + ν))`. Steel, `E = 200` GPa and `ν = 0.29`: `G ≈ 77.5` GPa. -/
theorem steel_shear_modulus : (75 : ℝ) < 200 / (2 * (1 + 0.29)) ∧ (200 : ℝ) / (2 * (1 + 0.29)) < 80 := by
  constructor <;> norm_num

/-! ## Mechanical advantage (entries "מנוף", "גלגלת")
Lever balance `F₁ d₁ = F₂ d₂`; with `n` strands holding the load, `F = W / n` and the rope
moves `n` times as far, so the work is the same. -/
theorem lever_balance (F₂ d₁ d₂ : ℝ) (h : d₁ ≠ 0) : (F₂ * d₂ / d₁) * d₁ = F₂ * d₂ := by
  field_simp

theorem pulley_work (W x : ℝ) (n : ℝ) (hn : n ≠ 0) : (W / n) * (n * x) = W * x := by
  field_simp

end WikiPhysics.Glossary
