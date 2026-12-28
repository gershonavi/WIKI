import WikiPhysics.Basic

/-!
# Bohr magneton — המגנטון של בוהר

* e and h are exact SI values. Units: e in 1e-19 C, h in 1e-34 J s, m_e in 1e-31 kg, so μ_B comes out in 1e-24 J/T.
* `me_codata`: axiom, CODATA 2022 electron mass with the published standard uncertainty.
* `muB_value`: μ_B = eh/(4π m_e) lies between 9.274008 and 9.274013. The tolerance of 5 in the last digit is OURS
  (it comes from using six digits of π); the published uncertainty of μ_B is 2.9e-9 in these units.
* `phipps_taylor`: axiom, 6050 erg/G per mole with the authors' own estimate of about 10 % total error.
  `bohr_within_error_bar`: N_A μ_B lies inside it.
* `kusch`: axiom, 1.001146 ± 0.000012 (published). `dirac_excluded`: exactly one magneton lies outside this bar.
-/

namespace WikiPhysics.BohrMagneton

noncomputable section

theorem loop_moment (e v r m : ℝ) (hr : r ≠ 0) (hm : m ≠ 0) :
    e * v / (2 * Real.pi * r) * (Real.pi * r ^ 2) = e / (2 * m) * (m * v * r) := by
  have hp : Real.pi ≠ 0 := Real.pi_ne_zero
  first | (field_simp; ring) | field_simp

axiom me : ℝ
axiom me_codata : |me - 9.1093837139| ≤ 0.0000000028

def muB : ℝ := 100 * (1.602176634 * 6.62607015) / (4 * (Real.pi * me))

theorem me_bounds : (9.1093837111 : ℝ) ≤ me ∧ me ≤ (9.1093837167 : ℝ) := by
  have h := abs_le.mp me_codata
  constructor <;> linarith [h.1, h.2]

theorem muB_value : (9.274008 : ℝ) < muB ∧ muB < (9.274013 : ℝ) := by
  obtain ⟨h1, h2⟩ := me_bounds
  have hm : 0 < me := by linarith
  have hp : 0 < Real.pi * me := mul_pos Real.pi_pos hm
  have hu : Real.pi * me < 3.141593 * 9.1093837167 :=
    mul_lt_mul Real.pi_lt_d6 h2 hm (by norm_num)
  have hl : 3.141592 * 9.1093837111 < Real.pi * me :=
    mul_lt_mul Real.pi_gt_d6 h1 (by norm_num) Real.pi_pos.le
  unfold muB
  constructor
  · rw [lt_div_iff₀ (by linarith)]
    norm_num at hu ⊢
    linarith
  · rw [div_lt_iff₀ (by linarith)]
    norm_num at hl ⊢
    linarith

axiom molarMoment : ℝ
axiom phipps_taylor : |molarMoment - 6050| ≤ 605

/-- N_A μ_B in erg/G per mole: 6.02214076e23 · 1e-21 = 602.214076 -/
theorem bohr_within_error_bar : |602.214076 * muB - 6050| ≤ 605 := by
  obtain ⟨h1, h2⟩ := muB_value
  rw [abs_le]; constructor <;> linarith

axiom electronMoment : ℝ
axiom kusch : |electronMoment - 1.001146| ≤ 0.000012

theorem dirac_excluded : electronMoment ≠ 1 := by
  intro h
  have hk := abs_le.mp kusch
  rw [h] at hk
  have := hk.1
  norm_num at this

theorem units : |(9.27401 / 1.602177 : ℝ) - 5.78838| < 0.0001 ∧ |(9.27401 / 6.62607 : ℝ) - 1.39962| < 0.0001 ∧
    |(9.27401 / 13.80649 : ℝ) - 0.671714| < 0.00001 := by
  refine ⟨?_, ?_, ?_⟩ <;> rw [abs_lt] <;> constructor <;> norm_num

theorem spin_resonance : |(2.0023 * 13.996 * 0.35 : ℝ) - 9.81| < 0.01 := by rw [abs_lt]; constructor <;> norm_num

theorem iron : |(1.7e6 / (8.55e28 * 9.274e-24) : ℝ) - 2.14| < 0.01 := by rw [abs_lt]; constructor <;> norm_num

theorem mean_moment (x : ℝ) :
    (Real.exp x - Real.exp (-x)) / (Real.exp x + Real.exp (-x)) = Real.tanh x := by
  rw [Real.tanh_eq_sinh_div_cosh, Real.sinh_eq, Real.cosh_eq]
  have h : Real.exp x + Real.exp (-x) ≠ 0 := by positivity
  first | (field_simp; ring) | field_simp

def landeG (J S L : ℝ) : ℝ := 1 + (J * (J + 1) + S * (S + 1) - L * (L + 1)) / (2 * (J * (J + 1)))

theorem lande_sodium : landeG (1 / 2) (1 / 2) 0 = 2 ∧ landeG (1 / 2) (1 / 2) 1 = 2 / 3 ∧
    landeG (3 / 2) (1 / 2) 1 = 4 / 3 := by
  unfold landeG; refine ⟨?_, ?_, ?_⟩ <;> norm_num

theorem atomic_field : |(13.6 / 5.788e-5 : ℝ) - 2.35e5| < 1e3 := by rw [abs_lt]; constructor <;> norm_num

theorem stern_gerlach : |(9.27e-21 * 0.035 ^ 2 / (6 * 1.38e-23 * 1300) : ℝ) - 1.05e-4| < 0.02e-4 := by
  rw [abs_lt]; constructor <;> norm_num

end

end WikiPhysics.BohrMagneton
