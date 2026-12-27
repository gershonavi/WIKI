import Mathlib

/-!
# Asymptotic safety — בטיחות אסימפטוטית

* `fixed_points`: β(g) = 2g(1 − g/g*) vanishes exactly at 0 and g*.
* `flow_solution`: with x = G₀k², g(x) = x/(1 + x/g*) satisfies k·dg/dk = 2x·g′(x) = β(g).
* `planck_values`: g = 0.414 at the Planck scale and 0.702 at ten times it, for g* = 0.707.
* `litim_sannino_gauge`, `litim_sannino_yukawa`: (26/57)ε and (4/19)ε solve the leading-order equations.
* `predictive_direction`: the worked 2×2 example, eigenvalue −2 along (1, −1/5).
* `tev_coupling`: (1 TeV/M_P)² ≈ 6.7e-33; `spectral_dimension`: 2·4/(2+2) = 2.

One experimental axiom: m_H = 125.20 ± 0.11 GeV (Particle Data Group 2024, published bar).
`higgs_prediction_within_bar` compares it with Shaposhnikov–Wetterich's "about 126 GeV with only a few GeV
uncertainty"; the number 3 GeV for "a few" is OURS. The existence of a fixed point for full quantum gravity
is not proved here or anywhere; the fixed-point values in the table are quoted, not checked.
-/

namespace WikiPhysics.AsymptoticSafety

noncomputable section

def beta (gs g : ℝ) : ℝ := 2 * g * (1 - g / gs)

theorem fixed_points (gs g : ℝ) (h : gs ≠ 0) : beta gs g = 0 ↔ g = 0 ∨ g = gs := by
  unfold beta
  constructor
  · intro e
    rcases mul_eq_zero.mp e with e1 | e1
    · left; linarith
    · right
      have : g / gs = 1 := by linarith
      rwa [div_eq_one_iff_eq h] at this
  · rintro (e | e)
    · rw [e]; ring
    · rw [e, div_self h]; ring

def g (gs x : ℝ) : ℝ := x / (1 + x / gs)

theorem flow_solution (gs x : ℝ) (h : 0 < gs) (hx : 0 ≤ x) :
    HasDerivAt (g gs) (1 / (1 + x / gs) ^ 2) x ∧
      2 * x * (1 / (1 + x / gs) ^ 2) = beta gs (g gs x) := by
  have hd : (0 : ℝ) < 1 + x / gs := by positivity
  constructor
  · have h1 : HasDerivAt (fun y : ℝ => y) 1 x := hasDerivAt_id' x
    have h2 : HasDerivAt (fun y : ℝ => 1 + y / gs) (1 / gs) x := by
      simpa using (h1.div_const gs).const_add 1
    have h3 := h1.div h2 hd.ne'
    have e : (1 * (1 + x / gs) - x * (1 / gs)) / (1 + x / gs) ^ 2 = 1 / (1 + x / gs) ^ 2 := by
      congr 1; ring
    rw [e] at h3
    exact h3
  · unfold beta g
    have hg := h.ne'
    have hs : gs + x ≠ 0 := by positivity
    have e1 : 1 + x / gs = (gs + x) / gs := by rw [add_div, div_self hg]
    rw [e1]
    first | (field_simp; ring) | field_simp

theorem planck_values :
    (0.414 : ℝ) < g 0.707 1 ∧ g 0.707 1 < 0.415 ∧ (0.702 : ℝ) < g 0.707 100 ∧ g 0.707 100 < 0.703 := by
  unfold g; refine ⟨?_, ?_, ?_, ?_⟩ <;> norm_num

theorem litim_sannino_gauge (e : ℝ) :
    4 / 3 * e + 25 * (26 / 57 * e) - 121 / 2 * (4 / 19 * e) = 0 := by ring

theorem litim_sannino_yukawa (e : ℝ) : 13 * (4 / 19 * e) - 6 * (26 / 57 * e) = 0 := by ring

theorem predictive_direction :
    (!![-2, 0; 1, 3] : Matrix (Fin 2) (Fin 2) ℚ).mulVec ![1, -1 / 5] = ![-2 * 1, -2 * (-1 / 5)] := by
  ext i
  fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two] <;> norm_num

theorem tev_coupling :
    (6.7e-33 : ℝ) < (1e3 / 1.22e19) ^ 2 ∧ ((1e3 : ℝ) / 1.22e19) ^ 2 < 6.8e-33 := by
  constructor <;> norm_num

theorem spectral_dimension : (2 * 4 : ℝ) / (2 + 0) = 4 ∧ (2 * 4 : ℝ) / (2 + 2) = 2 := by
  constructor <;> norm_num

/-- measured Higgs boson mass in GeV -/
axiom mH : ℝ
/-- PDG 2024: 125.20 ± 0.11 GeV -/
axiom mH_bar : |mH - 125.20| ≤ 0.11

theorem higgs_prediction_within_bar : |mH - 126| ≤ 3 := by
  have h := abs_le.mp mH_bar
  rw [abs_le]; constructor <;> linarith [h.1, h.2]

/-- the upper end of the interval for the opposite sign of the anomalous dimension is excluded -/
theorem mass_174_excluded : mH ≠ 174 := by
  intro e
  have h := abs_le.mp mH_bar
  rw [e] at h
  linarith [h.2]

end

end WikiPhysics.AsymptoticSafety
