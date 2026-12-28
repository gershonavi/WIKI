import WikiPhysics.Basic

/-!
# Optical theorem (המשפט האופטי)

Exact statements:
* `partial_wave`: for a partial wave `η e^{2iδ}` (written with c = cos 2δ, s = sin 2δ) scattering plus absorption equals
  `2 (1 - η c)`, the imaginary part up to the common factor;
* `black_disc`: η = 0 gives equal absorption and scattering, so the total is twice the absorption;
* `luminosity_free`: the luminosity drops out of the formula for the total cross section;
* `rayleigh`: worked numbers for air.

Experiment (axioms with published bars, TOTEM, 13 TeV, arXiv:1712.06153, mb):
* `s_tot` = 110.6 ± 3.4, `s_el` = 31.0 ± 1.7.
* `recomputed_within_error_bar`: both data sets give a value in the bar; `elastic_within_error_bar`: the slope 20.36 GeV⁻²
  gives an elastic cross section in the bar; `not_black_outside_error_bar`: elastic / total is below 1/2.
The derivation with the screen integral is not formalised. Refractive index and density of air are from memory.
-/

namespace WikiPhysics.OpticalTheorem

noncomputable section

theorem partial_wave (η c s : ℝ) (h : c ^ 2 + s ^ 2 = 1) :
    ((η * c - 1) ^ 2 + (η * s) ^ 2) + (1 - η ^ 2) = 2 * (1 - η * c) := by
  linear_combination η ^ 2 * h

theorem black_disc (c s : ℝ) (h : c ^ 2 + s ^ 2 = 1) :
    ((0 * c - 1) ^ 2 + (0 * s) ^ 2 : ℝ) = 1 - 0 ^ 2 := by ring

/-- `a = dσ/dt(0) = K s²`, events `D = L a`, `N = L s`: then `D/(N K) = s` -/
theorem luminosity_free (L K s : ℝ) (hL : L ≠ 0) (hK : K ≠ 0) (hs : s ≠ 0) :
    (L * (K * s ^ 2)) / (L * s * K) = s := by
  field_simp

/-- `16 π (ħc)²` in mb GeV², with (ħc)² = 0.3893794 -/
def C : ℝ := 16 * Real.pi * 0.3893794

theorem C_bounds : (19.57 : ℝ) < C ∧ C < (19.58 : ℝ) := by
  have p1 := Real.pi_gt_d4
  have p2 := Real.pi_lt_d4
  unfold C
  constructor <;> nlinarith

axiom s_tot : ℝ
axiom s_tot_bar : (pm 110.6 3.4).mem s_tot
axiom s_el : ℝ
axiom s_el_bar : (pm 31.0 1.7).mem s_el

def set1 : ℝ := C / 1.01 * (8.674e6 / (4.273e5 + 1.097e6))
def set2 : ℝ := C / 1.01 * (1.356e7 / (6.660e5 + 1.708e6))

theorem recomputed_within_error_bar : (pm 110.6 3.4).mem set1 ∧ (pm 110.6 3.4).mem set2 := by
  obtain ⟨h1, h2⟩ := C_bounds
  have e1 : set1 = C * (8.674e6 / (4.273e5 + 1.097e6) / 1.01) := by unfold set1; ring
  have e2 : set2 = C * (1.356e7 / (6.660e5 + 1.708e6) / 1.01) := by unfold set2; ring
  have a1 : (5.63 : ℝ) < 8.674e6 / (4.273e5 + 1.097e6) / 1.01 := by norm_num
  have a2 : (8.674e6 / (4.273e5 + 1.097e6) / 1.01 : ℝ) < 5.64 := by norm_num
  have b1 : (5.65 : ℝ) < 1.356e7 / (6.660e5 + 1.708e6) / 1.01 := by norm_num
  have b2 : (1.356e7 / (6.660e5 + 1.708e6) / 1.01 : ℝ) < 5.66 := by norm_num
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · show (110.6 - 3.4 : ℝ) ≤ set1
    rw [e1]; nlinarith
  · show set1 ≤ (110.6 + 3.4 : ℝ)
    rw [e1]; nlinarith
  · show (110.6 - 3.4 : ℝ) ≤ set2
    rw [e2]; nlinarith
  · show set2 ≤ (110.6 + 3.4 : ℝ)
    rw [e2]; nlinarith

/-- `σ_el = (1+ρ²) σ_tot² / (C B)` -/
def el : ℝ := 1.01 * 110.6 ^ 2 / (C * 20.36)

theorem elastic_within_error_bar : (pm 31.0 1.7).mem el := by
  obtain ⟨h1, h2⟩ := C_bounds
  have hC : (0 : ℝ) < C * 20.36 := by linarith
  constructor
  · show (31.0 - 1.7 : ℝ) ≤ el
    unfold el
    rw [le_div_iff₀ hC]; norm_num; linarith
  · show el ≤ (31.0 + 1.7 : ℝ)
    unfold el
    rw [div_le_iff₀ hC]; norm_num; linarith

theorem not_black_outside_error_bar : 2 * s_el < s_tot := by
  have h1 : s_el ≤ (31.0 + 1.7 : ℝ) := s_el_bar.2
  have h2 : (110.6 - 3.4 : ℝ) ≤ s_tot := s_tot_bar.1
  norm_num at h1 h2
  linarith

/-- forward amplitude of an air molecule (m) for k = 1.1424e7, n - 1 = 2.8e-4, N = 2.55e25, with π between 3.14 and 3.15 -/
theorem rayleigh : (2.2e-16 : ℝ) < (1.1424e7) ^ 2 * 2.8e-4 / (2 * 3.15 * 2.55e25) ∧
    ((1.1424e7) ^ 2 * 2.8e-4 / (2 * 3.14 * 2.55e25) : ℝ) < 2.3e-16 := by norm_num

end

end WikiPhysics.OpticalTheorem
