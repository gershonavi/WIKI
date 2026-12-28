import WikiPhysics.Basic

/-!
# Zeeman effect — אפקט זימן

* `classical_quadratic`: ω² − (eB/m)ω − ω₀² = 0 is solved by ω = a + r with a = eB/2m, r² = ω₀² + a².
* `unit_shift`: e/(4π m) = 13.996 GHz/T, from the exact e and the CODATA axiom for m_e.
* `lande`: g(S₁/₂) = 2, g(P₁/₂) = 2/3, g(P₃/₂) = 4/3; `d1_lines`, `d2_lines`: the shifts of the sodium lines.
* `lande_projection`: S·J = (J² + S² − L²)/2 from L = J − S (in one dimension of the dot product algebra).
* `block_eigen`: the 2×2 block has the characteristic polynomial used in the article; `block_values`: b = A.
* `cadmium_shift`, `sun_shift`, `clock_shift`, `slower_field`.

**Experimental axioms (published bars):** g_J(Cs 6P₃/₂) = 1.33408749 ± 0.00000052 (arXiv:2208.00077) and the older 1.33400 ± 0.00030 (Abele et al. 1975,
as quoted there). `lande_within_error_bar`: the LS value is inside the old bar. `lande_outside_error_bar`: it is outside the new bar, by 1.6·10⁻⁵.

**From memory:** the iron line g = 2.5, the fine structure of sodium and hydrogen.
-/

namespace WikiPhysics.ZeemanEffectBasics

noncomputable section

axiom gCsNew : ℝ
axiom gCsNew_bar : (pm 1.33408749 0.00000052).mem gCsNew
axiom gCsOld : ℝ
axiom gCsOld_bar : (pm 1.33400 0.00030).mem gCsOld

theorem classical_quadratic (a r w0 : ℝ) (hr : r ^ 2 = w0 ^ 2 + a ^ 2) : (a + r) ^ 2 - 2 * a * (a + r) - w0 ^ 2 = 0 := by
  linear_combination hr

/-- e/(4π m_e) in GHz per tesla -/
theorem unit_shift : (13.99 : ℝ) < e / (4 * Real.pi * m_e) / 1e9 ∧ e / (4 * Real.pi * m_e) / 1e9 < 14.00 := by
  obtain ⟨h1, h2⟩ := m_e_bar
  have hm := m_e_pos
  have p1 := Real.pi_gt_d4
  have p2 := Real.pi_lt_d4
  have hp : 0 < 4 * Real.pi * m_e := by positivity
  have lo : (4 * 3.1415 * 9.1093837111e-31 : ℝ) ≤ 4 * Real.pi * m_e := by
    have : (3.1415 : ℝ) * 9.1093837111e-31 ≤ Real.pi * m_e := mul_le_mul p1.le h1 (by norm_num) (by positivity)
    linarith
  have hi : 4 * Real.pi * m_e ≤ (4 * 3.1416 * 9.1093837167e-31 : ℝ) := by
    have : Real.pi * m_e ≤ (3.1416 : ℝ) * 9.1093837167e-31 := mul_le_mul p2.le h2 hm.le (by norm_num)
    linarith
  unfold e
  constructor
  · rw [lt_div_iff₀ (by norm_num), lt_div_iff₀ hp]
    calc (13.99 : ℝ) * 1e9 * (4 * Real.pi * m_e) ≤ 13.99 * 1e9 * (4 * 3.1416 * 9.1093837167e-31) := by
          apply mul_le_mul_of_nonneg_left hi (by norm_num)
      _ < 1.602176634e-19 := by norm_num
  · rw [div_lt_iff₀ (by norm_num), div_lt_iff₀ hp]
    calc (1.602176634e-19 : ℝ) < 14.00 * 1e9 * (4 * 3.1415 * 9.1093837111e-31) := by norm_num
      _ ≤ 14.00 * 1e9 * (4 * Real.pi * m_e) := by apply mul_le_mul_of_nonneg_left lo (by norm_num)

def lande (L S J : ℚ) : ℚ := 1 + (J * (J + 1) + S * (S + 1) - L * (L + 1)) / (2 * J * (J + 1))

theorem lande_values : lande 0 (1/2) (1/2) = 2 ∧ lande 1 (1/2) (1/2) = 2/3 ∧ lande 1 (1/2) (3/2) = 4/3 ∧ lande 1 0 1 = 1 ∧ lande 2 0 2 = 1 := by
  unfold lande; norm_num

theorem lande_projection (L S J : ℝ) (h : L = J - S) : S * J = (J ^ 2 + S ^ 2 - L ^ 2) / 2 := by subst h; ring

theorem d1_lines : (2/3 : ℚ) * (1/2) - 2 * (1/2) = -2/3 ∧ (2/3 : ℚ) * (1/2) - 2 * (-1/2) = 4/3 := by norm_num

theorem d2_lines : (4/3 : ℚ) * (1/2) - 2 * (1/2) = -1/3 ∧ (4/3 : ℚ) * (3/2) - 2 * (1/2) = 1 ∧ (4/3 : ℚ) * (1/2) - 2 * (-1/2) = 5/3 := by norm_num

/-- E = (b − A/2 + s)/2 with s² = (b + A/2)² + 2A² solves det(H − E) = 0; the other root has −s -/
theorem block_eigen (A b s : ℝ) (hs : s ^ 2 = (b + A / 2) ^ 2 + 2 * A ^ 2) :
    (-A / 2 - (b - A / 2 + s) / 2) * (b - (b - A / 2 + s) / 2) - A ^ 2 / 2 = 0 := by
  linear_combination hs / 4

theorem block_zero_field (A : ℝ) : ((0 : ℝ) - A / 2 + 3 * A / 2) / 2 = A / 2 ∧ ((0 : ℝ) - A / 2 - 3 * A / 2) / 2 = -A ∧ (3 * A / 2) ^ 2 = (0 + A / 2) ^ 2 + 2 * A ^ 2 := by
  refine ⟨?_, ?_, ?_⟩ <;> ring

theorem block_slopes : ((1 : ℚ) + 1/3) / 2 = 4/3 * (1/2) ∧ ((1 : ℚ) - 1/3) / 2 = 2/3 * (1/2) := by norm_num

theorem block_values : (2.061 : ℝ) ^ 2 < 4.25 ∧ (4.25 : ℝ) < 2.062 ^ 2 := by norm_num

theorem cadmium_shift : (1.93e-11 : ℝ) < (643.8e-9) ^ 2 * 13.996e9 / 299792458 ∧ ((643.8e-9 : ℝ)) ^ 2 * 13.996e9 / 299792458 < 1.94e-11 := by constructor <;> norm_num

theorem sun_shift : (13.8e-12 : ℝ) < (630.25e-9) ^ 2 * (2.5 * 13.996e9 * 0.3) / 299792458 ∧ ((630.25e-9 : ℝ)) ^ 2 * (2.5 * 13.996e9 * 0.3) / 299792458 < 14.0e-12 := by constructor <;> norm_num

/-- Hz, for 10 μT -/
theorem clock_shift : (4.2 : ℝ) < 9192631770 * (3.05e-5) ^ 2 / 2 ∧ (9192631770 : ℝ) * (3.05e-5) ^ 2 / 2 < 4.3 := by constructor <;> norm_num

theorem slower_field : (0.121 : ℝ) < 1000 / 589e-9 / 1e9 / 13.996 ∧ (1000 : ℝ) / 589e-9 / 1e9 / 13.996 < 0.122 := by constructor <;> norm_num

/-- (2 g_L + g_S)/3 for ²P₃/₂ -/
def gLS : ℝ := (2 * 0.99999587 + 2.00231930) / 3

theorem lande_within_error_bar : (pm 1.33400 0.00030).mem gLS := by
  unfold gLS; dsimp only [Bar.mem, pm]; constructor <;> norm_num

theorem lande_outside_error_bar : ¬ (pm 1.33408749 0.00000052).mem gLS := by
  unfold gLS; dsimp only [Bar.mem, pm]; intro h; have := h.2; norm_num at this

theorem measured_difference : (1.5e-5 : ℝ) < gLS - gCsNew ∧ gLS - gCsNew < 1.7e-5 := by
  obtain ⟨a, b⟩ := gCsNew_bar
  dsimp only [pm] at a b
  unfold gLS; constructor <;> linarith

end

end WikiPhysics.ZeemanEffectBasics
