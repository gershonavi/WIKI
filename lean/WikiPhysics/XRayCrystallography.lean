import WikiPhysics.Basic

/-!
# X-ray crystallography — קריסטלוגרפיה בקרני רנטגן

* `F1`, `F2`: structure factors of the one-dimensional S + 2C cell, 16 + 12 cos 72° = 13 + 3√5 and 16 + 12 cos 144° = 13 − 3√5.
* `patterson_expand`: |Σ f e^{iφ}|² for three atoms is Σ f² + 2 Σ f_j f_k cos(φ_j − φ_k); `patterson_weights`: 328, 192, 36.
* `heavy_atom`: adding a positive real h raises |F| when F > 0 and lowers it when F < −h/2, so the sign is recovered.
* `reflections`: number of unique reflections for the 50 × 60 × 70 Å cell; `debye_waller`; `r_factor`.

**Experimental axiom**: cell edge of NaCl, 5.640 ± 0.005 Å (handbook value; the bar is OURS).
`nacl_within_error_bar`: the edge computed from density 2.165 g/cm³, molar mass 58.443 and N_A lies in the bar (stated through cubes);
`two_per_cell_excluded`: 2 formula units per cell do not fit.

**Not checked:** the Fourier inversion theorem, the direct and anomalous phasing methods, refinement statistics.
-/

namespace WikiPhysics.XRayCrystallography

noncomputable section

theorem cos72 : Real.cos (2 * (Real.pi / 5)) = (Real.sqrt 5 - 1) / 4 := by
  have h5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  rw [Real.cos_two_mul, Real.cos_pi_div_five]
  linear_combination h5 / 8

theorem cos144 : Real.cos (Real.pi - Real.pi / 5) = -((1 + Real.sqrt 5) / 4) := by
  rw [Real.cos_pi_sub, Real.cos_pi_div_five]

theorem sqrt5 : (2.2360 : ℝ) < Real.sqrt 5 ∧ Real.sqrt 5 < 2.2361 := by
  constructor
  · rw [Real.lt_sqrt (by norm_num)]; norm_num
  · rw [Real.sqrt_lt' (by norm_num)]; norm_num

theorem F1 : |16 + 12 * Real.cos (2 * (Real.pi / 5)) - 19.708| < 0.001 := by
  obtain ⟨a, b⟩ := sqrt5
  rw [cos72, abs_lt]; constructor <;> linarith

theorem F2 : |16 + 12 * Real.cos (Real.pi - Real.pi / 5) - 6.292| < 0.001 := by
  obtain ⟨a, b⟩ := sqrt5
  rw [cos144, abs_lt]; constructor <;> linarith

theorem patterson_expand (f1 f2 f3 a b c : ℝ) :
    (f1 * Real.cos a + f2 * Real.cos b + f3 * Real.cos c) ^ 2 + (f1 * Real.sin a + f2 * Real.sin b + f3 * Real.sin c) ^ 2
      = f1 ^ 2 + f2 ^ 2 + f3 ^ 2 + 2 * (f1 * f2 * Real.cos (a - b) + f1 * f3 * Real.cos (a - c) + f2 * f3 * Real.cos (b - c)) := by
  rw [Real.cos_sub, Real.cos_sub, Real.cos_sub]
  have ha := Real.sin_sq_add_cos_sq a
  have hb := Real.sin_sq_add_cos_sq b
  have hc := Real.sin_sq_add_cos_sq c
  linear_combination f1 ^ 2 * ha + f2 ^ 2 * hb + f3 ^ 2 * hc

theorem patterson_weights : (16 : ℕ) ^ 2 + 2 * 6 ^ 2 = 328 ∧ 2 * 16 * 6 = 192 ∧ 6 * 6 = 36 := by norm_num

theorem heavy_atom (F k : ℝ) (hk : 0 < k) : (0 < F → |F| < |F + k|) ∧ (F < -(k / 2) → |F + k| < |F|) := by
  constructor
  · intro h
    rw [abs_of_pos h, abs_of_pos (by linarith)]; linarith
  · intro h
    have hF : F < 0 := by linarith
    rw [abs_of_neg hF, abs_lt]; constructor <;> linarith

theorem reflections : |4 * Real.pi / 3 * (50 * 60 * 70) / 2 ^ 3 / 2 - 54978| < 3 := by
  have h1 := Real.pi_gt_d4
  have h2 := Real.pi_lt_d4
  rw [abs_lt]; constructor <;> linarith

theorem debye_waller : |20 / (8 * Real.pi ^ 2) - 0.2533| < 0.0002 := by
  have h1 := Real.pi_gt_d4
  have h2 := Real.pi_lt_d4
  have q1 : (9.8690 : ℝ) < Real.pi ^ 2 := by nlinarith
  have q2 : Real.pi ^ 2 < (9.8697 : ℝ) := by nlinarith
  have hp : 0 < 8 * Real.pi ^ 2 := by positivity
  have a : (0.2532 : ℝ) < 20 / (8 * Real.pi ^ 2) := by rw [lt_div_iff₀ hp]; linarith
  have b : 20 / (8 * Real.pi ^ 2) < (0.2534 : ℝ) := by rw [div_lt_iff₀ hp]; linarith
  rw [abs_lt]; constructor <;> linarith

theorem r_factor : |(|20 - 19.7| + |6 - 6.3| + |7 - 6.3|) / (20 + 6 + 7) - (0.0394 : ℝ)| < 0.0001 := by
  rw [abs_of_pos (by norm_num : (0 : ℝ) < 20 - 19.7), abs_of_neg (by norm_num : (6 : ℝ) - 6.3 < 0),
    abs_of_pos (by norm_num : (0 : ℝ) < 7 - 6.3), abs_lt]
  constructor <;> norm_num

/-- volume in Å³ of a cell with Z formula units of NaCl -/
def cellVolume (Z : ℝ) : ℝ := Z * 58.443 / (2.165 * NA) * 1e24

axiom a_NaCl : ℝ
/-- Å; handbook value, our bar -/
axiom a_NaCl_bar : (pm 5.640 0.005).mem a_NaCl

theorem nacl_within_error_bar : (5.640 - 0.005 : ℝ) ^ 3 ≤ cellVolume 4 ∧ cellVolume 4 ≤ (5.640 + 0.005 : ℝ) ^ 3 := by
  unfold cellVolume NA; constructor <;> norm_num

theorem two_per_cell_excluded : cellVolume 2 < a_NaCl ^ 3 := by
  obtain ⟨a, _⟩ := a_NaCl_bar
  have h1 : (5.6 : ℝ) ≤ a_NaCl := le_trans (by norm_num [pm]) a
  have h2 : (5.6 : ℝ) ^ 3 ≤ a_NaCl ^ 3 := pow_le_pow_left₀ (by norm_num) h1 3
  have h3 : cellVolume 2 < (5.6 : ℝ) ^ 3 := by unfold cellVolume NA; norm_num
  linarith

end

end WikiPhysics.XRayCrystallography
