import WikiPhysics.Basic

/-!
# Self-energy (אנרגיה עצמית)

Checks of the derivations and worked numbers in the article.

Exact statements:
* `eliminate_level`: eliminating the second level of the two-level problem gives `E = V²/(E - ε)`;
* `two_level_roots`: `E = 1 ± √2` solve `E = 1/(E - 2)`;
* `residue`: the quasiparticle residue `1/(1 + 1/(E-2)²)` at `E = 1 - √2` equals `(2 + √2)/4`;
* `dyson`: `G = G₀ + G₀ Σ G` gives `G = 1/(G₀⁻¹ - Σ)`; `dyson_series`: the geometric series sums to it;
* `imaginary_part`: `1/(x + iη)` has imaginary part `-η/(x² + η²)`.

Numbers: iteration steps, classical cutoff 140 MeV, Born energy of a sodium ion, lifetime 33 fs, 18% at the Planck scale
(for a logarithm between 51.5 and 51.6, which is taken as an input).

Experiment (one axiom):
* `lamb` with `lamb_bar`: Lamb shift of hydrogen, about 1057.8 MHz (from memory). The measurement is precise to better
  than 0.1 MHz; the bar `±30` MHz is **ours** and expresses the accuracy expected of Bethe's non-relativistic estimate.
* `bethe_within_error_bar`: `(8/3π)(α³/8) Ry ln(mc²/K)/h` with `K = 242.18` eV is inside the bar. The logarithm of 2110 is
  bounded from `log 2`. Bethe's average excitation energy `17.8 Ry` and the formula itself are inputs.
* `dirac_outside_error_bar`: the Dirac equation without self-energy gives zero splitting, excluded.

Not checked here: the logarithmic mass correction formula, polaron, Fermi-liquid and GW statements.
-/

namespace WikiPhysics.SelfEnergy

noncomputable section

theorem eliminate_level (E ε V a b : ℝ) (hE : E - ε ≠ 0) (ha : a ≠ 0) (h1 : E * a = V * b)
    (h2 : E * b = ε * b + V * a) : E = V ^ 2 / (E - ε) := by
  rw [eq_div_iff hE]
  have h3 : (E * (E - ε)) * a = V ^ 2 * a := by linear_combination (E - ε) * h1 + V * h2
  exact mul_right_cancel₀ ha h3

theorem two_level_roots (E : ℝ) (h : E = 1 - Real.sqrt 2 ∨ E = 1 + Real.sqrt 2) : E * (E - 2) = 1 := by
  have hs : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  rcases h with h | h <;> rw [h] <;> linear_combination hs

theorem lower_root : -0.4143 < 1 - Real.sqrt 2 ∧ 1 - Real.sqrt 2 < -0.4142 := by
  have a1 : 1.4142 < Real.sqrt 2 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
  have a2 : Real.sqrt 2 < 1.4143 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  constructor <;> linarith

theorem iteration : (1 / (0 - 2) : ℝ) = -0.5 ∧ (1 / (-0.5 - 2) : ℝ) = -0.4 ∧
    (1 / (-0.4 - 2) : ℝ) = -5 / 12 ∧ (1 / (-5 / 12 - 2) : ℝ) = -12 / 29 := by norm_num

/-- With `s = √2`, `E - 2 = -(1 + s)`. -/
theorem residue : 1 / (1 + 1 / (1 - Real.sqrt 2 - 2) ^ 2) = (2 + Real.sqrt 2) / 4 := by
  have hs : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have h0 : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg 2
  have h1 : (1 - Real.sqrt 2 - 2) ^ 2 = 3 + 2 * Real.sqrt 2 := by linear_combination hs
  have h2 : 3 + 2 * Real.sqrt 2 ≠ 0 := by linarith
  have h3 : 4 + 2 * Real.sqrt 2 ≠ 0 := by linarith
  have e : 1 + 1 / (3 + 2 * Real.sqrt 2) = (4 + 2 * Real.sqrt 2) / (3 + 2 * Real.sqrt 2) := by
    rw [eq_div_iff h2, add_mul, one_div, inv_mul_cancel₀ h2]; ring
  rw [h1, e, one_div_div, div_eq_div_iff h3 (by norm_num)]
  linear_combination -2 * hs

theorem dyson (G G0 S : ℝ) (h0 : G0 ≠ 0) (hd : G0⁻¹ - S ≠ 0) (h : G = G0 + G0 * S * G) :
    G = 1 / (G0⁻¹ - S) := by
  rw [eq_div_iff hd]
  have h2 : G0 * (G * (G0⁻¹ - S)) = G0 * 1 := by
    have h3 : G0 * G0⁻¹ = 1 := mul_inv_cancel₀ h0
    linear_combination G * h3 + h
  exact mul_left_cancel₀ h0 h2

theorem dyson_series (G0 S : ℝ) (hc : |G0 * S| < 1) :
    ∑' n : ℕ, G0 * (G0 * S) ^ n = G0 * (1 - G0 * S)⁻¹ := by
  rw [tsum_mul_left, tsum_geometric_of_abs_lt_one hc]

theorem imaginary_part (x η : ℝ) : ((1 : ℂ) / (⟨x, η⟩ : ℂ)).im = -η / (x ^ 2 + η ^ 2) := by
  rw [one_div, Complex.inv_im, Complex.normSq_mk]
  ring_nf

/-! ## Numbers -/

theorem classical_cutoff : (140 : ℝ) < 2 * 137.036 * 0.510999 ∧ (2 * 137.036 * 0.510999 : ℝ) < 140.1 := by norm_num

theorem born_sodium : (366 : ℝ) < 694.68 * (1 - 1 / 78.4) / 1.87 ∧ (694.68 * (1 - 1 / 78.4) / 1.87 : ℝ) < 367 := by
  norm_num

theorem lifetime : (32.9 : ℝ) < 0.6582 / 0.020 ∧ (0.6582 / 0.020 : ℝ) < 33 := by norm_num

theorem planck_correction (L : ℝ) (h1 : 51.5 < L) (h2 : L < 51.6) :
    0.179 < 3 * 7.2973526e-3 / (2 * Real.pi) * L ∧ 3 * 7.2973526e-3 / (2 * Real.pi) * L < 0.180 := by
  have p1 := Real.pi_gt_d4
  have p2 := Real.pi_lt_d4
  have hp : 0 < 2 * Real.pi := by positivity
  have e : 3 * 7.2973526e-3 / (2 * Real.pi) * L = 3 * 7.2973526e-3 * L / (2 * Real.pi) := by ring
  rw [e]
  constructor
  · rw [lt_div_iff₀ hp]; norm_num; linarith
  · rw [div_lt_iff₀ hp]; norm_num; linarith

/-! ## Lamb shift -/

theorem log_2110 : 7.653 < Real.log 2110 ∧ Real.log 2110 < 7.656 := by
  have h1 := Real.log_two_gt_d9
  have h2 := Real.log_two_lt_d9
  have e : (2110 : ℝ) = 2 ^ 11 * (2110 / 2048) := by norm_num
  have hl : Real.log 2110 = 11 * Real.log 2 + Real.log (2110 / 2048) := by
    rw [e, Real.log_mul (by norm_num) (by norm_num), Real.log_pow]
    norm_num
  have u : Real.log (2110 / 2048) ≤ 2110 / 2048 - 1 := Real.log_le_sub_one_of_pos (by norm_num)
  have l : 1 - (2110 / 2048 : ℝ)⁻¹ ≤ Real.log (2110 / 2048) :=
    Real.one_sub_inv_le_log_of_pos (by norm_num)
  rw [hl]
  norm_num at u l h1 h2 ⊢
  constructor <;> linarith

/-- Bethe's estimate in MHz; `h = 4.135667696·10⁻¹⁵` eV s. -/
def bethe : ℝ :=
  8 / (3 * Real.pi) * ((7.2973526e-3) ^ 3 / 8) * 13.605693 * Real.log 2110 / 4.135667696e-15 / 1e6

theorem bethe_value : 1037 < bethe ∧ bethe < 1040 := by
  obtain ⟨l1, l2⟩ := log_2110
  have p1 := Real.pi_gt_d4
  have p2 := Real.pi_lt_d4
  have hp : 0 < Real.pi := Real.pi_pos
  have e : bethe = (8 / 3 * ((7.2973526e-3) ^ 3 / 8) * 13.605693 / 4.135667696e-15 / 1e6)
      * Real.log 2110 / Real.pi := by
    unfold bethe
    field_simp
  rw [e]
  constructor
  · rw [lt_div_iff₀ hp]; norm_num at l1 ⊢; linarith
  · rw [div_lt_iff₀ hp]; norm_num at l2 ⊢; linarith

/-- Measured 2S–2P splitting of hydrogen, MHz. -/
axiom lamb : ℝ
axiom lamb_bar : (pm 1057.8 30).mem lamb

theorem bethe_within_error_bar : (pm 1057.8 30).mem bethe := by
  obtain ⟨h1, h2⟩ := bethe_value
  constructor
  · show (1057.8 - 30 : ℝ) ≤ bethe; linarith
  · show bethe ≤ (1057.8 + 30 : ℝ); linarith

theorem dirac_outside_error_bar : 0 < lamb := by
  have h : (1057.8 - 30 : ℝ) ≤ lamb := lamb_bar.1
  linarith

end

end WikiPhysics.SelfEnergy
