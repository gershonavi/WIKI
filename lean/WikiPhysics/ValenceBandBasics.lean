import Mathlib

/-!
# Valence band — פס ערכיות

* `two_sites`: (1, ±1) are eigenvectors of [[E₀, −t], [−t, E₀]] with E₀ ∓ t.
* `full_band_no_current`: for an odd velocity v(−k) = −v(k) the sum over a symmetric set of k vanishes; the hole current
  follows (`hole_current`), and the small example (`six_states`).
* `hole_mass`: the parabola E = E_v − a k² has second derivative −2a (a constant negative curvature).
* `silicon_gap_within_error_bar`: the absorption edge hc/E_g for the measured gap (axiom: 1.12 ± 0.01 eV, OUR bar) lies
  between 1097 and 1118 nm: silicon is opaque to visible light (`silicon_opaque`).
* `mass_action`: n p = n_i² with p = 10¹⁶ gives n = 10⁴.
* `exponent`: 1.12/(2·0.02585) between 21.6 and 21.7.

The intrinsic density itself (exponential) was computed numerically and is not checked here.
* `chain_mass`: ħ²/(2ta²) for t = 1 eV, a = 0.25 nm is about 0.61 electron masses; `hall_voltage`, `hall_formula`: the Hall effect.
* `resistivity`: 1.4 Ω·cm for 10¹⁶ holes, 3.4·10⁵ Ω·cm for pure silicon; `varshni`: the gap at 300 K.
-/

namespace WikiPhysics.ValenceBandBasics

noncomputable section

theorem two_sites (E t : ℝ) :
    (E * 1 + -t * 1 = (E - t) * 1 ∧ -t * 1 + E * 1 = (E - t) * 1) ∧
      (E * 1 + -t * (-1) = (E + t) * 1 ∧ -t * 1 + E * (-1) = (E + t) * (-1)) := by
  refine ⟨⟨by ring, by ring⟩, ⟨by ring, by ring⟩⟩

/-- a filled band: the velocities at k and −k cancel in pairs -/
theorem full_band_no_current (v : ℤ → ℝ) (hv : ∀ k, v (-k) = -v k) (n : ℕ) :
    ∑ k ∈ Finset.range n, (v ((k : ℤ) + 1) + v (-((k : ℤ) + 1))) = 0 := by
  apply Finset.sum_eq_zero
  intro k _
  rw [hv, add_neg_cancel]

theorem hole_current (e v total : ℝ) (h : total = 0) : total - (-e) * v = e * v := by rw [h]; ring

theorem six_states : (1 : ℤ) - 1 + 2 - 2 + 1 - 1 = 0 ∧ (1 : ℤ) - 1 - 2 + 1 - 1 = -2 := by norm_num

theorem hole_mass (Ev a k : ℝ) : HasDerivAt (fun q => Ev - a * q ^ 2) (-(2 * a) * k) k := by
  have h1 : HasDerivAt (fun q : ℝ => q ^ 2) (2 * k) k := by simpa using hasDerivAt_pow 2 k
  have h2 := (h1.const_mul a).const_sub Ev
  convert h2 using 1
  ring

/-- energy gap of silicon at 300 K, eV -/
axiom siliconGap : ℝ
axiom siliconGap_bar : |siliconGap - 1.12| ≤ 0.01

theorem silicon_gap_within_error_bar : 1097 < 1239.84 / siliconGap ∧ 1239.84 / siliconGap < 1118 := by
  have h := abs_le.mp siliconGap_bar
  have h0 : 0 < siliconGap := by linarith [h.1]
  constructor
  · rw [lt_div_iff₀ h0]; linarith [h.2]
  · rw [div_lt_iff₀ h0]; linarith [h.1]

theorem silicon_opaque : 750 < 1239.84 / siliconGap := by linarith [silicon_gap_within_error_bar.1]

theorem mass_action (n : ℝ) (h : n * 1e16 = 1e10 ^ 2) : n = 1e4 := by
  norm_num at h ⊢
  linarith

theorem exponent : (21.6 : ℝ) < 1.12 / (2 * 0.02585) ∧ (1.12 : ℝ) / (2 * 0.02585) < 21.7 := by norm_num

theorem diamond : (226 : ℝ) < 1240 / 5.47 ∧ (1240 : ℝ) / 5.47 < 227 := by norm_num

theorem chain_mass : (0.60 : ℝ) < 1.0545718e-34 ^ 2 / (2 * 1.602177e-19 * 0.25e-9 ^ 2) / 9.10938e-31 ∧
    (1.0545718e-34 : ℝ) ^ 2 / (2 * 1.602177e-19 * 0.25e-9 ^ 2) / 9.10938e-31 < 0.62 := by constructor <;> norm_num

theorem hall_formula (q v B I p w d : ℝ) (hq : q ≠ 0) (hp : p ≠ 0) (hw : w ≠ 0) (hd : d ≠ 0) (h : I = q * p * v * (w * d)) :
    v * B * w = I * B / (q * p * d) := by
  rw [h]
  first | (field_simp; done) | (field_simp; ring)

theorem hall_voltage : (6.2e-4 : ℝ) < 1e-3 * 0.5 / (1.602e-19 * 1e22 * 5e-4) ∧
    (1e-3 : ℝ) * 0.5 / (1.602e-19 * 1e22 * 5e-4) < 6.3e-4 := by constructor <;> norm_num

theorem resistivity : (1.38 : ℝ) < 1 / (1.602e-19 * 1e16 * 450) ∧ (1 : ℝ) / (1.602e-19 * 1e16 * 450) < 1.39 ∧
    (3.3e5 : ℝ) < 1 / (1.602e-19 * 1e10 * 1850) ∧ (1 : ℝ) / (1.602e-19 * 1e10 * 1850) < 3.4e5 := by
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩

theorem varshni : (1.124 : ℝ) < 1.17 - 4.73e-4 * 300 ^ 2 / (300 + 636) ∧
    (1.17 : ℝ) - 4.73e-4 * 300 ^ 2 / (300 + 636) < 1.125 := by constructor <;> norm_num

end

end WikiPhysics.ValenceBandBasics
