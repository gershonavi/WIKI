import WikiPhysics.Basic

/-!
# Rayleigh–Jeans law — חוק ריילי-ג'ינס

* No experimental axiom: the measured quantity in the article (the 1900 Rubens–Kurlbaum isochromats) is described
  qualitatively, and the ratios in the table are predictions of the three laws, computed numerically.
* `mode_count`, `mode_density`: 2·⅛·(4π/3)(2Lν/c)³ = 8πL³ν³/(3c³), and its derivative 8πL³ν²/c³.
* `radiance`: (c/4π)·(8πν²/c³)·kT = 2ν²kT/c². `wavelength_form`: change of variable to 2ckT/λ⁴.
* `planck_below`: x/(eˣ−1) ≤ 1 for x > 0, so the classical law is always an overestimate;
  `planck_above`: e^{−x} ≤ x/(eˣ−1). Together they squeeze the ratio to 1 as x → 0.
* `catastrophe`: the classical energy ∫ν² grows beyond every bound.
* `antenna`: received noise power kTΔf. `room`: kT/h at 300 K is 6250–6252 GHz. `noise`: 290 K, 1 MHz.
* Not proved: the replacement of lattice points by a volume, equipartition, Planck's mean energy, the tables.
-/

namespace WikiPhysics.RayleighJeansLaw

noncomputable section

theorem mode_count (L nu c0 : ℝ) (hc : c0 ≠ 0) :
    2 * (1 / 8) * (4 * Real.pi / 3) * (2 * L * nu / c0) ^ 3 = 8 * Real.pi * L ^ 3 * nu ^ 3 / (3 * c0 ^ 3) := by
  first | (field_simp; ring) | field_simp

theorem mode_density (A nu : ℝ) : HasDerivAt (fun s => A / 3 * s ^ 3) (A * nu ^ 2) nu := by
  have h1 : HasDerivAt (fun s : ℝ => s ^ 3) (3 * nu ^ 2) nu := by simpa using hasDerivAt_pow 3 nu
  have h := h1.const_mul (A / 3)
  have e : A * nu ^ 2 = A / 3 * (3 * nu ^ 2) := by ring
  rw [e]; exact h

theorem radiance (nu kT c0 : ℝ) (hc : c0 ≠ 0) :
    c0 / (4 * Real.pi) * (8 * Real.pi * nu ^ 2 / c0 ^ 3 * kT) = 2 * nu ^ 2 / c0 ^ 2 * kT := by
  have hp := Real.pi_ne_zero
  first | (field_simp; ring) | field_simp

theorem wavelength_form (l kT c0 : ℝ) (hc : c0 ≠ 0) (hl : l ≠ 0) :
    2 * (c0 / l) ^ 2 / c0 ^ 2 * kT * (c0 / l ^ 2) = 2 * c0 * kT / l ^ 4 := by
  first | (field_simp; ring) | field_simp

theorem planck_below (x : ℝ) (hx : 0 < x) : x / (Real.exp x - 1) ≤ 1 := by
  have h := Real.add_one_le_exp x
  rw [div_le_one (by linarith)]; linarith

theorem planck_above (x : ℝ) (hx : 0 < x) : Real.exp (-x) ≤ x / (Real.exp x - 1) := by
  have h := Real.add_one_le_exp x
  have h2 := Real.add_one_le_exp (-x)
  have h3 : Real.exp (-x) * Real.exp x = 1 := by rw [← Real.exp_add]; simp
  rw [le_div_iff₀ (by linarith)]
  have h4 : Real.exp (-x) * (Real.exp x - 1) = 1 - Real.exp (-x) := by rw [mul_sub, h3]; ring
  rw [h4]; linarith

theorem catastrophe (M : ℝ) : ∃ n : ℝ, 0 < n ∧ M < ∫ s in (0 : ℝ)..n, s ^ 2 := by
  refine ⟨3 * |M| + 3, by positivity, ?_⟩
  rw [integral_pow]
  have h0 : 0 ≤ |M| := abs_nonneg M
  have h1 : M ≤ |M| := le_abs_self M
  push_cast
  nlinarith [mul_nonneg h0 h0, mul_nonneg (mul_nonneg h0 h0) h0]

theorem antenna (kT l AO df : ℝ) (hl : l ≠ 0) (h : AO = l ^ 2) :
    1 / 2 * (2 * kT / l ^ 2) * AO * df = kT * df := by
  rw [h]; first | (field_simp; ring) | field_simp

theorem room : (6250e9 : ℝ) < kB * 300 / h ∧ kB * 300 / h < (6252e9 : ℝ) := by
  unfold kB h; constructor <;> norm_num

theorem noise : (4.0e-15 : ℝ) < kB * 290 * 1e6 ∧ kB * 290 * 1e6 < (4.01e-15 : ℝ) := by
  unfold kB; constructor <;> norm_num

end

end WikiPhysics.RayleighJeansLaw
