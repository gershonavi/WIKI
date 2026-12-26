import WikiPhysics.Basic

/-!
# Optical dispersion (נפיצה (אופטיקה))

* **Measured values (axioms; the bars are ours).** For fused silica (amorphous SiO₂) the
  catalogue values are `n_d ≈ 1.4585` at the helium d line (587.56 nm) and Abbe number
  `ν_d ≈ 67.8`. They are axioms in the intervals `1.4585 ± 0.0001` and `67.8 ± 0.1`.
  Both bars are **ours** (catalogue values are quoted to the last digit; we widen by one unit).
* **Theory vs experiment.** The three-term Sellmeier equation of Malitson (1965), with its
  published coefficients, gives `n_d ∈ (1.458462, 1.458466)` (`sellmeier_nd_within_error_bar`)
  and, from `n_F` and `n_C` at 486.13 nm and 656.27 nm, `ν_d = (n_d − 1)/(n_F − n_C) ∈ (67.78, 67.86)`
  (`abbe_within_error_bar`). The Sellmeier formula is itself a fit to refractometer data, so
  this is a consistency check of the fit and of the arithmetic in the article, not an
  independent prediction.
* **Exact calculus.**
  - `lorentz_deriv`, `lorentz_normal_dispersion`: for the single-oscillator Lorentz model
    `n² = 1 + A/(ω₀² − ω²)` the derivative is `2Aω/(ω₀² − ω²)²`, which is positive below the
    resonance (normal dispersion).
  - `wavenumber_deriv`: if `k(ω) = n(ω) ω / c` then `dk/dω = (n + ω dn/dω)/c`, the group index.
  - `omega_dn_eq`: with `λ = 2πc/ω`, `ω · dn/dω = −λ · dn/dλ`, which turns the group index into
    `n − λ dn/dλ`.
* **Numbers.** `β₂ = λ² D/(2πc)` for `D = 17 ps/(nm km)` at 1550 nm has magnitude in
  `(2.166, 2.170) × 10⁻²⁶ s²/m` (≈ 21.7 ps²/km); the fibre spread `D L Δλ = 170 ps`; the Gaussian
  broadening factors `√(1 + 0.3616²) ∈ (1.063, 1.064)` and `√(1 + 3.616²) ∈ (3.75, 3.76)`; the
  dispersion length `100/21.68 ∈ (4.61, 4.62)` km; the pulsar delay
  `4.149 · 56.8 · (1/0.4² − 1/1.4²) ∈ (1352, 1353.5)` ms.
* **Not checked.** The Gaussian-pulse propagation integral, the material values of `β₂` (taken
  from numerical second derivatives of the Sellmeier formula), the zero-dispersion wavelength
  1.27 μm, and the constant `k_DM = 4.149 ms GHz² cm³/pc` (used as a given number).
-/

namespace WikiPhysics.OpticalDispersion
open WikiPhysics

noncomputable section

/-! ## Sellmeier equation of fused silica (Malitson 1965), `L = λ²` in μm² -/

/-- `n²(λ)` for fused silica as a function of `L = λ²` (μm²). -/
def nsqFS (L : ℝ) : ℝ :=
  1 + 0.6961663 * L / (L - 0.0684043 ^ 2) + 0.4079426 * L / (L - 0.1162414 ^ 2)
    + 0.8974794 * L / (L - 9.896161 ^ 2)

/-- Refractive index of fused silica at vacuum wavelength `lam` (μm). -/
def nFS (lam : ℝ) : ℝ := Real.sqrt (nsqFS (lam ^ 2))

/-- Catalogue `n_d` of fused silica. -/
axiom nd_meas : ℝ
/-- `1.4585 ± 0.0001` (our bar). -/
axiom nd_meas_bar : (pm 1.4585 0.0001).mem nd_meas

/-- Catalogue Abbe number `ν_d` of fused silica. -/
axiom Vd_meas : ℝ
/-- `67.8 ± 0.1` (our bar). -/
axiom Vd_meas_bar : (pm 67.8 0.1).mem Vd_meas

lemma nd_bounds : 1.458462 < nFS 0.5875618 ∧ nFS 0.5875618 < 1.458466 := by
  unfold nFS
  constructor
  · rw [Real.lt_sqrt (by norm_num)]; unfold nsqFS; norm_num
  · rw [Real.sqrt_lt' (by norm_num)]; unfold nsqFS; norm_num

lemma nF_bounds : 1.463125 < nFS 0.4861327 ∧ nFS 0.4861327 < 1.463128 := by
  unfold nFS
  constructor
  · rw [Real.lt_sqrt (by norm_num)]; unfold nsqFS; norm_num
  · rw [Real.sqrt_lt' (by norm_num)]; unfold nsqFS; norm_num

lemma nC_bounds : 1.456365 < nFS 0.6562725 ∧ nFS 0.6562725 < 1.456368 := by
  unfold nFS
  constructor
  · rw [Real.lt_sqrt (by norm_num)]; unfold nsqFS; norm_num
  · rw [Real.sqrt_lt' (by norm_num)]; unfold nsqFS; norm_num

theorem sellmeier_nd_within_error_bar : (pm 1.4585 0.0001).mem (nFS 0.5875618) := by
  obtain ⟨a, b⟩ := nd_bounds
  unfold pm Bar.mem; constructor <;> linarith

/-- Abbe number from the Sellmeier indices. -/
def abbe : ℝ := (nFS 0.5875618 - 1) / (nFS 0.4861327 - nFS 0.6562725)

lemma abbe_bounds : 67.78 < abbe ∧ abbe < 67.86 := by
  obtain ⟨d1, d2⟩ := nd_bounds
  obtain ⟨f1, f2⟩ := nF_bounds
  obtain ⟨c1, c2⟩ := nC_bounds
  have hpos : 0 < nFS 0.4861327 - nFS 0.6562725 := by linarith
  unfold abbe
  constructor
  · rw [lt_div_iff₀ hpos]; nlinarith
  · rw [div_lt_iff₀ hpos]; nlinarith

theorem abbe_within_error_bar : (pm 67.8 0.1).mem abbe := by
  obtain ⟨a, b⟩ := abbe_bounds
  unfold pm Bar.mem; constructor <;> linarith

/-! ## Lorentz oscillator: normal dispersion below resonance -/

theorem lorentz_deriv (A w0 x : ℝ) (hx : w0 ^ 2 - x ^ 2 ≠ 0) :
    HasDerivAt (fun y => 1 + A / (w0 ^ 2 - y ^ 2)) (2 * A * x / (w0 ^ 2 - x ^ 2) ^ 2) x := by
  have h1 : HasDerivAt (fun y => w0 ^ 2 - y ^ 2) (-(2 * x)) x := by
    simpa using (hasDerivAt_pow 2 x).const_sub (w0 ^ 2)
  have h2 := HasDerivAt.const_add 1 ((hasDerivAt_const x A).div h1 hx)
  exact h2.congr_deriv (by ring)

theorem lorentz_normal_dispersion (A w0 x : ℝ) (hA : 0 < A) (hx : 0 < x) (hlt : x ^ 2 < w0 ^ 2) :
    0 < 2 * A * x / (w0 ^ 2 - x ^ 2) ^ 2 := by
  have : 0 < w0 ^ 2 - x ^ 2 := by linarith
  exact div_pos (by positivity) (pow_pos this 2)

/-! ## Group index -/

theorem wavenumber_deriv (n : ℝ → ℝ) (n' w : ℝ) (hn : HasDerivAt n n' w) :
    HasDerivAt (fun x => n x * x / c) ((n w + w * n') / c) w := by
  have h := (hn.mul (hasDerivAt_id w)).div_const c
  refine h.congr_deriv ?_
  simp only [id_eq, mul_one]; ring

theorem omega_dn_eq (lam w c0 dndl : ℝ) (hw : w ≠ 0) (hl : lam = 2 * Real.pi * c0 / w) :
    w * (dndl * (-(2 * Real.pi * c0) / w ^ 2)) = -lam * dndl := by
  subst hl
  first | (field_simp; ring) | field_simp

/-! ## Numbers in the article -/

/-- `λ² D / (2πc)` for `λ = 1.55 μm`, `D = 17 ps/(nm km) = 17 × 10⁻⁶ s/m²`. -/
theorem beta2_fibre :
    2.166e-26 < (1.55e-6 : ℝ) ^ 2 * 17e-6 / (2 * Real.pi * c) ∧
      (1.55e-6 : ℝ) ^ 2 * 17e-6 / (2 * Real.pi * c) < 2.170e-26 := by
  have hp1 := Real.pi_gt_d4
  have hp2 := Real.pi_lt_d4
  have hpos : 0 < 2 * Real.pi * c := by unfold c; positivity
  constructor
  · rw [lt_div_iff₀ hpos]; unfold c; nlinarith
  · rw [div_lt_iff₀ hpos]; unfold c; nlinarith

theorem fibre_spread : (17 : ℝ) * 100 * 0.1 = 170 := by norm_num

theorem broadening_1mm :
    1.063 < Real.sqrt (1 + (0.3616 : ℝ) ^ 2) ∧ Real.sqrt (1 + (0.3616 : ℝ) ^ 2) < 1.064 := by
  constructor
  · rw [Real.lt_sqrt (by norm_num)]; norm_num
  · rw [Real.sqrt_lt' (by norm_num)]; norm_num

theorem broadening_10mm :
    3.75 < Real.sqrt (1 + (3.616 : ℝ) ^ 2) ∧ Real.sqrt (1 + (3.616 : ℝ) ^ 2) < 3.76 := by
  constructor
  · rw [Real.lt_sqrt (by norm_num)]; norm_num
  · rw [Real.sqrt_lt' (by norm_num)]; norm_num

theorem dispersion_length : 4.61 < (100 : ℝ) / 21.68 ∧ (100 : ℝ) / 21.68 < 4.62 := by
  constructor <;> norm_num

theorem broadening_50km :
    10.8 < Real.sqrt (1 + ((50 : ℝ) / 4.6125) ^ 2) ∧ Real.sqrt (1 + ((50 : ℝ) / 4.6125) ^ 2) < 10.9 := by
  constructor
  · rw [Real.lt_sqrt (by norm_num)]; norm_num
  · rw [Real.sqrt_lt' (by norm_num)]; norm_num

theorem pulsar_delay :
    1352 < (4.149 : ℝ) * 56.8 * (1 / 0.4 ^ 2 - 1 / 1.4 ^ 2) ∧
      (4.149 : ℝ) * 56.8 * (1 / 0.4 ^ 2 - 1 / 1.4 ^ 2) < 1353.5 := by
  constructor <;> norm_num

end

end WikiPhysics.OpticalDispersion
