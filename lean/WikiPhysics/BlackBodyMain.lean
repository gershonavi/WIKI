import WikiPhysics.Basic

/-!
# Black body — גוף שחור

* `cavity`: the geometric series of reflections gives ε/(ε + (1−ε) f); `cavity_examples`: 0.9989 and 0.978.
* `kirchhoff`: equal temperatures and energy balance give e/a = I for any two bodies.
* `rayleigh_jeans_limit`: x ≤ e^x − 1, so Planck's mean energy hν/(e^x − 1) never exceeds the classical kT.
* `lambert`: the derivative check of ∫ cos θ sin θ dθ = ½.
* `sun_temperature`, `earth_temperature`: T⁴ bounds for 5772 K and 255 K with σ = 5.670374e−8 (derived value of the SI).
* `cn_ratio_consistent`: at T = 2.729 K the exponent hν/(kT) of the CN line (113.6 GHz) is between 1.99 and 2.00.

**Experimental axiom** (published, asymmetric): the temperature from interstellar CN molecules, 2.729 (+0.023, −0.031) K
(Roth, Meyer, Hawkins 1993, quoted in astro-ph/9705101 and astro-ph/0108260).
`cobe_within_error_bar`: the temperature 2.725 K found from the spectrum by COBE lies inside the bar of this independent thermometer.
`mckellar_estimate_outside`: the estimate 2.3 K of 1941 does not. 113.6 GHz and the 1941 value are quoted from memory.

**Not checked:** Planck's law itself and the fraction of visible light (numerical integration).
-/

namespace WikiPhysics.BlackBodyMain

noncomputable section

theorem cavity (e f : ℝ) (he0 : 0 < e) (he1 : e ≤ 1) (hf0 : 0 ≤ f) (hf1 : f ≤ 1) :
    ∑' n : ℕ, e * ((1 - e) * (1 - f)) ^ n = e / (e + (1 - e) * f) := by
  have h0 : 0 ≤ (1 - e) * (1 - f) := mul_nonneg (by linarith) (by linarith)
  have h1 : (1 - e) * (1 - f) < 1 := by nlinarith [mul_nonneg (sub_nonneg.mpr he1) hf0]
  rw [tsum_mul_left, tsum_geometric_of_lt_one h0 h1, ← div_eq_mul_inv]
  congr 1
  ring

theorem cavity_examples : |0.7 / (0.7 + (1 - 0.7) * 0.0025) - (0.9989 : ℝ)| < 0.0001 ∧
    |0.1 / (0.1 + (1 - 0.1) * 0.0025) - (0.978 : ℝ)| < 0.0001 := by
  constructor <;> (rw [abs_lt]; constructor <;> norm_num)

theorem kirchhoff (e1 a1 e2 a2 J : ℝ) (h1 : e1 = a1 * J) (h2 : e2 = a2 * J) (p1 : a1 ≠ 0) (p2 : a2 ≠ 0) : e1 / a1 = e2 / a2 := by
  rw [h1, h2]; field_simp

theorem emits_less (e a J : ℝ) (h : e = a * J) (ha : a ≤ 1) (hJ : 0 ≤ J) : e ≤ J := by nlinarith

/-- hν/(e^{hν/kT} − 1) ≤ kT -/
theorem rayleigh_jeans_limit (x kT : ℝ) (hx : 0 < x) (hk : 0 < kT) : x * kT / (Real.exp x - 1) ≤ kT := by
  have h := Real.add_one_lt_exp hx.ne'
  rw [div_le_iff₀ (by linarith)]
  nlinarith

theorem lambert (t : ℝ) : HasDerivAt (fun x => Real.sin x ^ 2 / 2) (Real.cos t * Real.sin t) t := by
  have h := ((Real.hasDerivAt_sin t).pow 2).div_const 2
  convert h using 1
  push_cast
  ring

theorem lambert_value : Real.sin (Real.pi / 2) ^ 2 / 2 - Real.sin 0 ^ 2 / 2 = 1 / 2 := by simp

def sigma : ℝ := 5.670374e-8

theorem sun_flux : |1361 * (1.496e11 / 6.957e8) ^ 2 - (6.293e7 : ℝ)| < 0.001e7 := by
  rw [abs_lt]; constructor <;> norm_num

theorem sun_temperature : sigma * 5771 ^ 4 < 1361 * (1.496e11 / 6.957e8) ^ 2 ∧
    1361 * (1.496e11 / 6.957e8) ^ 2 < sigma * 5773 ^ 4 := by
  unfold sigma; constructor <;> norm_num

theorem earth_temperature : sigma * 254 ^ 4 < 1361 * 0.7 / 4 ∧ 1361 * 0.7 / 4 < sigma * 255 ^ 4 := by
  unfold sigma; constructor <;> norm_num

theorem human : |1.7 * sigma * 306 ^ 4 - (845.2 : ℝ)| < 0.1 := by
  unfold sigma; rw [abs_lt]; constructor <;> norm_num

axiom T_CN : ℝ
/-- K, published asymmetric bar -/
axiom T_CN_bar : (2.698 : ℝ) ≤ T_CN ∧ T_CN ≤ 2.752

theorem cobe_within_error_bar : (2.698 : ℝ) ≤ 2.725 ∧ (2.725 : ℝ) ≤ 2.752 := by constructor <;> norm_num

theorem mckellar_estimate_outside : (2.3 : ℝ) < T_CN := by linarith [T_CN_bar.1]

theorem cn_ratio_consistent : (1.99 : ℝ) < h * 113.6e9 / (kB * 2.729) ∧ h * 113.6e9 / (kB * 2.729) < (2.00 : ℝ) := by
  unfold h kB; constructor <;> norm_num

end

end WikiPhysics.BlackBodyMain
