import WikiPhysics.Basic

/-!
# Spin temperature (טמפרטורת ספין)

Experimental axiom: the hydrogen hyperfine (21 cm) frequency,
`ν = 1420.405751768 MHz` (hydrogen-maser measurement), with **our** bar
`± 1 Hz`. **Propagation only**: `tstar_bounds` gives `T* = hν/k_B ∈ (0.068168, 0.068169) K`
with `h`, `k_B` exact SI values.

Theory checks:
* `boltzmann_from_entropy`: if `1/T = (k/2ε)·ln((1−p)/p)` then
  `exp(−2ε/(kT)) = p/(1−p)` (Boltzmann ratio recovered);
* `negative_T_inversion`: for `ΔE > 0`, `T < 0` ⟹ `exp(−ΔE/(kT)) > 1`;
* `positive_T_normal`: `T > 0` ⟹ `exp(−ΔE/(kT)) < 1`;
* `ratio_100K`: `3·exp(−0.000682) > 2.997`;
* `brightness_example`: `(80 − 2.725)·0.0952 ∈ (7.3, 7.4)`.
-/

namespace WikiPhysics.SpinTemperature

def h : ℝ := 6.62607015e-34
def kB : ℝ := 1.380649e-23

axiom nu : ℝ
axiom nu_bounds : 1420405750.768 ≤ nu ∧ nu ≤ 1420405752.768

theorem tstar_bounds : 0.068168 < h * nu / kB ∧ h * nu / kB < 0.068169 := by
  obtain ⟨n1, n2⟩ := nu_bounds
  unfold h kB
  constructor
  · rw [lt_div_iff₀ (by norm_num)]; nlinarith
  · rw [div_lt_iff₀ (by norm_num)]; nlinarith

theorem boltzmann_from_entropy (k ε T p : ℝ) (hk : k ≠ 0) (hε : ε ≠ 0) (hT : T ≠ 0)
    (hp0 : 0 < p) (hp1 : p < 1)
    (h : 1 / T = k / (2 * ε) * Real.log ((1 - p) / p)) :
    Real.exp (-(2 * ε) / (k * T)) = p / (1 - p) := by
  have e : -(2 * ε) / (k * T) = -Real.log ((1 - p) / p) := by
    have : -(2 * ε) / (k * T) = -(2 * ε / k) * (1 / T) := by field_simp
    rw [this, h]; field_simp
  rw [e, Real.exp_neg, Real.exp_log (by apply div_pos <;> linarith)]
  rw [inv_div]

theorem negative_T_inversion (dE k T : ℝ) (hE : 0 < dE) (hk : 0 < k) (hT : T < 0) :
    1 < Real.exp (-dE / (k * T)) := by
  have hx : 0 < -dE / (k * T) := by
    apply div_pos_of_neg_of_neg (by linarith) (mul_neg_of_pos_of_neg hk hT)
  have := Real.add_one_le_exp (-dE / (k * T)); linarith

theorem positive_T_normal (dE k T : ℝ) (hE : 0 < dE) (hk : 0 < k) (hT : 0 < T) :
    Real.exp (-dE / (k * T)) < 1 := by
  have hx : -dE / (k * T) < 0 := div_neg_of_neg_of_pos (by linarith) (by positivity)
  have := Real.exp_lt_exp.mpr hx
  rwa [Real.exp_zero] at this

theorem ratio_100K : 2.997 < 3 * Real.exp (-0.000682) := by
  have := Real.add_one_le_exp (-0.000682 : ℝ); linarith

theorem brightness_example : 7.3 < (80 - 2.725 : ℝ) * 0.0952 ∧ (80 - 2.725 : ℝ) * 0.0952 < 7.4 := by
  norm_num

end WikiPhysics.SpinTemperature
