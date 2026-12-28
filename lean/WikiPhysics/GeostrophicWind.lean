import WikiPhysics.Basic

/-!
# Geostrophic wind (רוח גאוסטרופית)

* The balance, its direction along the isobars, zero divergence for constant `f`.
* A parcel released from rest: `u = u_g(1 − cos ft)`, `v = u_g sin ft` solve the equations (cycloid).
* Gradient wind: the root for a low, weaker than geostrophic; around a high a real solution needs `V_g ≤ fR/4`.
* Linear friction: angle and speed. Worked numbers at 45° and for the Gulf Stream.

**No experimental axiom**: the pressure gradients are round illustrative numbers. `sin 45° = √2/2` is used exactly;
`sin 36° = 0.5878` is a table value.
-/

namespace WikiPhysics.GeostrophicWind

open Real

noncomputable section

theorem along_isobars (ρ f px py : ℝ) : (-(1 / (ρ * f)) * py) * px + (1 / (ρ * f) * px) * py = 0 := by ring
theorem no_divergence (ρ f pxy : ℝ) : -(1 / (ρ * f)) * pxy + 1 / (ρ * f) * pxy = 0 := by ring

/-- Coriolis parameter at 45° -/
def f45 : ℝ := 2 * 7.2921e-5 * (√2 / 2)
theorem f45_value : 1.0311e-4 < f45 ∧ f45 < 1.0315e-4 := by
  have h1 : (1.4141 : ℝ) < √2 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
  have h2 : √2 < (1.4143 : ℝ) := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  unfold f45
  constructor <;> norm_num at h1 h2 ⊢ <;> linarith
theorem wind_example : 10.7 < 400 / 3e5 / (1.2 * f45) ∧ 400 / 3e5 / (1.2 * f45) < 10.8 := by
  have h := f45_value
  have hp : 0 < 1.2 * f45 := by linarith [h.1]
  constructor
  · rw [lt_div_iff₀ hp]; norm_num at h ⊢; linarith [h.2]
  · rw [div_lt_iff₀ hp]; norm_num at h ⊢; linarith [h.1]
theorem jet_example : 38 < 9.81 * 4e-4 / f45 ∧ 9.81 * 4e-4 / f45 < 38.1 := by
  have h := f45_value
  have hp : 0 < f45 := by linarith [h.1]
  constructor
  · rw [lt_div_iff₀ hp]; norm_num at h ⊢; linarith [h.2]
  · rw [div_lt_iff₀ hp]; norm_num at h ⊢; linarith [h.1]
theorem gulf_stream : |(9.81e-5 : ℝ) / (2 * 7.2921e-5 * 0.5878) - 1.144| < 0.001 := by
  rw [abs_lt]; constructor <;> norm_num

/-! ## Release from rest -/

theorem parcel_u (ug f t : ℝ) :
    HasDerivAt (fun s => ug * (1 - Real.cos (f * s))) (f * (ug * Real.sin (f * t))) t := by
  have h1 : HasDerivAt (fun s : ℝ => f * s) f t := by simpa using (hasDerivAt_id t).const_mul f
  have h := (h1.cos.const_sub 1).const_mul ug
  convert h using 1
  ring
theorem parcel_v (ug f t : ℝ) :
    HasDerivAt (fun s => ug * Real.sin (f * s)) (f * (ug - ug * (1 - Real.cos (f * t)))) t := by
  have h1 : HasDerivAt (fun s : ℝ => f * s) f t := by simpa using (hasDerivAt_id t).const_mul f
  have h := h1.sin.const_mul ug
  convert h using 1
  ring
theorem max_speed (ug : ℝ) : ug * (1 - Real.cos π) = 2 * ug := by rw [Real.cos_pi]; ring

/-! ## Curved flow (`b = fR`) -/

def low (b g : ℝ) : ℝ := -(b / 2) + √((b / 2) ^ 2 + b * g)
theorem low_solves (b g : ℝ) (hb : 0 ≤ b) (hg : 0 ≤ g) : low b g ^ 2 + b * low b g = b * g := by
  have h := Real.sq_sqrt (show 0 ≤ (b / 2) ^ 2 + b * g by positivity)
  unfold low
  linear_combination h
/-- weaker than geostrophic -/
theorem low_weaker (b g V : ℝ) (hb : 0 < b) (h : V ^ 2 + b * V = b * g) : V ≤ g := by
  by_contra hc
  push_neg at hc
  nlinarith [mul_pos hb (sub_pos.mpr hc), sq_nonneg V]
theorem low_example (V : ℝ) (hV : 0 < V) (h : V ^ 2 + 51.6 * V = 51.6 * 20) : 15.3 < V ∧ V < 15.5 := by
  constructor <;> nlinarith
/-- a high needs a weak pressure gradient -/
theorem high_limit (b g V : ℝ) (hb : 0 < b) (h : b * V - V ^ 2 = b * g) : g ≤ b / 4 := by
  have : b * g ≤ b * (b / 4) := by nlinarith [sq_nonneg (V - b / 2)]
  exact le_of_mul_le_mul_left this hb

/-! ## Friction -/

/-- components of the balance: along the wind `k V = P sin α`, across `f V = P cos α`, `P = f V_g` -/
theorem friction_speed (k f V Vg sa ca : ℝ) (hf : f ≠ 0) (h : f * V = f * Vg * ca) : V = Vg * ca := by
  have : f * V = f * (Vg * ca) := by linarith
  exact mul_left_cancel₀ hf this
theorem friction_angle (k f V P sa ca : ℝ) (hV : V ≠ 0) (hf : f ≠ 0) (hP : P ≠ 0) (hc : ca ≠ 0)
    (h1 : k * V = P * sa) (h2 : f * V = P * ca) : sa / ca = k / f := by
  rw [div_eq_div_iff hc hf]
  have : P * V * (sa * f) = P * V * (k * ca) := by linear_combination (-(f * V)) * h1 + (k * V) * h2
  exact mul_left_cancel₀ (mul_ne_zero hP hV) this

theorem rossby : (10 : ℝ) / (1e-4 * 1e6) = 0.1 ∧ (80 : ℝ) / (1e-4 * 100) = 8000 := by norm_num

end

end WikiPhysics.GeostrophicWind
