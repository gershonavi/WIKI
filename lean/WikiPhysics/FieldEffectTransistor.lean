import WikiPhysics.Basic

/-!
# Field-effect transistor (טרנזיסטור אפקט שדה)

Exact statements:
* `current_antideriv`: `k (u V - V²/2)` is the antiderivative of the channel charge `k (u - V)` (the integration step);
* `saturation`, `slope_zero`: at `V = u` the current is `k u²/2` and its slope vanishes; `sat_is_max`: it is the maximum;
* `ft_formula`: width and capacitance cancel in `g_m / (2π C_G)`; `jfet`: pinch-off voltage;
* `swing_limit`: `(k_B T / e) ln 10` at 300 K lies between 59.5 and 59.6 mV, from the exact SI constants.
* the worked numbers of the article.

No experimental axiom: the article compares the thermionic limit only with a rounded typical value (about 70 mV per
decade), for which no published error bar was looked up. Not checked: mobility and geometry (chosen for the example),
the factor `1 + C_d/C_ox`, the short-channel behaviour.
-/

namespace WikiPhysics.FieldEffectTransistor

noncomputable section

def I (k u V : ℝ) : ℝ := k * (u * V - V ^ 2 / 2)

theorem current_antideriv (k u V : ℝ) : HasDerivAt (I k u) (k * (u - V)) V := by
  have h1 : HasDerivAt (fun V : ℝ => u * V) u V := by simpa using (hasDerivAt_id V).const_mul u
  have h2 : HasDerivAt (fun V : ℝ => V ^ 2 / 2) V V := by
    have := (hasDerivAt_pow 2 V).div_const 2
    convert this using 1
    first | (simp; done) | (norm_num; done) | (push_cast; ring)
  exact (h1.sub h2).const_mul k

theorem slope_zero (k u : ℝ) : HasDerivAt (I k u) 0 u := by
  have := current_antideriv k u u
  simpa using this

theorem saturation (k u : ℝ) : I k u u = k * u ^ 2 / 2 := by unfold I; ring

theorem sat_is_max (k u V : ℝ) (hk : 0 ≤ k) : I k u V ≤ k * u ^ 2 / 2 := by
  have : k * u ^ 2 / 2 - I k u V = k * (u - V) ^ 2 / 2 := by unfold I; ring
  have h : 0 ≤ k * (u - V) ^ 2 / 2 := by positivity
  linarith

theorem ft_formula (μ C W L u p : ℝ) (hC : C ≠ 0) (hW : W ≠ 0) (hL : L ≠ 0) (hp : p ≠ 0) :
    (μ * C * W / L * u) / (2 * p * (2 / 3 * W * L * C)) = 3 / (4 * p) * (μ * u / L ^ 2) := by
  field_simp
  try ring

theorem jfet (ε q N a V : ℝ) (hε : ε ≠ 0) (hq : q ≠ 0) (hN : N ≠ 0) (h : 2 * ε * V / (q * N) = a ^ 2) :
    V = q * N * a ^ 2 / (2 * ε) := by
  rw [← h]
  field_simp

/-! ## The thermionic limit -/

theorem log10_bounds : (2.3024 : ℝ) < Real.log 10 ∧ Real.log 10 < (2.3027 : ℝ) := by
  have h : 3 * Real.log 10 = 10 * Real.log 2 - Real.log (128 / 125) := by
    have e1 : 3 * Real.log 10 = Real.log ((10 : ℝ) ^ 3) := by rw [Real.log_pow]; norm_num
    have e2 : 10 * Real.log 2 = Real.log ((2 : ℝ) ^ 10) := by rw [Real.log_pow]; norm_num
    rw [e1, e2, ← Real.log_div (by norm_num) (by norm_num)]
    norm_num
  have a := Real.log_two_gt_d9
  have b := Real.log_two_lt_d9
  have c1 := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 128 / 125 by norm_num)
  have c2 := Real.one_sub_inv_le_log_of_pos (show (0 : ℝ) < 128 / 125 by norm_num)
  norm_num at c1 c2
  constructor <;> linarith

/-- mV per decade at temperature `T` -/
def swing (T : ℝ) : ℝ := kB * T / e * Real.log 10 * 1000

theorem swing_limit : (59.5 : ℝ) < swing 300 ∧ swing 300 < (59.6 : ℝ) := by
  obtain ⟨a, b⟩ := log10_bounds
  have h1 : (25.851 : ℝ) < kB * 300 / e * 1000 := by unfold kB e; norm_num
  have h2 : kB * 300 / e * 1000 < (25.853 : ℝ) := by unfold kB e; norm_num
  have r : swing 300 = kB * 300 / e * 1000 * Real.log 10 := by unfold swing; ring
  rw [r]
  constructor <;> nlinarith

/-! ## Worked numbers -/

def Cox : ℝ := 3.9 * 8.854e-12 / 1e-8

theorem ex1 : (3.45e-3 : ℝ) < Cox ∧ Cox < (3.46e-3 : ℝ) ∧ (2.15e16 : ℝ) < Cox / e ∧ Cox / e < (2.16e16 : ℝ) := by
  unfold Cox e; norm_num

theorem ex2 : (1.726 : ℝ) < 0.05 * Cox * 10 * 1000 ∧ 0.05 * Cox * 10 * 1000 < (1.727 : ℝ) := by
  unfold Cox; norm_num

theorem ex2_currents : (0.1639 : ℝ) < I 1.7265 1 0.1 ∧ I 1.7265 1 0.1 < (0.1641 : ℝ) ∧
    (0.863 : ℝ) < I 1.7265 1 1 ∧ I 1.7265 1 1 < (0.864 : ℝ) ∧ I 1.7265 2 2 = 4 * I 1.7265 1 1 := by
  unfold I; norm_num

theorem ex3 : (8.6 : ℝ) < 1.7265 * 5 ∧ (1.7265 * 5 : ℝ) < (8.7 : ℝ) ∧ (5.6 : ℝ) < 10 - 0.8633 * 5 := by norm_num

theorem ex4 : (7.7 : ℝ) < e * 1e22 * (1e-6) ^ 2 / (2 * (11.7 * 8.854e-12)) ∧
    e * 1e22 * (1e-6) ^ 2 / (2 * (11.7 * 8.854e-12)) < (7.8 : ℝ) := by unfold e; norm_num

theorem power : (1e9 * 0.01 * 3e9 * (1e-15 * 0.8 ^ 2) : ℝ) = 19.2 := by norm_num

end

end WikiPhysics.FieldEffectTransistor
