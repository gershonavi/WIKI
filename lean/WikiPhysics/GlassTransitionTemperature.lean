import WikiPhysics.Basic

/-!
# Glass transition temperature (טמפרטורת מעבר זכוכית)

* The WLF equation from Doolittle's free-volume law (algebra), with the free-volume fraction 0.025.
* Shift of `T_g` per decade of cooling rate, relaxation times above `T_g`, fragility of polystyrene.
* Fox equation for plasticised PVC, Flory–Fox end-group shift, the 2/3 rule.
* Kauzmann temperature: the entropy difference vanishes exactly at `T_m exp(−ΔS/Δc)`.

**No experimental axiom**: the values of `T_g` depend on the cooling rate and are quoted in the article as
approximate; the WLF constants 17.44 and 51.6 K are the published "universal" fit parameters and are used
as inputs. The glycerol numbers are rounded averages.
-/

namespace WikiPhysics.GlassTransitionTemperature

open Real

noncomputable section

theorem maxwell_time : 33 < (1e12 : ℝ) / 3e10 ∧ (1e12 : ℝ) / 3e10 < 34 := by constructor <;> norm_num

/-- free volume `f = fg + α x` : `1/f − 1/fg = −(1/fg) x/(fg/α + x)` -/
theorem doolittle_wlf (fg α x : ℝ) (hf : fg ≠ 0) (ha : α ≠ 0) (h : fg + α * x ≠ 0) :
    1 / (fg + α * x) - 1 / fg = -(1 / fg) * (x / (fg / α + x)) := by
  have h2 : fg / α + x ≠ 0 := by
    intro hc
    apply h
    have : fg + α * x = α * (fg / α + x) := by field_simp
    rw [this, hc, mul_zero]
  have e : fg / α + x = (fg + α * x) / α := by field_simp
  rw [e]
  field_simp
  ring
/-- `ln 10 = 2.302585` -/
theorem free_volume : |1 / (2.302585 * (17.44 : ℝ)) - 0.0249| < 0.0001 := by rw [abs_lt]; constructor <;> norm_num

def wlf (x : ℝ) : ℝ := -(17.44 * x) / (51.6 + x)
theorem twenty_above : |wlf 20 + 4.87| < 0.005 := by unfold wlf; rw [abs_lt]; constructor <;> norm_num
/-- slope at `T_g` -/
theorem wlf_slope : HasDerivAt wlf (-(17.44 / 51.6)) 0 := by
  have h1 : HasDerivAt (fun x : ℝ => -(17.44 * x)) (-(17.44 * 1)) 0 := ((hasDerivAt_id (0:ℝ)).const_mul 17.44).neg
  have h2 : HasDerivAt (fun x : ℝ => 51.6 + x) 1 0 := (hasDerivAt_id (0:ℝ)).const_add 51.6
  have h := h1.div h2 (by norm_num)
  have e : wlf = fun x : ℝ => -(17.44 * x) / (51.6 + x) := rfl
  rw [e]
  convert h using 1
  norm_num
theorem per_decade : |(51.6 : ℝ) / 17.44 - 2.96| < 0.01 := by rw [abs_lt]; constructor <;> norm_num
/-- exact shift that makes `τ` ten times shorter: `x = C₂/(C₁ − 1)` -/
theorem exact_decade : wlf (51.6 / 16.44) = -1 := by unfold wlf; norm_num
theorem fragility : |17.44 * (368 : ℝ) / 51.6 - 124| < 0.5 := by rw [abs_lt]; constructor <;> norm_num

/-! ## Mixtures -/

def fox (w1 T1 T2 : ℝ) : ℝ := 1 / (w1 / T1 + (1 - w1) / T2)
theorem soft_pvc : |fox 0.7 353 188 - 279.4| < 0.1 := by unfold fox; rw [abs_lt]; constructor <;> norm_num
/-- the mixture lies between its components -/
theorem fox_between (w a b : ℝ) (hw0 : 0 ≤ w) (hw1 : w ≤ 1) (ha : 0 < a) (hab : a ≤ b) :
    a ≤ fox w b a ∧ fox w b a ≤ b := by
  have hb : 0 < b := lt_of_lt_of_le ha hab
  have hi : 1 / b ≤ 1 / a := one_div_le_one_div_of_le ha hab
  have e : w / b + (1 - w) / a = 1 / a - w * (1 / a - 1 / b) := by ring
  have lo : 1 / b ≤ w / b + (1 - w) / a := by rw [e]; nlinarith
  have up : w / b + (1 - w) / a ≤ 1 / a := by rw [e]; nlinarith
  have pos : 0 < w / b + (1 - w) / a := lt_of_lt_of_le (by positivity) lo
  unfold fox
  constructor
  · rw [le_div_iff₀ pos]
    calc a * (w / b + (1 - w) / a) ≤ a * (1 / a) := mul_le_mul_of_nonneg_left up ha.le
      _ = 1 := by field_simp
  · rw [div_le_iff₀ pos]
    calc (1 : ℝ) = b * (1 / b) := by field_simp
      _ ≤ b * (w / b + (1 - w) / a) := mul_le_mul_of_nonneg_left lo hb.le
theorem flory_fox : (1e5 : ℝ) / 1e4 = 10 := by norm_num
theorem two_thirds : |(1473 : ℝ) / 1986 - 0.74| < 0.005 ∧ |(368 : ℝ) / 513 - 0.72| < 0.005 := by
  constructor <;> rw [abs_lt] <;> constructor <;> norm_num

/-! ## Kauzmann -/

def dS (Sm dc Tm T : ℝ) : ℝ := Sm - dc * Real.log (Tm / T)
theorem kauzmann (Sm dc Tm : ℝ) (hc : dc ≠ 0) (hT : Tm ≠ 0) :
    dS Sm dc Tm (Tm * Real.exp (-(Sm / dc))) = 0 := by
  unfold dS
  have he := (Real.exp_pos (-(Sm / dc))).ne'
  have e : Tm / (Tm * Real.exp (-(Sm / dc))) = Real.exp (Sm / dc) := by
    rw [Real.exp_neg]; field_simp
  rw [e, Real.log_exp]
  field_simp
  ring

end

end WikiPhysics.GlassTransitionTemperature
