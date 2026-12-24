import WikiPhysics.Basic

/-!
# Audio frequency — the speed of sound at 20 °C and the wavelengths of audible sound

The audible range 20 Hz – 20 kHz corresponds to wavelengths λ = v/f. The speed of sound in
an ideal gas is v = √(γRT/M) (Laplace); Newton's isothermal value √(RT/M) is too small.

* Data taken as given: R = 8.314462618 J/(mol K), T = 293.15 K, M = 0.0289647 kg/mol
  (dry air), γ = 1.4.
* Experimental axiom: speed of sound in dry air at 20 °C, 343.2 m/s, with *our* bar ± 0.5.
* `laplace_within`: the adiabatic (Laplace) formula lies inside the bar;
* `newton_excluded`: the isothermal (Newton) formula is far outside it;
* `wavelengths` (propagation only): every speed in the bar gives 17.13–17.19 m at 20 Hz
  and 17.13–17.19 mm at 20 kHz.
-/

namespace WikiPhysics.AudioFrequency

def Rgas : ℝ := 8.314462618
def T : ℝ := 293.15
def M : ℝ := 0.0289647

noncomputable def vSound (gam : ℝ) : ℝ := Real.sqrt (gam * Rgas * T / M)

def vBar : Bar := ⟨342.7, 343.7⟩
axiom vMeasured : ℝ
axiom vMeasured_mem : vBar.mem vMeasured

theorem laplace_within : vBar.mem (vSound 1.4) := by
  unfold vBar vSound Rgas T M
  constructor
  · apply le_of_lt
    rw [Real.lt_sqrt (by norm_num)]
    norm_num
  · apply le_of_lt
    rw [Real.sqrt_lt' (by norm_num)]
    norm_num

theorem newton_excluded : ¬ vBar.mem (vSound 1) := by
  have h : vSound 1 < 342.7 := by
    unfold vSound Rgas T M
    rw [Real.sqrt_lt' (by norm_num)]
    norm_num
  unfold vBar
  rintro ⟨h1, -⟩
  linarith

theorem wavelengths (v : ℝ) (hv : vBar.mem v) :
    (17.13 < v / 20 ∧ v / 20 < 17.19) ∧ (0.01713 < v / 20000 ∧ v / 20000 < 0.01719) := by
  obtain ⟨h1, h2⟩ := hv
  norm_num [vBar] at h1 h2
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> linarith

end WikiPhysics.AudioFrequency
