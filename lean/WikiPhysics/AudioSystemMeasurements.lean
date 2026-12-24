import WikiPhysics.Basic

/-!
# Audio system measurements — Johnson noise sets the floor of a microphone preamplifier

The thermal (Johnson–Nyquist) noise of a resistance R at temperature T in bandwidth B has
mean-square voltage ⟨v²⟩ = 4 k_B T R B. Johnson-noise thermometry measures exactly this
quantity, and in 2017 gave the Boltzmann constant k_B = 1.380 649 7(37) × 10⁻²³ J/K.

* Experimental axiom: k_B from Johnson-noise thermometry, with *our* bar
  1.3806457–1.3806537 × 10⁻²³ J/K (about ± 3 ppm around the measured value).
* `si_k_within`: the exact SI value k = 1.380649 × 10⁻²³ (Basic.lean) lies inside the bar;
* `factor_two_excluded`: a noise formula with 2 instead of 4 would make the same
  measurement imply 2k, which is far outside the bar;
* `ein_bounds` (propagation only): for every k in the bar, a 150 Ω source at 290 K in a
  20 kHz band has ⟨v²⟩ between 4.8046 and 4.8048 × 10⁻¹⁴ V² (≈ 0.219 µV, −131.0 dBu).
-/

namespace WikiPhysics.AudioSystemMeasurements

def kBar : Bar := ⟨1.3806457e-23, 1.3806537e-23⟩
axiom kJNT : ℝ
axiom kJNT_measured : kBar.mem kJNT

theorem si_k_within : kBar.mem kB := by
  unfold kBar kB
  constructor <;> norm_num

theorem factor_two_excluded : ¬ kBar.mem (2 * kB) := by
  unfold kBar kB
  rintro ⟨-, h⟩; norm_num at h

/-- Mean-square Johnson noise voltage. -/
def vSq (k T R B : ℝ) : ℝ := 4 * k * T * R * B

theorem ein_bounds (k : ℝ) (hk : kBar.mem k) :
    4.8046e-14 < vSq k 290 150 20000 ∧ vSq k 290 150 20000 < 4.8048e-14 := by
  obtain ⟨h1, h2⟩ := hk
  norm_num [kBar] at h1 h2
  unfold vSq
  constructor <;> nlinarith

end WikiPhysics.AudioSystemMeasurements
