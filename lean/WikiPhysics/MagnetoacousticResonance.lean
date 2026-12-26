import Mathlib

/-!
# Magnetoacoustic (geometric, Pippard) resonance

Theory: absorption maxima at 2 r_c = (n + γ) λ with r_c = ħ k_F/(e B),
so 1/B_n = (n + γ) e λ /(2 ħ k_F) and the period is Δ(1/B) = e λ /(2 ħ k_F).

Worked example (article): copper, free-electron k_F = 1.36e10 m^-1,
longitudinal sound 4760 m/s at 50 MHz.

No experimental axiom: the free-electron k_F and the sound speed are
textbook inputs, and the checks are arithmetic consequences of the formulas.
-/

namespace WikiPhysics.MagnetoacousticResonance

noncomputable section

def e : ℝ := 1.602176634e-19
def hbar : ℝ := 1.054571817e-34

/-- sound wavelength -/
def wavelength (s f : ℝ) : ℝ := s / f

/-- period of the oscillations in 1/B -/
def period (lam kF : ℝ) : ℝ := e * lam / (2 * hbar * kF)

/-- cyclotron radius -/
def rc (kF B : ℝ) : ℝ := hbar * kF / (e * B)

theorem wavelength_Cu : wavelength 4760 50e6 = 9.52e-5 := by
  unfold wavelength; norm_num

/-- the resonance condition 2 r_c = n λ holds exactly at 1/B = n · period -/
theorem resonance_iff (lam kF B n : ℝ) (hl : lam ≠ 0) (hk : kF ≠ 0) (hB : B ≠ 0) :
    2 * rc kF B = n * lam ↔ 1 / B = n * period lam kF := by
  unfold rc period
  have he : e ≠ 0 := by unfold e; norm_num
  have hh : hbar ≠ 0 := by unfold hbar; norm_num
  constructor
  · intro h
    field_simp
    field_simp at h
    linear_combination h
  · intro h
    field_simp
    field_simp at h
    linear_combination h

/-- copper at 50 MHz: Δ(1/B) ≈ 5.32 T^-1 -/
theorem period_Cu : 5.30 < period 9.52e-5 1.36e10 ∧ period 9.52e-5 1.36e10 < 5.34 := by
  unfold period e hbar
  constructor
  · rw [lt_div_iff₀ (by norm_num)]; norm_num
  · rw [div_lt_iff₀ (by norm_num)]; norm_num

/-- at 0.1 T the orbit diameter is about 1.88 wavelengths -/
theorem diameter_ratio : 1.87 < 2 * rc 1.36e10 0.1 / 9.52e-5 ∧ 2 * rc 1.36e10 0.1 / 9.52e-5 < 1.89 := by
  unfold rc e hbar
  constructor <;> norm_num

/-- the period is proportional to λ: doubling the frequency halves it -/
theorem period_halves (s f kF : ℝ) (hf : f ≠ 0) :
    period (wavelength s (2 * f)) kF = period (wavelength s f) kF / 2 := by
  unfold period wavelength
  rw [div_div, div_div]
  rw [show s / (2 * f) = (s / f) / 2 by field_simp]
  ring

end

end WikiPhysics.MagnetoacousticResonance
