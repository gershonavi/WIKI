import WikiPhysics.Basic

/-!
# Bose–Einstein correlations (מתאמי בוז–איינשטיין)

Experimental inputs (axioms):
* Hanbury Brown & Twiss 1956 (Nature 178, 1046): angular diameter of Sirius
  `0.0068″ ± 0.0005″ = 6.8 ± 0.5 mas`;
* Kervella et al. 2003 (A&A 408, 681), VLTI: limb-darkened diameter `6.039 ± 0.019 mas`.

Checks:
* `hbt_consistent_2sigma`: every value in the 1956 bar widened to 2σ (5.8–7.8 mas, our 2σ
  bar) contains the modern value, i.e. the first intensity-interferometry
  measurement agrees with the modern one at the 2σ level;
* `hbt_tension_1sigma`: at 1σ they do not overlap (the 1956 value is high by
  about 1.5σ) — stated honestly;
* exact: `|1 + e^{iφ}|² = 2 + 2cos φ` (two-path interference), so `C₂(0) = 2` for
  bosons and `0` for identical fermions, and the unpolarised spin-½ average
  `1 + ¼ρ² − ¾ρ² = 1 − ½ρ²`;
* the first zero of the uniform-disk correlation for Sirius at 443 nm,
  `d₀ = 1.2197 λ/θ`, lies between 18.4 m and 18.5 m (with the modern θ;
  1.2197 is the Bessel-zero ratio 3.8317/π, taken as input).
-/

namespace WikiPhysics.BoseEinsteinCorrelations

open WikiPhysics Complex

def hbt_bar : Bar := pm 6.8 0.5
def vlti_bar : Bar := pm 6.039 0.019
axiom thetaHBT : ℝ
axiom thetaHBT_in : hbt_bar.mem thetaHBT
axiom thetaVLTI : ℝ
axiom thetaVLTI_in : vlti_bar.mem thetaVLTI

/-- Our 2σ bar around the 1956 value. -/
def hbt2_bar : Bar := pm 6.8 1.0

theorem hbt_consistent_2sigma : hbt2_bar.mem thetaVLTI := by
  obtain ⟨a, b⟩ := thetaVLTI_in; simp only [vlti_bar, hbt2_bar, pm] at *
  constructor <;> linarith

theorem hbt_tension_1sigma : thetaVLTI < hbt_bar.lo := by
  have := thetaVLTI_in.2; simp only [vlti_bar, hbt_bar, pm] at *; linarith

/-- Two-path interference of identical particles. -/
theorem two_path (φ : ℝ) : Complex.normSq (1 + Complex.exp (φ * I)) = 2 + 2 * Real.cos φ := by
  rw [Complex.normSq_apply]
  simp only [Complex.add_re, Complex.add_im, Complex.one_re, Complex.one_im,
    Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
  nlinarith [Real.sin_sq_add_cos_sq φ]

theorem two_path_minus (φ : ℝ) : Complex.normSq (1 - Complex.exp (φ * I)) = 2 - 2 * Real.cos φ := by
  rw [Complex.normSq_apply]
  simp only [Complex.sub_re, Complex.sub_im, Complex.one_re, Complex.one_im,
    Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
  nlinarith [Real.sin_sq_add_cos_sq φ]

/-- At zero momentum difference: bunching (×2) for bosons, zero for fermions. -/
theorem bunching : (2 + 2 * Real.cos 0) / 2 = 2 ∧ (2 - 2 * Real.cos 0) / 2 = 0 := by
  simp; norm_num

/-- Spin-½ unpolarised average (¼ singlet, ¾ triplet). -/
theorem spin_half_average (ρ2 : ℝ) : 1 / 4 * (1 + ρ2) + 3 / 4 * (1 - ρ2) = 1 - ρ2 / 2 := by ring

/-- First zero of the Sirius correlation: `d₀ = 1.2197 · 443 nm / θ`, θ = 6.039 mas
`= 6.039 π / 648 000 000` rad. -/
theorem sirius_first_zero :
    (18.4:ℝ) < 1.2197 * 443e-9 / (6.039 * Real.pi / 648000000) ∧
    1.2197 * 443e-9 / (6.039 * Real.pi / 648000000) < 18.5 := by
  have p1 := Real.pi_gt_d2
  have p2 := Real.pi_lt_d2
  have hp : 0 < 6.039 * Real.pi / 648000000 := by positivity
  constructor
  · rw [lt_div_iff₀ hp]; nlinarith
  · rw [div_lt_iff₀ hp]; nlinarith

end WikiPhysics.BoseEinsteinCorrelations
