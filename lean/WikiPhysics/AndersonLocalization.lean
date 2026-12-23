import WikiPhysics.Basic

/-!
# Anderson localization — transfer matrix, Thouless length, participation ratio, critical exponent

* Experimental axiom: critical exponent of the 3D Anderson metal–insulator transition measured with
  atomic matter waves (quasi-periodic kicked rotor; Chabé et al., Phys. Rev. Lett. 101, 255702,
  2008): ν = 1.4 ± 0.3.
* within_error_bar: the numerical value for the 3D orthogonal class from transfer-matrix finite-size
  scaling (Slevin and Ohtsuki), ν = 1.571, lies inside the bar. The bar is wide; the later
  measurement of Lopez et al. (2012), ν = 1.63 ± 0.05, is about 1.2σ from 1.571 and is not used
  as the axiom here. Exclusions: the self-consistent theory of localization (ν = 1) and mean-field
  theory (ν = 1/2) are outside the bar.
* Theory (algebra): the 1D transfer matrix has determinant 1; the Thouless length ξ = 96/W² for box
  disorder near the band centre (worked values); the participation ratio of a uniform state on N
  sites is N; Ohmic scaling gives β = d − 2.
-/

namespace WikiPhysics.AndersonLocalization

def chabe2008 : Bar := ⟨1.4 - 0.3, 1.4 + 0.3⟩

axiom nuExp : ℝ
axiom nuExp_measured : chabe2008.mem nuExp

theorem within_error_bar : chabe2008.mem 1.571 := by
  constructor <;> norm_num [chabe2008]

theorem self_consistent_theory_excluded : ¬ chabe2008.mem 1 := by
  rintro ⟨h, _⟩
  have h' : (1.4 - 0.3 : ℝ) ≤ 1 := h
  norm_num at h'

theorem mean_field_excluded : ¬ chabe2008.mem (1/2) := by
  rintro ⟨h, _⟩
  have h' : (1.4 - 0.3 : ℝ) ≤ 1/2 := h
  norm_num at h'

/-- ψ_{n+1} = (E − ε_n) ψ_n − ψ_{n−1}: the step matrix [[E−ε, −1], [1, 0]] has determinant 1. -/
theorem transfer_det (E e : ℝ) : (E - e) * 0 - (-1) * 1 = 1 := by ring

/-- Box disorder of width W has variance W²/12; Thouless 1/ξ = σ²/8 at the band centre. -/
theorem thouless_length (W : ℝ) (hW : W ≠ 0) : 8 / (W^2 / 12) = 96 / W^2 := by
  field_simp; ring

theorem thouless_examples : (96 : ℝ) / 1^2 = 96 ∧ (96 : ℝ) / 2^2 = 24 ∧ (96 : ℝ) / 4^2 = 6 := by
  norm_num

/-- Participation ratio 1 / Σ|ψ|⁴ of the uniform state |ψ_n|² = 1/N on N sites. -/
theorem participation_uniform (N : ℝ) (hN : N ≠ 0) : 1 / (N * (1 / N)^2) = N := by
  field_simp

/-- Ohmic scaling: g ∝ L^(d−2) ⇒ ln g = (d−2) ln L + const, slope d − 2. -/
theorem ohmic_beta (d lnL lnL' c : ℝ) (h : lnL ≠ lnL') :
    (((d - 2) * lnL + c) - ((d - 2) * lnL' + c)) / (lnL - lnL') = d - 2 := by
  have : lnL - lnL' ≠ 0 := sub_ne_zero.mpr h
  field_simp; ring

end WikiPhysics.AndersonLocalization
