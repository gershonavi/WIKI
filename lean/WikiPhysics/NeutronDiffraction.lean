import WikiPhysics.Basic

/-!
# Neutron diffraction — עקיפת נייטרונים

Checks of the worked numbers in the article.

* `speed_1A`, `tof_1A`: a 1 Å neutron moves at h/(m_n λ) ≈ 3956 m/s and needs ≈ 2.528 ms for 10 m.
* `tof_d2_90deg`: in time-of-flight diffraction a detector at 2θ = 90° sees d = 2 Å at
  λ = 2d sin 45° = 2√2 Å, i.e. after 7.149–7.150 ms over a 10 m flight path.
* `nacl_phase_odd`, `nacl_phase_even`: with Na at the origin and Cl at (½,0,0), the phase factor of Cl is
  cos(3π) = −1 for (111) and cos(2π) = 1 for (200), so F = 4(b_Na ∓ b_Cl).
* `nacl_ratio`: |F₁₁₁|²/|F₂₀₀|² for neutrons (b_Na = 3.63 fm, b_Cl = 9.577 fm) is 0.2027–0.2028,
  against 9/196 ≈ 0.046 for X-rays with f = Z.
* `null_HD_within_bar`: for every b_H and b_D inside their published bars (−3.7406(11) fm,
  6.671(4) fm) the H/D atom fraction with zero mean scattering length, −b_H/(b_D − b_H), lies between
  0.3590 and 0.3595.
* `null_water`: with the nominal b_O = 5.803 fm, H₂O/D₂O mixtures have zero scattering length at a
  D₂O fraction between 0.0805 and 0.0807.
* `magnetic_length`: γ_n r_e/2 = 2.695 fm per Bohr magneton; 5 μ_B (Mn²⁺) gives 13.48 fm at Q = 0.
* `mno_angles`: for MnO (a = 4.445 Å, λ = 1.5 Å) sin θ is 0.1461–0.1462 for the magnetic
  (½ ½ ½) peak (d = 2a/√3) and 0.2922–0.2923 for the nuclear (111) peak (d = a/√3).
* `strain_example`: at θ = 45° a peak shift Δθ = 0.005° means ε = cot θ·Δθ ≈ 8.73·10⁻⁵, about 18.3 MPa
  in steel (E = 210 GPa).

Experimental axioms: b_H and b_D with their published bars (the values quoted in the English
article). They are not derived from a theory here; the theorem propagates the bars into the null
mixture. b_Na, b_Cl, b_O, the MnO lattice constant, γ_n and E(steel) are nominal values written as
definitions.
-/

namespace WikiPhysics.NeutronDiffraction

noncomputable section

open Real

/-- Neutron mass (CODATA 2018 digits), kg. -/
def m_n : ℝ := 1.67492749804e-27

theorem speed_1A : (3956.0 : ℝ) < h / (m_n * 1e-10) ∧ h / (m_n * 1e-10) < 3956.1 := by
  unfold h m_n; constructor <;> norm_num

theorem tof_1A : (2.5277e-3 : ℝ) < m_n * 1e-10 * 10 / h ∧ m_n * 1e-10 * 10 / h < 2.5278e-3 := by
  unfold h m_n; constructor <;> norm_num

theorem sqrt2_bounds : (1.41421 : ℝ) < Real.sqrt 2 ∧ Real.sqrt 2 < 1.41422 := by
  constructor
  · rw [Real.lt_sqrt (by norm_num)]; norm_num
  · rw [Real.sqrt_lt' (by norm_num)]; norm_num

theorem tof_d2_90deg :
    (7.149e-3 : ℝ) < m_n * (2 * 2 * Real.sin (π / 4) * 1e-10) * 10 / h ∧
      m_n * (2 * 2 * Real.sin (π / 4) * 1e-10) * 10 / h < 7.150e-3 := by
  rw [Real.sin_pi_div_four]
  obtain ⟨s1, s2⟩ := sqrt2_bounds
  have hh : (0 : ℝ) < h := by unfold h; norm_num
  constructor
  · rw [lt_div_iff₀ hh]; unfold m_n h; nlinarith
  · rw [div_lt_iff₀ hh]; unfold m_n h; nlinarith

theorem nacl_phase_odd (bNa bCl : ℝ) : 4 * (bNa + bCl * Real.cos (3 * π)) = 4 * (bNa - bCl) := by
  have : 3 * π = π + 2 * π := by ring
  rw [this, Real.cos_add_two_pi, Real.cos_pi]; ring

theorem nacl_phase_even (bNa bCl : ℝ) : 4 * (bNa + bCl * Real.cos (2 * π)) = 4 * (bNa + bCl) := by
  rw [Real.cos_two_pi]; ring

def bNa : ℝ := 3.63
def bCl : ℝ := 9.577

theorem nacl_ratio :
    (0.2027 : ℝ) < (4 * (bNa - bCl)) ^ 2 / (4 * (bNa + bCl)) ^ 2 ∧
      (4 * (bNa - bCl)) ^ 2 / (4 * (bNa + bCl)) ^ 2 < 0.2028 ∧
      ((4 : ℝ) * (11 - 17)) ^ 2 / (4 * (11 + 17)) ^ 2 = 9 / 196 := by
  unfold bNa bCl
  refine ⟨by norm_num, by norm_num, by norm_num⟩

/-- Coherent scattering length of ¹H, fm (published bar −3.7406(11)). -/
axiom b_H : ℝ
axiom b_H_measured : (pm (-3.7406) 0.0011).mem b_H
/-- Coherent scattering length of ²H, fm (published bar 6.671(4)). -/
axiom b_D : ℝ
axiom b_D_measured : (pm 6.671 0.004).mem b_D

theorem null_HD_within_bar :
    (0.3590 : ℝ) < -b_H / (b_D - b_H) ∧ -b_H / (b_D - b_H) < 0.3595 := by
  obtain ⟨h1, h2⟩ := b_H_measured
  obtain ⟨d1, d2⟩ := b_D_measured
  norm_num at h1 h2 d1 d2
  have hpos : (0 : ℝ) < b_D - b_H := by linarith
  constructor
  · rw [lt_div_iff₀ hpos]; linarith
  · rw [div_lt_iff₀ hpos]; linarith

def bO : ℝ := 5.803

theorem null_water :
    (0.0805 : ℝ) < -(2 * (-3.7406) + bO) / ((2 * 6.671 + bO) - (2 * (-3.7406) + bO)) ∧
      -(2 * (-3.7406) + bO) / ((2 * 6.671 + bO) - (2 * (-3.7406) + bO)) < (0.0807 : ℝ) := by
  unfold bO; constructor <;> norm_num

def gamma_n : ℝ := 1.91304
def r_e : ℝ := 2.8179403262

theorem magnetic_length :
    (2.6954 : ℝ) < gamma_n * r_e / 2 ∧ gamma_n * r_e / 2 < 2.6955 ∧
      (13.47 : ℝ) < gamma_n * r_e / 2 * 5 ∧ gamma_n * r_e / 2 * 5 < 13.48 := by
  unfold gamma_n r_e
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩

theorem sqrt3_bounds : (1.73205 : ℝ) < Real.sqrt 3 ∧ Real.sqrt 3 < 1.73206 := by
  constructor
  · rw [Real.lt_sqrt (by norm_num)]; norm_num
  · rw [Real.sqrt_lt' (by norm_num)]; norm_num

/-- sin θ = λ/(2d) with d = 2a/√3 (magnetic) and d = a/√3 (nuclear), a = 4.445 Å, λ = 1.5 Å. -/
theorem mno_angles :
    (0.1461 : ℝ) < 1.5 * Real.sqrt 3 / (4 * 4.445) ∧ 1.5 * Real.sqrt 3 / (4 * 4.445) < (0.1462 : ℝ) ∧
      (0.2922 : ℝ) < 1.5 * Real.sqrt 3 / (2 * 4.445) ∧ 1.5 * Real.sqrt 3 / (2 * 4.445) < (0.2923 : ℝ) := by
  obtain ⟨s1, s2⟩ := sqrt3_bounds
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [lt_div_iff₀ (by norm_num)]; linarith
  · rw [div_lt_iff₀ (by norm_num)]; linarith
  · rw [lt_div_iff₀ (by norm_num)]; linarith
  · rw [div_lt_iff₀ (by norm_num)]; linarith

theorem strain_example :
    (8.72e-5 : ℝ) < 1 * (0.005 * π / 180) ∧ 1 * (0.005 * π / 180) < 8.73e-5 ∧
      (18.3e6 : ℝ) < 210e9 * (1 * (0.005 * π / 180)) ∧ 210e9 * (1 * (0.005 * π / 180)) < 18.4e6 := by
  have p1 := Real.pi_gt_d4
  have p2 := Real.pi_lt_d4
  refine ⟨by linarith, by linarith, by linarith, by linarith⟩

end

end WikiPhysics.NeutronDiffraction
