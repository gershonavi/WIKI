import WikiPhysics.Basic

/-!
# Conduction band — פס הולכה

* `mass_from_curvature`: for the tight-binding band E(k) = −2t cos(ka) the second derivative at the bottom is 2ta², so m* = ħ²/(2ta²).
* `peak_of_distribution`: √x e^{−x} written through its square, x e^{−2x}, is stationary at x = 1/2 (the maximum of the electron distribution at kT/2).
* `donor_scaling`: hydrogen with mass m*·m and permittivity ε: the binding energy scales as m*/ε²; `donor_GaAs`: about 5.5 meV.
* `doped_conductivity`, `cyclotron_field`: worked numbers.

**Experimental axioms**: the masses of silicon electrons from cyclotron resonance, m_l = 0.97 ± 0.02 and m_t = 0.19 ± 0.01 in units of the free
electron mass, published bars of G. Dresselhaus, A. F. Kip, C. Kittel, Phys. Rev. 98 (1955) 368 (abstract).
`free_electron_excluded`: the transverse mass is not 1. `dos_mass_cube`: (6 valleys) the cube of the density-of-states mass, 36 m_l m_t²,
lies between 1.10 and 1.43, and the value 1.06³ used in the article is inside.

**Not checked:** the integral that gives N_c, mobilities, electron affinities, the band structures themselves.
-/

namespace WikiPhysics.ConductionBand

noncomputable section

theorem mass_from_curvature (t a : ℝ) : HasDerivAt (fun k => 2 * t * a * Real.sin (k * a)) (2 * t * a ^ 2) 0 := by
  have h1 : HasDerivAt (fun k : ℝ => k * a) a 0 := by simpa using (hasDerivAt_id (0 : ℝ)).mul_const a
  have h2 := (h1.sin).const_mul (2 * t * a)
  convert h2 using 1
  simp; ring

theorem peak_of_distribution : HasDerivAt (fun x : ℝ => x * Real.exp (-(2 * x))) 0 (1 / 2) := by
  have h1 : HasDerivAt (fun x : ℝ => -(2 * x)) (-2) (1 / 2) := by
    simpa using ((hasDerivAt_id (1 / 2 : ℝ)).const_mul 2).neg
  have h2 := (hasDerivAt_id (1 / 2 : ℝ)).mul h1.exp
  convert h2 using 1
  simp only [id]
  ring

theorem donor_scaling (m q e0 k hb eps ms : ℝ) (he : eps ≠ 0) (h0 : e0 ≠ 0) (hh : hb ≠ 0) (hk : k ≠ 0) :
    (ms * m) * q ^ 4 / (k * (eps * e0) ^ 2 * hb ^ 2) = ms / eps ^ 2 * (m * q ^ 4 / (k * e0 ^ 2 * hb ^ 2)) := by
  first | (field_simp; done) | (field_simp; ring1)

theorem donor_GaAs : |13605.7 * 0.067 / 12.9 ^ 2 - (5.48 : ℝ)| < 0.01 := by rw [abs_lt]; constructor <;> norm_num

theorem doped_conductivity : |e * 1e16 * 1200 - (1.92 : ℝ)| < 0.01 := by unfold e; rw [abs_lt]; constructor <;> norm_num

axiom m_l : ℝ
/-- published: 0.97 ± 0.02 -/
axiom m_l_bar : (pm 0.97 0.02).mem m_l
axiom m_t : ℝ
/-- published: 0.19 ± 0.01 -/
axiom m_t_bar : (pm 0.19 0.01).mem m_t

theorem free_electron_excluded : m_t < 1 := by
  obtain ⟨_, h⟩ := m_t_bar
  have : (0.19 + 0.01 : ℝ) < 1 := by norm_num
  exact lt_of_le_of_lt h this

theorem dos_mass_cube : (1.10 : ℝ) < 36 * m_l * m_t ^ 2 ∧ 36 * m_l * m_t ^ 2 < (1.43 : ℝ) := by
  obtain ⟨a, b⟩ := m_l_bar
  obtain ⟨p, q⟩ := m_t_bar
  have a' : (0.95 : ℝ) ≤ m_l := by have : (0.97 - 0.02 : ℝ) = 0.95 := by norm_num
                                   linarith [a, this.symm.le, this.le]
  have b' : m_l ≤ (0.99 : ℝ) := by have : (0.97 + 0.02 : ℝ) = 0.99 := by norm_num
                                   linarith [b, this.symm.le, this.le]
  have p' : (0.18 : ℝ) ≤ m_t := by have : (0.19 - 0.01 : ℝ) = 0.18 := by norm_num
                                   linarith [p, this.symm.le, this.le]
  have q' : m_t ≤ (0.20 : ℝ) := by have : (0.19 + 0.01 : ℝ) = 0.20 := by norm_num
                                   linarith [q, this.symm.le, this.le]
  have s1 : (0.0324 : ℝ) ≤ m_t ^ 2 := by nlinarith
  have s2 : m_t ^ 2 ≤ (0.04 : ℝ) := by nlinarith
  constructor <;> nlinarith

theorem dos_mass_value : (1.10 : ℝ) < 1.06 ^ 3 ∧ (1.06 : ℝ) ^ 3 < 1.43 := by norm_num

/-- B = 2π f m / e for f = 24 GHz and m = 0.19 m_e, in tesla, with m_e replaced by its rounded value -/
theorem cyclotron_field : |2 * Real.pi * 24e9 * 0.19 * 9.10938e-31 / e - (0.163 : ℝ)| < 0.001 := by
  have h1 := Real.pi_gt_d4
  have h2 := Real.pi_lt_d4
  have e1 : 2 * Real.pi * 24e9 * 0.19 * 9.10938e-31 / e = Real.pi * (2 * 24e9 * 0.19 * 9.10938e-31 / e) := by ring
  have k1 : (0.05185 : ℝ) < 2 * 24e9 * 0.19 * 9.10938e-31 / e := by unfold e; norm_num
  have k2 : 2 * 24e9 * 0.19 * 9.10938e-31 / e < (0.05186 : ℝ) := by unfold e; norm_num
  rw [e1, abs_lt]
  constructor <;> nlinarith

end

end WikiPhysics.ConductionBand
