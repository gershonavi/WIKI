import WikiPhysics.Basic

/-!
# יישומים של מכניקת הקוונטים (Applications of quantum mechanics)

LED colours from band gaps, the tunnelling exponent through a thin oxide, the
intercept–resend error rate in BB84, Grover's quadratic speed-up, and the flux quantum.
-/

namespace WikiPhysics.QMApplications
open WikiPhysics

/-- GaAs, band gap 1.42 eV: emission at `hc/E_g ≈ 873` nm (infrared). -/
theorem gaas_wavelength : 872e-9 < h * c / (1.42 * e) ∧ h * c / (1.42 * e) < 874e-9 := by
  unfold h c e
  constructor <;> norm_num

/-- GaN, 3.4 eV: about 365 nm (near ultraviolet). -/
theorem gan_wavelength : 364e-9 < h * c / (3.4 * e) ∧ h * c / (3.4 * e) < 366e-9 := by
  unfold h c e
  constructor <;> norm_num

/-- Tunnelling through a 1 nm barrier of height 3 eV: `(2κd)² = 16π² d² · 2 m_e V / h²`
lies between 17² and 18², so `T ≈ e^{−2κd}` is about `e^{−17.7} ≈ 2 × 10⁻⁸`. -/
theorem tunnel_exponent :
    (17 : ℝ) ^ 2 * h ^ 2 < 16 * Real.pi ^ 2 * (1e-9) ^ 2 * (2 * m_e * (3 * e)) ∧
    16 * Real.pi ^ 2 * (1e-9) ^ 2 * (2 * m_e * (3 * e)) < (18 : ℝ) ^ 2 * h ^ 2 := by
  have p1 := Real.pi_gt_d2
  have p2 := Real.pi_lt_d2
  obtain ⟨m1, m2⟩ := m_e_bar
  have hm := m_e_pos
  have q1 : (3.14 : ℝ) ^ 2 < Real.pi ^ 2 := by nlinarith
  have q2 : Real.pi ^ 2 < (3.15 : ℝ) ^ 2 := by nlinarith
  have hp2 : 0 < Real.pi ^ 2 := by positivity
  have k1 : (3.14 : ℝ) ^ 2 * 9.1093837111e-31 < Real.pi ^ 2 * m_e := by nlinarith
  have k2 : Real.pi ^ 2 * m_e < (3.15 : ℝ) ^ 2 * 9.1093837167e-31 := by nlinarith
  unfold h e
  constructor <;> nlinarith

/-- BB84, intercept–resend on every photon: Eve guesses the wrong basis half the time, and then
Bob's result is random (wrong half the time): error rate `1/2 · 1/2 = 1/4`. For a fraction `f`
of the photons: `f/4`. -/
theorem bb84_error (f : ℝ) : f * (1 / 2 * (1 / 2)) = f / 4 := by ring

/-- Grover for a million items: about `(π/4)·1000 ≈ 785` queries, against 500 000 on average. -/
theorem grover_million : 785 < Real.pi / 4 * 1000 ∧ Real.pi / 4 * 1000 < 786 := by
  have p1 := Real.pi_gt_d4
  have p2 := Real.pi_lt_d4
  constructor <;> linarith

/-- Superconducting flux quantum `Φ₀ = h/(2e) ≈ 2.0678 × 10⁻¹⁵` Wb (exact constants). -/
theorem flux_quantum : 2.0678e-15 < h / (2 * e) ∧ h / (2 * e) < 2.0679e-15 := by
  unfold h e
  constructor <;> norm_num

/-- Hydrogen (Pauli 1926, Bohr levels): `E_n = −13.6/n²` eV; the n = 2 level is −3.4 eV. -/
theorem hydrogen_n2 : -(13.6 : ℝ) / 2 ^ 2 = -3.4 := by norm_num

end WikiPhysics.QMApplications
