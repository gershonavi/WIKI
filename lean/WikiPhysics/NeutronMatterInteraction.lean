import WikiPhysics.Basic

/-!
# Interaction of neutrons with matter (אינטראקציה של נייטרונים עם חומר)

* **Experimental axiom.** The neutron mass, CODATA 2022:
  `m_n = 1.67492750056(85) × 10⁻²⁷ kg`. The check built on it is **propagation only**:
  the de Broglie wavelength of a 2200 m/s neutron, `h/(m_n v)`, lies between 1.7981 and
  1.7983 Å for every mass in the bar (no independent wavelength measurement is compared).
* **Kinematics (exact).** After an elastic collision with a nucleus of mass number A at
  CM angle θ (cos θ = `C`): `E'/E = (A² + 2AC + 1)/(A + 1)²`, derived from the velocity
  composition `v'² = V² + u² + 2Vu C` with `V = v/(A+1)`, `u = Av/(A+1)`;
  back-scattering gives `α = ((A−1)/(A+1))²`; for carbon `α = 121/169`.
* **Numbers of the article.** The 1/v law for B-10 at 1 eV, `3840 √0.0253 ≈ 611 b`;
  the macroscopic cross section of cadmium, `4.6339e28 · 2520e-28 ≈ 1.17e4 m⁻¹`.
-/

namespace WikiPhysics.NeutronMatterInteraction

/-- Neutron mass, kg. -/
axiom m_n : ℝ
/-- CODATA 2022: 1.67492750056(85) × 10⁻²⁷ kg. -/
axiom m_n_bar : (pm 1.67492750056e-27 0.00000000085e-27).mem m_n

/-- de Broglie wavelength of a 2200 m/s neutron. -/
noncomputable def lambda_thermal : ℝ := h / (m_n * 2200)

theorem lambda_thermal_bounds : 1.7981e-10 < lambda_thermal ∧ lambda_thermal < 1.7983e-10 := by
  obtain ⟨h1, h2⟩ := m_n_bar
  simp only [pm] at h1 h2
  have hpos : 0 < m_n * 2200 := by nlinarith
  unfold lambda_thermal h
  constructor
  · rw [lt_div_iff₀ hpos]; nlinarith
  · rw [div_lt_iff₀ hpos]; nlinarith

theorem energy_ratio (A v C : ℝ) (hA : A + 1 ≠ 0) (hv : v ≠ 0) :
    ((v / (A + 1)) ^ 2 + (A * v / (A + 1)) ^ 2 + 2 * (v / (A + 1)) * (A * v / (A + 1)) * C) / v ^ 2
      = (A ^ 2 + 2 * A * C + 1) / (A + 1) ^ 2 := by
  first
  | (field_simp; ring)
  | field_simp

theorem backscatter (A : ℝ) (hA : A + 1 ≠ 0) :
    (A ^ 2 + 2 * A * (-1) + 1) / (A + 1) ^ 2 = ((A - 1) / (A + 1)) ^ 2 := by
  rw [div_pow]; congr 1; ring

theorem alpha_carbon : (((12:ℝ) - 1) / (12 + 1)) ^ 2 = 121 / 169 := by norm_num

theorem boron_one_eV : (610:ℝ) < 3840 * Real.sqrt 0.0253 ∧ 3840 * Real.sqrt 0.0253 < (612:ℝ) := by
  have h1 : (610 / 3840 : ℝ) < Real.sqrt 0.0253 := by
    rw [Real.lt_sqrt (by norm_num)]; norm_num
  have h2 : Real.sqrt 0.0253 < (612 / 3840 : ℝ) := by
    rw [Real.sqrt_lt' (by norm_num)]; norm_num
  constructor <;> nlinarith

theorem cadmium_sigma : (1.16e4:ℝ) < 4.6339e28 * 2520e-28 ∧ (4.6339e28:ℝ) * 2520e-28 < 1.18e4 := by
  constructor <;> norm_num

end WikiPhysics.NeutronMatterInteraction
