import WikiPhysics.Basic

/-!
# Center-of-momentum frame (מערכת מרכז התנע)

**Experimental axiom**: the proton mass, CODATA 2022, `m_p c² = 938.27208943(29) MeV`
(published bar). The theory statement checked against it is the threshold for antiproton
production `p + p → p + p + p + p̄` on a fixed target: from the invariant mass
`s = 2m²c⁴ + 2mc²E ≥ (4mc²)²` the beam energy must satisfy `E ≥ 7mc²`, i.e. kinetic energy
`K ≥ 6 m_p c²`, between 5629.6 and 5629.7 MeV, below the 6.2 GeV of the Bevatron with which
the antiproton was discovered in 1955 (that beam energy is quoted, not an axiom).

Exact Newtonian checks:
* in the frame moving with `V = (m₁u₁ + m₂u₂)/(m₁ + m₂)` the total momentum vanishes and the
  momenta are `± μ (u₁ − u₂)` with `μ = m₁m₂/(m₁+m₂)`;
* König: `Σ ½mᵢ(uᵢ − W)² = Σ ½mᵢ(uᵢ − V)² + ½M(W − V)²` for every frame velocity `W`, so the
  kinetic energy is minimal in the COM frame;
* the worked example `m₁ = 2, m₂ = 1, u₁ = 3, u₂ = 0`: `V = 2`, energies 9 = 3 + 6.
-/

namespace WikiPhysics.CenterOfMomentumFrame

open WikiPhysics

theorem zero_momentum (m1 m2 u1 u2 : ℝ) (h : m1 + m2 ≠ 0) :
    let V := (m1 * u1 + m2 * u2) / (m1 + m2)
    m1 * (u1 - V) + m2 * (u2 - V) = 0 := by
  intro V; simp only [V]; field_simp; ring

theorem com_momenta (m1 m2 u1 u2 : ℝ) (h : m1 + m2 ≠ 0) :
    let V := (m1 * u1 + m2 * u2) / (m1 + m2)
    m1 * (u1 - V) = m1 * m2 / (m1 + m2) * (u1 - u2) := by
  intro V; simp only [V]; field_simp; ring

theorem koenig (m1 m2 u1 u2 W : ℝ) (h : m1 + m2 ≠ 0) :
    let V := (m1 * u1 + m2 * u2) / (m1 + m2)
    1 / 2 * m1 * (u1 - W) ^ 2 + 1 / 2 * m2 * (u2 - W) ^ 2 =
      (1 / 2 * m1 * (u1 - V) ^ 2 + 1 / 2 * m2 * (u2 - V) ^ 2) + 1 / 2 * (m1 + m2) * (W - V) ^ 2 := by
  intro V; simp only [V]; field_simp; ring

theorem example_numbers :
    (2 * 3 + 1 * 0) / (2 + 1 : ℝ) = 2 ∧ 1 / 2 * 2 * (3:ℝ) ^ 2 = 9 ∧
      1 / 2 * 2 * (3 - 2 : ℝ) ^ 2 + 1 / 2 * 1 * (0 - 2 : ℝ) ^ 2 = 3 := by norm_num

/-- Fixed-target threshold: `2m² + 2mE ≥ 16 m²` iff `E ≥ 7m` (`m > 0`). -/
theorem threshold (m E : ℝ) (hm : 0 < m) : 16 * m ^ 2 ≤ 2 * m ^ 2 + 2 * m * E ↔ 7 * m ≤ E := by
  constructor
  · intro h; nlinarith
  · intro h; nlinarith

axiom m_p : ℝ
def mp_bar : Bar := pm 938.27208943 0.00000029
axiom m_p_bar : mp_bar.mem m_p

theorem antiproton_threshold_kinetic : 5629.6 < 6 * m_p ∧ 6 * m_p < 5629.7 := by
  have h := m_p_bar; simp only [mp_bar, pm, Bar.mem] at h
  constructor <;> linarith [h.1, h.2]

theorem bevatron_above_threshold : 6 * m_p < 6200 := by
  have h := m_p_bar; simp only [mp_bar, pm, Bar.mem] at h; linarith [h.2]

end WikiPhysics.CenterOfMomentumFrame
