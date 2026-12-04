import WikiPhysics.Basic

/-!
# תאוריית BKS — what the coincidence experiments tested

BKS kept energy and momentum conservation only on average. The Compton–Simon and
Bothe–Geiger experiments tested the consequences of conservation in *each* scattering event:

* the Compton relation `E' (M + E(1 − cos θ)) = E M` (with `M = m_e c²`) is exactly what makes
  `(E − E' + M)² = M² + |p − p'|² c²` hold — energy and momentum conserved together;
* the recoil direction then obeys `cot φ = (1 + E/M) tan(θ/2)`;
* the Compton wavelength `h/(m_e c) ≈ 2.4263 pm`.
-/

namespace WikiPhysics.BKS
open WikiPhysics

/-- Energy–momentum conservation in one Compton event. With `C = cos θ` and the Compton relation,
the electron's final energy `E − E' + M` matches its momentum `|p − p'|`, where
`|p − p'|² c² = E² + E'² − 2 E E' C`. -/
theorem compton_conservation (E E' M C : ℝ) (hC : E' * (M + E * (1 - C)) = E * M) :
    (E - E' + M) ^ 2 = M ^ 2 + (E ^ 2 + E' ^ 2 - 2 * E * E' * C) := by
  linear_combination (-2) * hC

/-- Conversely: if energy and momentum are both conserved (and the photon's energy changes,
`E ≠ E'` is not needed), the Compton relation follows. -/
theorem conservation_gives_compton (E E' M C : ℝ)
    (h : (E - E' + M) ^ 2 = M ^ 2 + (E ^ 2 + E' ^ 2 - 2 * E * E' * C)) :
    E' * (M + E * (1 - C)) = E * M := by
  linear_combination (-1 / 2) * h

/-- The recoil direction: `(E − E' C) M = E' (1 − C)(M + E)`, i.e.
`cot φ = (E − E' cos θ)/(E' sin θ) = (1 + E/M)(1 − cos θ)/sin θ`. -/
theorem recoil_direction (E E' M C : ℝ) (hC : E' * (M + E * (1 - C)) = E * M) :
    (E - E' * C) * M = E' * (1 - C) * (M + E) := by
  linear_combination (-1) * hC

/-- Half-angle identity, division-free: `(1 − cos 2x) cos x = sin 2x · sin x`,
so `(1 − cos θ)/sin θ = tan(θ/2)`. -/
theorem half_angle (x : ℝ) :
    (1 - Real.cos (2 * x)) * Real.cos x = Real.sin (2 * x) * Real.sin x := by
  rw [Real.cos_two_mul, Real.sin_two_mul]
  linear_combination (-2 * Real.cos x) * Real.sin_sq_add_cos_sq x

/-- Compton wavelength `h/(m_e c)` between 2.42631 and 2.42632 pm. -/
theorem compton_wavelength :
    2.42631e-12 < h / (m_e * c) ∧ h / (m_e * c) < 2.42632e-12 := by
  obtain ⟨a, b⟩ := m_e_bar
  have hpos : 0 < m_e * c := by unfold c; nlinarith
  constructor
  · rw [lt_div_iff₀ hpos]; unfold h c; nlinarith
  · rw [div_lt_iff₀ hpos]; unfold h c; nlinarith

/-- The largest shift (back-scattering, θ = 180°) is twice that: about 4.85 pm. -/
theorem max_shift : (4.852 : ℝ) < 2 * 2.42631 ∧ (2 * 2.42632 : ℝ) < 4.853 := by
  constructor <;> norm_num

/-- `m_e c² ≈ 511 keV`: X-rays of 17.5 keV (Mo Kα, a typical source of the time) have
`α = E/M ≈ 0.034`, so the energy change is at most `2α/(1 + 2α) ≈ 6.4%`. -/
theorem molybdenum_alpha : 0.034 < (17.5 : ℝ) / 511 ∧ (17.5 : ℝ) / 511 < 0.035 ∧
    0.063 < 2 * (0.0342 : ℝ) / (1 + 2 * 0.0342) ∧ 2 * (0.0342 : ℝ) / (1 + 2 * 0.0342) < 0.065 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> norm_num

end WikiPhysics.BKS
