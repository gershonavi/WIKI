import WikiPhysics.Basic

/-!
# Charged particle (חלקיק טעון)

No new experimental axiom. The only measured input used is the electron mass `m_e`
(CODATA 2022 axiom with its published bar, from `WikiPhysics.Basic`); the electron rest energy
`m_e c² = 0.51099895 MeV` in the cyclotron-radius example is used as a plain input number
(CODATA central value), not as a verified measurement.

Exact checks:
* the magnetic part of the Lorentz force does no work: `v · (v × B) = 0` (componentwise);
* the energy–momentum relation `(T + mc²)² = (pc)² + (mc²)²` gives `(pc)² = T² + 2 T mc²`;
* an electron of kinetic energy 1 MeV in `B = 1 T`: `r = pc/(e c B)`, with `pc` in eV the charge
  cancels and `r = √(T(T+2mc²))·10⁶ / c` metres, between 4.74 mm and 4.75 mm;
* the specific charge `e/m_e` is between `1.758820007 × 10¹¹` and `1.758820009 × 10¹¹` C/kg;
* range scaling of the Bethe formula: at equal velocity the range is `(M/z²)·G(v)`, so an alpha
  particle (`M ≈ 4 M_p`, `z = 2`) has the same range as a proton of the same velocity
  (with the approximation `M_α = 4 M_p`, stated as such).
-/

namespace WikiPhysics.ChargedParticle

open WikiPhysics Real

/-- Cross product in components. -/
def cross (a b : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  (a.2.1 * b.2.2 - a.2.2 * b.2.1, a.2.2 * b.1 - a.1 * b.2.2, a.1 * b.2.1 - a.2.1 * b.1)

/-- Dot product in components. -/
def dot (a b : ℝ × ℝ × ℝ) : ℝ := a.1 * b.1 + a.2.1 * b.2.1 + a.2.2 * b.2.2

/-- The power delivered by the magnetic force `q v × B` is zero. -/
theorem magnetic_force_no_work (q : ℝ) (v B : ℝ × ℝ × ℝ) :
    q * dot v (cross v B) = 0 := by
  simp only [dot, cross]; ring

/-- Energy–momentum relation solved for `(pc)²` in terms of the kinetic energy. -/
theorem momentum_from_kinetic (T mc2 pc : ℝ) (h : (T + mc2) ^ 2 = pc ^ 2 + mc2 ^ 2) :
    pc ^ 2 = T ^ 2 + 2 * T * mc2 := by
  linarith [h]

/-- Electron rest energy in MeV (input number, CODATA central value). -/
def me_c2_MeV : ℝ := 0.51099895

/-- Momentum times c (in MeV) of a 1 MeV electron. -/
noncomputable def pc_1MeV : ℝ := Real.sqrt (1 * (1 + 2 * me_c2_MeV))

/-- Cyclotron radius in metres in `B = 1 T`: `r = (pc in eV)/(c B)`. -/
noncomputable def r_1MeV : ℝ := pc_1MeV * 1e6 / (c * 1)

theorem pc_1MeV_bounds : 1.4215 < pc_1MeV ∧ pc_1MeV < 1.4225 := by
  unfold pc_1MeV me_c2_MeV
  constructor
  · rw [Real.lt_sqrt (by norm_num)]; norm_num
  · rw [Real.sqrt_lt' (by norm_num)]; norm_num

theorem cyclotron_radius_1MeV_electron : 4.74e-3 < r_1MeV ∧ r_1MeV < 4.75e-3 := by
  obtain ⟨h1, h2⟩ := pc_1MeV_bounds
  unfold r_1MeV c
  constructor
  · rw [lt_div_iff₀ (by norm_num)]; linarith
  · rw [div_lt_iff₀ (by norm_num)]; linarith

/-- Specific charge of the electron, from the CODATA bar on `m_e`. -/
theorem specific_charge_electron :
    1.758820007e11 < e / m_e ∧ e / m_e < 1.758820009e11 := by
  obtain ⟨m1, m2⟩ := m_e_bar
  have hm := m_e_pos
  unfold e
  constructor
  · rw [lt_div_iff₀ hm]; nlinarith
  · rw [div_lt_iff₀ hm]; nlinarith

/-- Bethe range at fixed velocity: `R = (M / z²) · G(v)`. -/
noncomputable def range (M z Gv : ℝ) : ℝ := M / z ^ 2 * Gv

/-- An alpha particle (`M = 4 M_p`, `z = 2`) and a proton (`z = 1`) of the same velocity
have the same range. -/
theorem alpha_proton_same_range (Mp Gv : ℝ) :
    range (4 * Mp) 2 Gv = range Mp 1 Gv := by
  unfold range; ring

/-- A deuteron (`M = 2 M_p`, `z = 1`) at the same velocity goes twice as far as a proton. -/
theorem deuteron_twice_proton (Mp Gv : ℝ) :
    range (2 * Mp) 1 Gv = 2 * range Mp 1 Gv := by
  unfold range; ring

end WikiPhysics.ChargedParticle
