import WikiPhysics.Basic

/-!
# Electron hole (חור (פיזיקה))

Checks of the worked examples of the article.

* **Four-site ring, tight binding** `E(k) = −2t cos(ka)`: the four allowed velocities are
  `0, +u, 0, −u` (`u = 2ta/ħ`). Their sum is zero (a full band carries no current), and
  removing the electron with velocity `+u` leaves total velocity `−u`, so the current
  `−e · (−u)` equals that of one positive charge `+e` moving with `+u`.
  We prove the general statement: for any list of velocities summing to zero, the sum
  over all but one equals minus the missing one.
* **Hole effective mass at the band top**: `ħ²/(2ta²)` with `t = 1 eV`, `a = 0.3 nm`
  lies between `0.42` and `0.43` electron masses (ħ, eV and `m_e` from Basic).
* **Mass-action law** in silicon: `n_i = 10¹⁶ m⁻³`-scale example in cm⁻³:
  `n_i² / p = (10¹⁰)² / 10¹⁶ = 10⁴`.
* **Hall voltage** of the p-type sample: `R_H = 1/(p e)` with `p = 10²² m⁻³`, and
  `V_H = R_H I B / d` with `I = 1 mA`, `B = 0.5 T`, `d = 0.5 mm` lies between 0.62 and 0.63 mV,
  and is positive (opposite sign to an n-type sample of the same density).
* **Core hole (Moseley)**: the Kα estimate `13.6 eV · (Z−1)² · 3/4` for copper (`Z = 29`)
  equals 7996.8 eV.

**Experimental axiom**: the Cu Kα₁ X-ray line energy, `8047.8 eV`, with a bar of
`± 0.1 eV` that is *ours* (looser than the published precision; value quoted from memory).
Moseley's screened-hydrogen estimate is **not** inside this bar; we prove only that it is
within 1 % of every value in the bar (`approx_within_one_percent`). This is an honest
statement of the accuracy of a one-line model, not a `within_error_bar` claim.
-/

namespace WikiPhysics.ElectronHole

open WikiPhysics

/-- If all velocities of a band sum to zero, removing one state leaves minus that state. -/
theorem missing_state (vs : List ℝ) (v : ℝ) (h : (v :: vs).sum = 0) : vs.sum = -v := by
  simp [List.sum_cons] at h; linarith

/-- The four-site ring: velocities `0, u, 0, −u` sum to zero. -/
theorem ring_full (u : ℝ) : ([0, u, 0, -u] : List ℝ).sum = 0 := by simp

/-- Remove the `+u` electron: the rest sum to `−u`; current `−e·(−u) = +e·u`. -/
theorem ring_hole (u q : ℝ) : (-q) * ([0, 0, -u] : List ℝ).sum = q * u := by simp

/-- Hole effective mass `ħ² / (2 t a²)` with `ħ = h/2π`, `t = 1 eV`, `a = 3 × 10⁻¹⁰ m`,
written as `h² / (4π² · 2 t a²)`. -/
noncomputable def holeMass : ℝ := h ^ 2 / (4 * Real.pi ^ 2 * (2 * e * (3e-10) ^ 2))

theorem holeMass_bounds : 0.42 * 9.1093837167e-31 < holeMass ∧ holeMass < 0.43 * 9.1093837111e-31 := by
  have p1 := Real.pi_gt_d4
  have p2 := Real.pi_lt_d4
  have hp : 0 < Real.pi ^ 2 := by positivity
  unfold holeMass h e
  constructor
  · rw [lt_div_iff₀ (by positivity)]; nlinarith
  · rw [div_lt_iff₀ (by positivity)]; nlinarith

theorem holeMass_in_me : 0.42 * m_e < holeMass ∧ holeMass < 0.43 * m_e := by
  obtain ⟨h1, h2⟩ := holeMass_bounds
  obtain ⟨b1, b2⟩ := m_e_bar
  constructor <;> nlinarith

/-- Mass action: `n = n_i²/p = 10⁴ cm⁻³`. -/
theorem mass_action : ((1e10 : ℝ)) ^ 2 / 1e16 = 1e4 := by norm_num

/-- Hall coefficient and voltage of the p-type sample. -/
noncomputable def hallV : ℝ := (1 / (1e22 * e)) * 1e-3 * 0.5 / 5e-4

theorem hallV_bounds : 6.2e-4 < hallV ∧ hallV < 6.3e-4 := by
  unfold hallV e; constructor <;> norm_num

theorem hall_sign : 0 < hallV ∧ -hallV < 0 := by
  have := hallV_bounds; constructor <;> linarith [this.1]

/-- Moseley estimate for Cu Kα. -/
noncomputable def moseleyCu : ℝ := 13.6 * (29 - 1) ^ 2 * (3 / 4)

theorem moseleyCu_value : moseleyCu = 7996.8 := by unfold moseleyCu; norm_num

/-- Measured Cu Kα₁ energy (eV). -/
axiom cuKalpha : ℝ
/-- `8047.8 ± 0.1 eV` (our bar). -/
axiom cuKalpha_bar : (pm 8047.8 0.1).mem cuKalpha

/-- Moseley's estimate is within 1 % of the measured line, but outside its bar. -/
theorem approx_within_one_percent : |moseleyCu - cuKalpha| < 0.01 * cuKalpha := by
  obtain ⟨h1, h2⟩ := cuKalpha_bar
  rw [moseleyCu_value, abs_lt]; constructor <;> linarith

theorem moseley_outside_error_bar : ¬ (pm 8047.8 0.1).mem moseleyCu := by
  rw [moseleyCu_value]; unfold pm Bar.mem; norm_num

end WikiPhysics.ElectronHole
