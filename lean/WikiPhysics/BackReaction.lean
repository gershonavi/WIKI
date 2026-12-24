import WikiPhysics.Basic

/-!
# Back-reaction — the Moon's period with and without the Earth's recoil

Treating the Moon as a test particle (no back-reaction on the Earth) gives Kepler's law with
GM_⊕ alone. Letting the Earth move too replaces GM_⊕ by G(M_⊕ + M_☾) = GM_⊕ (1 + μ).

* Data taken as given: GM_⊕ = 398 600.4418 km³ s⁻², semi-major axis a = 384 399 km,
  μ = M_☾/M_⊕ = 0.0123000371.
* Experimental axiom: the sidereal month, 27.3217 days, with *our* bar 27.27–27.37 days
  (wide enough to absorb the Sun's perturbation of the lunar orbit, ≈ 0.1–0.2 %, which is
  not modelled here).
* `two_body_within`: T = 2π √(a³ / (GM_⊕(1 + μ))) lies inside the bar;
* `test_particle_excluded`: the test-particle period 2π √(a³ / GM_⊕) lies outside it.
Both are stated through T² = π² · C with C computed from the data, and T = √(π² C) in days.
-/

namespace WikiPhysics.BackReaction

def GM : ℝ := 398600.4418
def a : ℝ := 384399
def mu : ℝ := 0.0123000371

/-- 4 a³ / (GM (1 + m)) in days² — T² = π² · this. -/
noncomputable def cDays (m : ℝ) : ℝ := 4 * a ^ 3 / (GM * (1 + m)) / 86400 ^ 2

noncomputable def period (m : ℝ) : ℝ := Real.sqrt (Real.pi ^ 2 * cDays m)

def Tbar : Bar := ⟨27.27, 27.37⟩
axiom Tsid : ℝ
axiom Tsid_measured : Tbar.mem Tsid

theorem two_body_within : Tbar.mem (period mu) := by
  have p1 := Real.pi_gt_d6
  have p2 := Real.pi_lt_d6
  have hc : cDays mu = 4 * 384399 ^ 3 / (398600.4418 * (1 + 0.0123000371)) / 86400 ^ 2 := by
    unfold cDays a GM mu <;> rfl
  have c1 : (75.42 : ℝ) < cDays mu := by rw [hc]; norm_num
  have c2 : cDays mu < (75.44 : ℝ) := by rw [hc]; norm_num
  unfold Tbar period
  constructor
  · apply le_of_lt
    rw [Real.lt_sqrt (by norm_num)]
    nlinarith
  · apply le_of_lt
    rw [Real.sqrt_lt' (by norm_num)]
    nlinarith

theorem test_particle_excluded : ¬ Tbar.mem (period 0) := by
  have p1 := Real.pi_gt_d6
  have hc : cDays 0 = 4 * 384399 ^ 3 / (398600.4418 * (1 + 0)) / 86400 ^ 2 := by
    unfold cDays a GM <;> rfl
  have c1 : (76.35 : ℝ) < cDays 0 := by rw [hc]; norm_num
  have hs : (27.37 : ℝ) < period 0 := by
    unfold period
    rw [Real.lt_sqrt (by norm_num)]
    nlinarith
  unfold Tbar
  rintro ⟨-, h⟩
  linarith

end WikiPhysics.BackReaction
