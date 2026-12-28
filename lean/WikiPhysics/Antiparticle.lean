import WikiPhysics.Basic

/-!
# Antiparticle — אנטי-חלקיק

* `oscillator_energy`, `oscillator_charge`: for the planar oscillator z = u + w with ż = −iω(u − w) the energy is 2ω²(|u|² + |w|²), both signs of rotation positive,
  and the conserved charge is 2ω(|u|² − |w|²), with opposite signs. Written in real components u = (p, q), w = (r, s).
* `no_single_photon`: E = |P| c together with P = 0 contradicts E ≥ 2 m c².
* `two_photon_threshold`: 2E₁E₂(1 − cos θ) ≥ (2M)² at θ = π means E₁E₂ ≥ M².
* `annihilation_energy`: numbers.

**Experimental axioms** (published uncertainties)
* 1S–2S of trapped antihydrogen, 2 466 061 103 079.4(5.4) kHz (ALPHA, Nature 557 (2018) 71). `hydrogen_within_error_bar`: the value calculated for hydrogen in the same
  field, 2 466 061 103 080.3 kHz, lies in the bar.
* gravitational acceleration of antihydrogen, 0.75 ± 0.13 ± 0.16 g (ALPHA, Nature 621 (2023) 716). The bar used here, ±0.29, is the LINEAR SUM of the two published errors (our choice, conservative).
  `falls_down` excludes repulsion (−1), `normal_gravity_within_error_bar`: +1 lies in the bar.
* |q/m| ratio of antiproton and proton, 1.000000000003(16) (BASE, Nature 601 (2022) 53): `cpt_within_error_bar`.

**Not checked:** field quantisation, the CPT theorem, the causality argument, CP violation.
-/

namespace WikiPhysics.Antiparticle

noncomputable section

/-- z = (p+r, q+s), ż = ω(q−s, −(p−r)); H = |ż|² + ω²|z|² -/
theorem oscillator_energy (w p q r s : ℝ) :
    ((w * (q - s)) ^ 2 + (-(w * (p - r))) ^ 2) + w ^ 2 * ((p + r) ^ 2 + (q + s) ^ 2) = 2 * w ^ 2 * ((p ^ 2 + q ^ 2) + (r ^ 2 + s ^ 2)) := by ring

/-- Q = 2(y ẋ − x ẏ) -/
theorem oscillator_charge (w p q r s : ℝ) :
    2 * ((q + s) * (w * (q - s)) - (p + r) * (-(w * (p - r)))) = 2 * w * ((p ^ 2 + q ^ 2) - (r ^ 2 + s ^ 2)) := by ring

theorem oscillator_example : (2 * 1 ^ 2 * (2 ^ 2 + 1 ^ 2) : ℚ) = 10 ∧ (2 * 1 * (2 ^ 2 - 1 ^ 2) : ℚ) = 6 := by norm_num

theorem no_single_photon (E P M : ℝ) (hM : 0 < M) (h1 : E = |P| * c) (h2 : P = 0) (h3 : 2 * M ≤ E) : False := by
  rw [h2, abs_zero, zero_mul] at h1
  linarith

theorem two_photon_threshold (E1 E2 M : ℝ) : (2 * M) ^ 2 ≤ 2 * E1 * E2 * (1 - (-1)) ↔ M ^ 2 ≤ E1 * E2 := by
  constructor <;> intro h <;> nlinarith

theorem photon_partner : (1e11 : ℝ) < 511e3 ^ 2 / 2.6 ∧ (511e3 ^ 2 / 2.6 : ℝ) < 1.01e11 := by constructor <;> norm_num

theorem neutron_charge : (2 / 3 - 1 / 3 - 1 / 3 : ℚ) = 0 := by norm_num

axiom f_Hbar : ℝ
/-- kHz -/
axiom f_Hbar_bar : (pm 2466061103079.4 5.4).mem f_Hbar

theorem hydrogen_within_error_bar : (pm 2466061103079.4 5.4).mem 2466061103080.3 := by constructor <;> norm_num

theorem relative_agreement : |f_Hbar - 2466061103080.3| / 2466061103080.3 < 3e-12 := by
  obtain ⟨a, b⟩ := f_Hbar_bar
  have a' : (2466061103074 : ℝ) ≤ f_Hbar := le_trans (by norm_num) a
  have b' : f_Hbar ≤ (2466061103084.8 : ℝ) := le_trans b (by norm_num)
  have h : |f_Hbar - 2466061103080.3| ≤ (6.3 : ℝ) := by rw [abs_le]; constructor <;> linarith
  rw [div_lt_iff₀ (by norm_num)]
  exact lt_of_le_of_lt h (by norm_num)

axiom g_Hbar : ℝ
/-- in units of g; linear sum of the two published errors -/
axiom g_Hbar_bar : (pm 0.75 0.29).mem g_Hbar

theorem falls_down : 0 < g_Hbar := by
  obtain ⟨a, _⟩ := g_Hbar_bar
  exact lt_of_lt_of_le (by norm_num) a

theorem normal_gravity_within_error_bar : (pm 0.75 0.29).mem 1 := by constructor <;> norm_num

axiom qm_ratio : ℝ
axiom qm_ratio_bar : (pm 1.000000000003 0.000000000016).mem qm_ratio

theorem cpt_within_error_bar : (pm 1.000000000003 0.000000000016).mem 1 := by constructor <;> norm_num

end

end WikiPhysics.Antiparticle
