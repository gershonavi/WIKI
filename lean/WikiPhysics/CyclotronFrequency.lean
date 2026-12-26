import WikiPhysics.Basic

/-!
# Cyclotron frequency (תדירות ציקלוטרון)

Checks of the worked examples of the article. No experimental axiom: the examples are
consequences of the Lorentz force with exact `e`, the CODATA electron mass (an axiom with its
bar in `Basic`) and our rounded proton mass `1.67262192 × 10⁻²⁷ kg`.

* **Derivation**: from `qvB = mv²/r` follows `r = mv/(qB)`, and the period `2πr/v = 2πm/(qB)`
  does not depend on `v` (symbolic).
* **Electron**: `e/(2π m_e)` between 27.99 and 28.00 GHz per tesla.
* **Proton**: `e/(2π m_p)` between 15.24 and 15.25 MHz per tesla.
* **LHC**: `r = p/(0.299792458 B)` with `p = 7000 GeV/c`, `B = 8.33 T`: between 2803 and 2804 m.
* **Cyclotron energy** `(eBR)²/(2m_p)` for `B = 1.5 T`, `R = 0.5 m`: between 26.9 and 27.0 MeV.
-/

namespace WikiPhysics.CyclotronFrequency

open WikiPhysics Real

theorem radius_and_period (q v B m r : ℝ) (hq : q ≠ 0) (hv : v ≠ 0) (hB : B ≠ 0) (hr : r ≠ 0)
    (h : q * v * B = m * v ^ 2 / r) : r = m * v / (q * B) ∧ 2 * π * r / v = 2 * π * m / (q * B) := by
  have h1 : q * v * B * r = m * v ^ 2 := by rw [h]; field_simp
  have h2 : q * B * r = m * v := by
    have h3 : v * (q * B * r - m * v) = 0 := by linear_combination h1
    rcases mul_eq_zero.mp h3 with h0 | h0
    · exact absurd h0 hv
    · linear_combination h0
  have hr' : r = m * v / (q * B) := by
    rw [eq_div_iff (mul_ne_zero hq hB)]; linear_combination h2
  refine ⟨hr', ?_⟩
  rw [hr']
  first | (field_simp; ring) | field_simp

theorem electron_per_tesla : 27.99e9 < e / (2 * π * m_e) ∧ e / (2 * π * m_e) < 28.00e9 := by
  have p1 := pi_gt_d4; have p2 := pi_lt_d4
  obtain ⟨m1, m2⟩ := m_e_bar
  have hm := m_e_pos
  have hp := pi_pos
  unfold e
  constructor
  · rw [lt_div_iff₀ (by positivity)]; nlinarith [mul_pos pi_pos hm]
  · rw [div_lt_iff₀ (by positivity)]; nlinarith [mul_pos pi_pos hm]

theorem proton_per_tesla : 15.24e6 < e / (2 * π * 1.67262192e-27) ∧ e / (2 * π * 1.67262192e-27) < 15.25e6 := by
  have p1 := pi_gt_d4; have p2 := pi_lt_d4
  unfold e
  constructor
  · rw [lt_div_iff₀ (by positivity)]; nlinarith
  · rw [div_lt_iff₀ (by positivity)]; nlinarith

theorem lhc_radius : 2803 < (7000 : ℝ) / (0.299792458 * 8.33) ∧ (7000 : ℝ) / (0.299792458 * 8.33) < 2804 := by
  constructor <;> norm_num

theorem cyclotron_energy : 26.9 < (e * 1.5 * 0.5) ^ 2 / (2 * 1.67262192e-27) / e / 1e6 ∧
    (e * 1.5 * 0.5) ^ 2 / (2 * 1.67262192e-27) / e / 1e6 < 27.0 := by
  unfold e; constructor <;> norm_num

end WikiPhysics.CyclotronFrequency
