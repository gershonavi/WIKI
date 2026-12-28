import Mathlib

/-!
# Spontaneous emission — פליטה ספונטנית

**Experimental axioms (published bars):**
* mean life of hydrogen 2p, 1.600 ± 0.004 ns (Bickel and Goodman, Phys. Rev. 148 (1966) 1);
* mean life of rubidium 5P₃/₂, 26.24 ± 0.04 ns (Volz et al. 1996) and 26.33 ± 0.08 ns (Gutterres et al. 2002), both as quoted in arXiv:0902.2846.

* `hydrogen_within_error_bar`: τ = ħ(1 + m/M)/((2/3)⁸ α⁵ m c²) lies inside the bar; `infinite_mass_outside_error_bar`: without the motion of the nucleus
  the value 1.5953 ns is just below it.
* `rubidium_consistent`: the two rubidium bars overlap; `rubidium_width`: the natural width is 6.05–6.08 MHz.

Theory: `einstein_relation`, `stimulated_ratio`, `rate_formula`, `radial_value`, `dipole_squared`, `hydrogen_rate_reduction`, `purcell_factor`, and the arithmetic.
Rounded CODATA constants are taken from memory.
-/

namespace WikiPhysics.SpontaneousEmissionMain

noncomputable section

/-- ns -/
axiom tauH : ℝ
axiom tauH_bar : |tauH - 1.600| ≤ 0.004
axiom tauRb1 : ℝ
axiom tauRb1_bar : |tauRb1 - 26.24| ≤ 0.04
axiom tauRb2 : ℝ
axiom tauRb2_bar : |tauRb2 - 26.33| ≤ 0.08

/-- ħ/(mc²) in ns: 1.054571817e-34/(8.1871057769e-14) s -/
def tc : ℝ := 1.054571817e-34 / 8.1871057769e-14 * 1e9
def rate0 : ℝ := (2 / 3) ^ 8 * 7.2973525693e-3 ^ 5
def tauInf : ℝ := tc / rate0
def tauTheory : ℝ := tauInf * (1 + 1 / 1836.152673)

theorem hydrogen_within_error_bar : |tauTheory - 1.600| ≤ 0.004 ∧ |tauTheory - tauH| ≤ 0.008 := by
  have h1 : (1.5961 : ℝ) < tauTheory := by norm_num [tauTheory, tauInf, tc, rate0]
  have h2 : tauTheory < (1.5963 : ℝ) := by norm_num [tauTheory, tauInf, tc, rate0]
  obtain ⟨a, b⟩ := abs_le.mp tauH_bar
  constructor <;> (rw [abs_le]; constructor <;> linarith)

theorem infinite_mass_outside_error_bar : tauInf < 1.600 - 0.004 := by norm_num [tauInf, tc, rate0]

theorem rubidium_consistent : |tauRb1 - tauRb2| ≤ 0.21 ∧ (26.33 - 0.08 : ℝ) ≤ 26.24 + 0.04 := by
  obtain ⟨a, b⟩ := abs_le.mp tauRb1_bar
  obtain ⟨c, d⟩ := abs_le.mp tauRb2_bar
  refine ⟨by rw [abs_le]; constructor <;> linarith, by norm_num⟩

/-- MHz, τ in ns -/
theorem rubidium_width : 6.05 < 1000 / (2 * Real.pi * tauRb1) ∧ 1000 / (2 * Real.pi * tauRb1) < 6.08 := by
  obtain ⟨a, b⟩ := abs_le.mp tauRb1_bar
  have p1 := Real.pi_gt_d4
  have p2 := Real.pi_lt_d4
  have ht : 0 < tauRb1 := by linarith
  have hp : 0 < 2 * Real.pi * tauRb1 := by positivity
  have u : Real.pi * tauRb1 ≤ 3.1416 * 26.28 := by
    apply mul_le_mul p2.le (by linarith) ht.le (by norm_num)
  have l : 3.1415 * 26.20 ≤ Real.pi * tauRb1 := by
    apply mul_le_mul p1.le (by linarith) (by norm_num) Real.pi_pos.le
  constructor
  · rw [lt_div_iff₀ hp]; nlinarith
  · rw [div_lt_iff₀ hp]; nlinarith

/-- balance of the three processes with Boltzmann's ratio x = exp(ħω/kT) -/
theorem einstein_relation (N1 N2 A B u x : ℝ) (hN : N2 ≠ 0) (hB : B ≠ 0) (hx : x ≠ 1)
    (balance : N1 * B * u = N2 * B * u + N2 * A) (boltzmann : N1 = N2 * x) : u = A / B / (x - 1) := by
  have h1 : x - 1 ≠ 0 := sub_ne_zero.mpr hx
  have h2 : N2 * (B * u * (x - 1) - A) = 0 := by rw [boltzmann] at balance; linear_combination balance
  have h3 : B * u * (x - 1) - A = 0 := by
    rcases mul_eq_zero.mp h2 with h | h
    · exact absurd h hN
    · exact h
  rw [div_div, eq_div_iff (mul_ne_zero hB h1)]; linear_combination h3

theorem stimulated_ratio (A B x : ℝ) (hA : A ≠ 0) (hB : B ≠ 0) (hx : x - 1 ≠ 0) : B * (A / B / (x - 1)) / A = 1 / (x - 1) := by field_simp

/-- golden rule with the field of one photon and the density of modes; the volume cancels -/
theorem rate_formula (w d V e0 hb c : ℝ) (hV : V ≠ 0) (he : e0 ≠ 0) (hh : hb ≠ 0) (hc : c ≠ 0) :
    2 * Real.pi / hb ^ 2 * (d ^ 2 * (hb * w / (2 * e0 * V)) / 3) * (V * w ^ 2 / (Real.pi ^ 2 * c ^ 3)) = w ^ 3 * d ^ 2 / (3 * Real.pi * e0 * hb * c ^ 3) := by
  have hp : Real.pi ≠ 0 := Real.pi_ne_zero
  first | (field_simp; ring1) | field_simp

/-- 4!/(3/2)^5 = 256/81 and d² = (256/81)²/(6·3) = 2^15/3^10 -/
theorem radial_value : (Nat.factorial 4 : ℝ) / (3 / 2) ^ 5 = 256 / 81 := by norm_num [Nat.factorial]
theorem dipole_squared : (256 / 81 : ℝ) ^ 2 / 6 / 3 = 2 ^ 15 / 3 ^ 10 := by norm_num

/-- A = 4 (e²/4πε₀) ω³ r²/(3 ħ c³) with e²/4πε₀ = αħc, ω = (3/8)α² mc²/ħ, r² = (2^15/3^10)(ħ/αmc)² -/
theorem hydrogen_rate_reduction (a m c hb : ℝ) (ha : a ≠ 0) (hm : m ≠ 0) (hc : c ≠ 0) (hh : hb ≠ 0) :
    4 * (a * hb * c) * (3 / 8 * a ^ 2 * m * c ^ 2 / hb) ^ 3 * (2 ^ 15 / 3 ^ 10 * (hb / (a * m * c)) ^ 2) / (3 * hb * c ^ 3) =
      (2 / 3) ^ 8 * a ^ 5 * (m * c ^ 2 / hb) := by
  field_simp
  ring

/-- mode density of a cavity over that of free space, times 3, with ω = 2πc/λ -/
theorem purcell_factor (Q l V c : ℝ) (hl : l ≠ 0) (hV : V ≠ 0) (hc : c ≠ 0) :
    3 * (2 * Q / (Real.pi * (2 * Real.pi * c / l))) / (V * (2 * Real.pi * c / l) ^ 2 / (Real.pi ^ 2 * c ^ 3)) = 3 / (4 * Real.pi ^ 2) * Q * (l ^ 3 / V) := by
  have hp : Real.pi ≠ 0 := Real.pi_ne_zero
  field_simp
  ring

theorem purcell_example : |3 / (4 * 3.14159 ^ 2) * 1000 - (76 : ℝ)| < 0.1 := by rw [abs_lt]; constructor <;> norm_num

theorem line_shape (A x : ℝ) (hA : 0 < A) (h : 1 / (x ^ 2 + A ^ 2 / 4) = 1 / 2 * (1 / (A ^ 2 / 4))) : x ^ 2 = (A / 2) ^ 2 := by
  have h1 : 0 < x ^ 2 + A ^ 2 / 4 := by positivity
  field_simp at h
  nlinarith

/-- the classical antenna with amplitude 2d radiates ħω A -/
theorem antenna (w d e0 c hb : ℝ) (he : e0 ≠ 0) (hc : c ≠ 0) (hh : hb ≠ 0) :
    w ^ 4 * (2 * d) ^ 2 / (12 * Real.pi * e0 * c ^ 3) = hb * w * (w ^ 3 * d ^ 2 / (3 * Real.pi * e0 * hb * c ^ 3)) := by
  have hp : Real.pi ≠ 0 := Real.pi_ne_zero
  field_simp
  ring

theorem recoil : |6.62607e-34 / (1.6735e-27 * 1.21567e-7) - (3.257 : ℝ)| < 0.001 := by rw [abs_lt]; constructor <;> norm_num

theorem efficiency : (1 / 5 : ℝ) / (1 / 4) = 4 / 5 := by norm_num

end

end WikiPhysics.SpontaneousEmissionMain
