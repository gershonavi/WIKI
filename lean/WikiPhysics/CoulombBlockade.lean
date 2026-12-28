import Mathlib

/-!
# Coulomb blockade — חסימת קולון

* `metal_island`: a 100 nm × 100 nm junction has C = 0.88–0.89 fF and e/(2C) = 90 to 91 µV.
* `nanoparticle`: 4πε₀R for 5 nm gives a charging voltage between 143 and 145 mV.
* `addition_cost`: E(N+1) − E(N) = (e/C)[(N + ½)e − q].
* `degeneracy`: the cost vanishes exactly at q = (N + ½)e, and `peak_spacing` is e in units of q.
* `blockade_maximum`: at q = N e the cost is e²/(2C).
* `resistance_condition`: h/(RC) < e²/C is equivalent to R > h/e².
* `resistance_quantum`: h/e² lies between 25812 and 25813 Ω.
* `thermometer`, `pump`: 5.439·100·k·0.05/e and e·1 GHz.

No experimental axiom: SI values of e, h and k are exact, geometric capacitances are idealised, and the
factor 5.439 and the conductance peak shape are quoted results that are not derived here.
-/

namespace WikiPhysics.CoulombBlockade

noncomputable section

open Real

def e0 : ℝ := 1.602176634e-19
def hP : ℝ := 6.62607015e-34
def kB : ℝ := 1.380649e-23
def eps0 : ℝ := 8.8541878e-12

/-- plate capacitor 100 nm × 100 nm × 1 nm with relative permittivity 10 -/
def Cj : ℝ := 10 * eps0 * (1e-7 * 1e-7) / 1e-9

theorem metal_island : (90e-6 : ℝ) < e0 / (2 * Cj) ∧ e0 / (2 * Cj) < (91e-6 : ℝ) := by
  unfold e0 Cj eps0; constructor <;> norm_num

theorem nanoparticle : (0.143 : ℝ) < e0 / (2 * (4 * π * eps0 * 5e-9)) ∧
    e0 / (2 * (4 * π * eps0 * 5e-9)) < (0.145 : ℝ) := by
  have h1 := Real.pi_gt_d4
  have h2 := Real.pi_lt_d4
  have h0 : 0 < 2 * (4 * π * eps0 * 5e-9) := by unfold eps0; positivity
  constructor
  · rw [lt_div_iff₀ h0]; unfold eps0 e0; linarith
  · rw [div_lt_iff₀ h0]; unfold eps0 e0; linarith

/-- electrostatic energy with N electrons of charge e, induced charge q, capacitance C -/
def En (e C q N : ℝ) : ℝ := (N * e - q) ^ 2 / (2 * C)

theorem addition_cost (e C q N : ℝ) (hC : C ≠ 0) :
    En e C q (N + 1) - En e C q N = e / C * ((N + 1 / 2) * e - q) := by
  unfold En
  first | (field_simp; ring) | field_simp

theorem degeneracy (e C q N : ℝ) (hC : C ≠ 0) (he : e ≠ 0) :
    En e C q (N + 1) = En e C q N ↔ q = (N + 1 / 2) * e := by
  rw [← sub_eq_zero, addition_cost e C q N hC, mul_eq_zero]
  constructor
  · rintro (h | h)
    · exact absurd h (div_ne_zero he hC)
    · linarith
  · intro h; right; linarith

theorem peak_spacing (e N : ℝ) : (N + 1 + 1 / 2) * e - (N + 1 / 2) * e = e := by ring

theorem blockade_maximum (e C N : ℝ) (hC : C ≠ 0) :
    En e C (N * e) (N + 1) - En e C (N * e) N = e ^ 2 / (2 * C) := by
  rw [addition_cost _ _ _ _ hC]
  first | (field_simp; ring) | field_simp

theorem resistance_condition (h e R C : ℝ) (hR : 0 < R) (hC : 0 < C) (he : e ≠ 0) :
    h / (R * C) < e ^ 2 / C ↔ h / e ^ 2 < R := by
  have h2 : 0 < e ^ 2 := by positivity
  rw [div_lt_div_iff₀ (by positivity) hC, div_lt_iff₀ h2]
  constructor
  · intro k
    have : h * C < (R * e ^ 2) * C := by linarith
    exact lt_of_mul_lt_mul_right this hC.le
  · intro k
    have := mul_lt_mul_of_pos_right k hC
    linarith

theorem resistance_quantum : (25812 : ℝ) < hP / e0 ^ 2 ∧ hP / e0 ^ 2 < (25813 : ℝ) := by
  unfold hP e0; constructor <;> norm_num

theorem thermometer : (2.34e-3 : ℝ) < 5.439 * 100 * (kB * 0.05 / e0) ∧
    5.439 * 100 * (kB * 0.05 / e0) < (2.35e-3 : ℝ) := by
  unfold kB e0; constructor <;> norm_num

theorem pump : (160e-12 : ℝ) < e0 * 1e9 ∧ e0 * 1e9 < (161e-12 : ℝ) := by
  unfold e0; constructor <;> norm_num

end

end WikiPhysics.CoulombBlockade
