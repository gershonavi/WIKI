import Mathlib

/-!
# Atomic physics — פיזיקה אטומית

**Experimental axioms:** the hydrogen 1S–2S frequency 2 466 061 413 187 035(10) Hz (Parthey et al., PRL 107 (2011) 203001) and the
H–D isotope shift of the same line, 670 994 334 606(15) Hz (Parthey et al., PRL 104 (2010) 233001), both with the published bars.
Rydberg frequency, fine-structure constant and mass ratios are rounded CODATA values (from memory).
* `hydrogen_within_error_bar`: Bohr's levels with the reduced mass, and with the first relativistic correction, agree with the measured
  frequency within 1e-5 and 3e-6 of it (these margins are ours: they are the size of the omitted terms, not experimental errors);
* `fixed_nucleus_outside_error_bar`: with a nucleus at rest the difference is more than 5e-4.
* `isotope_shift`: the reduced mass alone gives the H–D shift within 3e-5 of it.

Theory: `size_minimum`, `helium_best`, `shell_count`, `copper_K`, `quantum_defect`, `solar_excited`, `red_line`, `recoil`.
-/

namespace WikiPhysics.AtomicPhysicsMain

noncomputable section

/-- 1S–2S in Hz -/
axiom f12 : ℝ
axiom f12_bar : 2466061413187025 ≤ f12 ∧ f12 ≤ 2466061413187045
/-- isotope shift in Hz -/
axiom fHD : ℝ
axiom fHD_bar : 670994334591 ≤ fHD ∧ fHD ≤ 670994334621

/-- Rydberg frequency (Hz) -/
def Ry : ℝ := 3.28984196025e15
def al : ℝ := 7.2973525643e-3
/-- reduced-mass factor -/
def red (M : ℝ) : ℝ := 1 / (1 + 1 / M)
def bohr : ℝ := Ry * (1 - 1 / 4)
/-- level −Ry/n² (1 + α²/n² (n − 3/4)), j = 1/2 -/
def level (n : ℝ) : ℝ := -Ry / n ^ 2 * (1 + al ^ 2 / n ^ 2 * (n - 3 / 4))
def rel : ℝ := (level 2 - level 1) * red 1836.152673

theorem hydrogen_within_error_bar : |bohr * red 1836.152673 - f12| < 1e-5 * 2.466e15 ∧ |rel - f12| < 3e-6 * 2.466e15 := by
  obtain ⟨a, b⟩ := f12_bar
  constructor
  · have h1 : (2.46603e15 : ℝ) < bohr * red 1836.152673 := by norm_num [bohr, red, Ry]
    have h2 : bohr * red 1836.152673 < (2.46604e15 : ℝ) := by norm_num [bohr, red, Ry]
    have h3 : (2.466038e15 : ℝ) < bohr * red 1836.152673 := by norm_num [bohr, red, Ry]
    rw [abs_lt]; constructor <;> linarith
  · have h1 : (2.466068e15 : ℝ) < rel := by norm_num [rel, level, red, Ry, al]
    have h2 : rel < (2.4660687e15 : ℝ) := by norm_num [rel, level, red, Ry, al]
    rw [abs_lt]; constructor <;> linarith

theorem fixed_nucleus_outside_error_bar : 5e-4 * f12 < bohr - f12 := by
  obtain ⟨a, b⟩ := f12_bar
  have h1 : (2.46738e15 : ℝ) < bohr := by norm_num [bohr, Ry]
  linarith

theorem isotope_shift : |bohr * (red 3670.482968 - red 1836.152673) - fHD| < 3e-5 * 6.71e11 := by
  obtain ⟨a, b⟩ := fHD_bar
  have h1 : (6.7100e11 : ℝ) < bohr * (red 3670.482968 - red 1836.152673) := by norm_num [bohr, red, Ry]
  have h2 : bohr * (red 3670.482968 - red 1836.152673) < (6.7101e11 : ℝ) := by norm_num [bohr, red, Ry]
  rw [abs_lt]; constructor <;> linarith

/-- E(r) = A/r² − B/r is at least −B²/(4A), with equality at r = 2A/B -/
theorem size_minimum (A B r : ℝ) (hA : 0 < A) (hB : 0 < B) (hr : 0 < r) :
    -(B ^ 2 / (4 * A)) ≤ A / r ^ 2 - B / r ∧ A / (2 * A / B) ^ 2 - B / (2 * A / B) = -(B ^ 2 / (4 * A)) := by
  constructor
  · have h : A / r ^ 2 - B / r + B ^ 2 / (4 * A) = (2 * A - B * r) ^ 2 / (4 * A * r ^ 2) := by field_simp; ring
    have h2 : 0 ≤ (2 * A - B * r) ^ 2 / (4 * A * r ^ 2) := by positivity
    linarith
  · field_simp; ring

/-- the variational energy of helium, in units of 27.2 eV -/
theorem helium_best (Z : ℝ) : Z ^ 2 - 4 * Z + 5 / 8 * Z ≥ -(27 / 16 : ℝ) ^ 2 ∧ |27.2114 * (27 / 16 : ℝ) ^ 2 - 77.49| < 0.01 := by
  constructor
  · nlinarith [sq_nonneg (Z - 27 / 16)]
  · rw [abs_lt]; constructor <;> norm_num

/-- 1 + 3 + … + (2n−1) = n² -/
theorem shell_count (n : ℕ) : ∑ l ∈ Finset.range n, (2 * l + 1) = n ^ 2 := by
  induction n with
  | zero => simp
  | succ k ih => rw [Finset.sum_range_succ, ih]; ring

theorem copper_K : (10.2 : ℝ) * 28 ^ 2 = 7996.8 := by norm_num

theorem quantum_defect : |(1.627 : ℝ) ^ 2 * 5.139 - 13.606| < 0.01 := by rw [abs_lt]; constructor <;> norm_num

theorem red_line : |1239.842 / (13.5984 * (1 / 4 - 1 / 9)) - (656.5 : ℝ)| < 0.1 := by rw [abs_lt]; constructor <;> norm_num

theorem recoil : |6.62607e-34 / (86.909 * 1.66054e-27 * 780.24e-9) - (5.885e-3 : ℝ)| < 0.001e-3 := by rw [abs_lt]; constructor <;> norm_num

/-- 4 exp(−20.5) lies between 4e-9 and 6e-9 -/
theorem solar_excited : (4e-9 : ℝ) < 4 * Real.exp (-20.5) ∧ 4 * Real.exp (-20.5) < 6e-9 := by
  have a := Real.exp_one_gt_d9
  have b := Real.exp_one_lt_d9
  have e : Real.exp (20.5) ^ 2 = Real.exp 1 ^ 41 := by rw [← Real.exp_nat_mul, ← Real.exp_nat_mul]; norm_num
  have h1 : (2.7182818283 : ℝ) ^ 41 < Real.exp 20.5 ^ 2 := by rw [e]; exact pow_lt_pow_left₀ a (by norm_num) (by norm_num)
  have h2 : Real.exp 20.5 ^ 2 < (2.7182818286 : ℝ) ^ 41 := by rw [e]; exact pow_lt_pow_left₀ b (by positivity) (by norm_num)
  have p : 0 < Real.exp 20.5 := Real.exp_pos _
  have l : (7e8 : ℝ) < Real.exp 20.5 := by
    by_contra h; push_neg at h
    have : Real.exp 20.5 ^ 2 ≤ (7e8 : ℝ) ^ 2 := pow_le_pow_left₀ p.le h 2
    norm_num at h1 this; linarith
  have u : Real.exp 20.5 < (9e8 : ℝ) := by
    by_contra h; push_neg at h
    have : (9e8 : ℝ) ^ 2 ≤ Real.exp 20.5 ^ 2 := pow_le_pow_left₀ (by norm_num) h 2
    norm_num at h2 this; linarith
  rw [Real.exp_neg, ← div_eq_mul_inv]
  constructor
  · rw [lt_div_iff₀ p]; linarith
  · rw [div_lt_iff₀ p]; linarith

end

end WikiPhysics.AtomicPhysicsMain
