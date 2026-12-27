import Mathlib

/-!
# Excited state — עירור

* `hydrogen_gaps`: E₂ − E₁ and the levels for 13.6057 eV.
* `franck_hertz_within_error_bar`: the photon energy of the 253.652 nm mercury line agrees with the energy loss measured
  by Franck and Hertz (axiom: 4.9 eV ± 0.1, the accuracy stated for the experiment) within 0.15 eV.
* `decay_solves`: N₀e^{−At} has derivative −A·N.
* `decay_rates_add`: e^{−A₁t}·e^{−A₂t} = e^{−(A₁+A₂)t}.
* `einstein`: solving the balance N₁B₁₂u = N₂A + N₂B₂₁u for u.
* `line_width`: ħ/τ for the 2p level.
* `rydberg_atom`, `photon_15`, `metastable_ratio`: the remaining numbers.

The Boltzmann ratios were computed numerically and are not checked here.
* `available_energy`: ½mv² − (mv)²/(2(m+M)) = M/(m+M)·½mv²; `saturation`: N₁s = N₂(1+s) gives N₂ = (N₁+N₂)·s/(1+2s) < 1/2.
* `einstein_A`: ω³e²z²/(3πε₀ħc³) for hydrogen 2p→1s is between 6.2·10⁸ and 6.3·10⁸ s⁻¹; `recoil`: hydrogen and Fe-57.
-/

namespace WikiPhysics.ExcitedStateBasics

noncomputable section

def level (n : ℝ) : ℝ := -13.6057 / n ^ 2

theorem hydrogen_gaps :
    |level 2 - level 1 - 10.20| < 0.01 ∧ |level 3 + 1.51| < 0.01 ∧ |level 4 + 0.85| < 0.01 := by
  unfold level
  refine ⟨?_, ?_, ?_⟩ <;> rw [abs_lt] <;> constructor <;> norm_num

/-- energy loss of the electrons in mercury vapour, eV (Franck and Hertz, 1914) -/
axiom franckHertz : ℝ
axiom franckHertz_bar : |franckHertz - 4.9| ≤ 0.1

theorem franck_hertz_within_error_bar : |1239.842 / 253.652 - franckHertz| ≤ 0.15 := by
  have h := abs_le.mp franckHertz_bar
  have h1 : (4.887 : ℝ) < 1239.842 / 253.652 := by norm_num
  have h2 : (1239.842 : ℝ) / 253.652 < 4.889 := by norm_num
  rw [abs_le]
  constructor <;> linarith [h.1, h.2]

theorem decay_solves (N₀ A t : ℝ) :
    HasDerivAt (fun s => N₀ * Real.exp (-A * s)) (-A * (N₀ * Real.exp (-A * t))) t := by
  have h1 : HasDerivAt (fun s : ℝ => -A * s) (-A) t := by
    simpa using (hasDerivAt_id t).const_mul (-A)
  have h2 := (h1.exp).const_mul N₀
  convert h2 using 1
  ring

theorem decay_rates_add (A₁ A₂ t : ℝ) :
    Real.exp (-A₁ * t) * Real.exp (-A₂ * t) = Real.exp (-(A₁ + A₂) * t) := by
  rw [← Real.exp_add]; congr 1; ring

theorem einstein (N₁ N₂ A B₁₂ B₂₁ u : ℝ) (h : N₁ * B₁₂ * u = N₂ * A + N₂ * B₂₁ * u)
    (hd : N₁ * B₁₂ - N₂ * B₂₁ ≠ 0) : u = N₂ * A / (N₁ * B₁₂ - N₂ * B₂₁) := by
  rw [eq_div_iff hd]; linarith

theorem line_width :
    (4.1e-7 : ℝ) < 6.582e-16 / 1.596e-9 ∧ (6.582e-16 : ℝ) / 1.596e-9 < 4.2e-7 := by
  constructor <;> norm_num

theorem rydberg_atom : |(100 : ℝ) ^ 2 * 0.0529177 - 529.177| < 1e-6 ∧ |(13.6057 : ℝ) / 100 ^ 2 * 1000 - 1.36| < 0.01 := by
  constructor <;> rw [abs_lt] <;> constructor <;> norm_num

theorem photon_15 : |(15 : ℝ) - 13.6057 - 1.4| < 0.01 := by rw [abs_lt]; constructor <;> norm_num

theorem metastable_ratio : (7.5e7 : ℝ) < 0.122 / 1.596e-9 ∧ (0.122 : ℝ) / 1.596e-9 < 7.7e7 := by
  constructor <;> norm_num

theorem available_energy (m M v : ℝ) (h : m + M ≠ 0) :
    1 / 2 * m * v ^ 2 - (m * v) ^ 2 / (2 * (m + M)) = M / (m + M) * (1 / 2 * m * v ^ 2) := by
  first | (field_simp; done) | (field_simp; ring)

theorem saturation (N₁ N₂ s : ℝ) (hs : 0 < s) (h : N₁ * s = N₂ * (1 + s)) :
    N₂ = (N₁ + N₂) * (s / (1 + 2 * s)) ∧ s / (1 + 2 * s) < 1 / 2 := by
  have h1 : 0 < 1 + 2 * s := by linarith
  constructor
  · rw [mul_div_assoc', eq_div_iff h1.ne']; linear_combination -h
  · rw [div_lt_div_iff₀ h1 (by norm_num)]; linarith

theorem einstein_A :
    (6.2e8 : ℝ) < 1.5497e16 ^ 3 * (1.602177e-19 * (0.74494 * 5.29177e-11)) ^ 2 /
      (3 * Real.pi * 8.854188e-12 * 1.0545718e-34 * 2.99792458e8 ^ 3) ∧
    1.5497e16 ^ 3 * (1.602177e-19 * (0.74494 * 5.29177e-11)) ^ 2 /
      (3 * Real.pi * 8.854188e-12 * 1.0545718e-34 * 2.99792458e8 ^ 3) < (6.3e8 : ℝ) := by
  have p1 := Real.pi_gt_d4
  have p2 := Real.pi_lt_d4
  constructor
  · rw [lt_div_iff₀ (by positivity)]; norm_num; linarith
  · rw [div_lt_iff₀ (by positivity)]; norm_num; linarith

theorem recoil : (5.5e-8 : ℝ) < 10.2 ^ 2 / (2 * 9.388e8) ∧ (10.2 : ℝ) ^ 2 / (2 * 9.388e8) < 5.6e-8 ∧
    (1.9e-3 : ℝ) < 14400 ^ 2 / (2 * 57 * 9.31494e8) ∧ (14400 : ℝ) ^ 2 / (2 * 57 * 9.31494e8) < 2.0e-3 := by
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩

end

end WikiPhysics.ExcitedStateBasics
