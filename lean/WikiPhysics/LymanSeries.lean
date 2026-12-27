import WikiPhysics.Basic

/-!
# Lyman series (סדרת ליימן)

Checks of the derivations and worked numbers in the article.

Exact (Bohr model):
* `bohr_radius`: from `m v² r = k e²` and `m v r = N` (with `N = nħ`) follows `r (m k e²) = N²`,
  i.e. `r = n²ħ²/(m k e²)`.
* `bohr_energy`: with `m v² r = k e²`, `½ m v² − k e²/r = −k e²/(2r)`.
* `rydberg_lyman`: `(−1/n²) − (−1) = 1 − 1/n²`.
* `fs_ground`, `fs_2p32`, `fs_2p12`: the Dirac brackets `1 + α²/4`, `1 + α²/16`, `1 + 5α²/16`, and
  `fs_transition_32`, `fs_transition_12`: transition energies `3/4 + 15α²/64` and `3/4 + 11α²/64`.

Experiment and inputs:
* `Rinf`: Rydberg constant, published bar `10973731.568157 ± 0.000012` m⁻¹ (CODATA, quoted from memory).
* `mpme`: proton-to-electron mass ratio, published bar `1836.15267343 ± 0.00000011` (CODATA, from memory).
* `lyman_limit_value`: `1/R_H = (1 + mₑ/m_p)/R∞ ∈ (91.17633, 91.17634)` nm; `rinf_inverse`:
  `1/R∞ ∈ (91.1267, 91.1268)` nm (so the limit is `1/R_H`, not `1/R∞`).
* `lya_bohr_value`: `(4/3)/R_H ∈ (121.5684, 121.5685)` nm.
* `lya_meas`: the measured Lyman-α wavelength. The bar `[121.566, 121.568]` nm is **ours**, built
  around the table value 121.56701 nm of the English article (no uncertainty given there).
  `lya_bohr_outside_error_bar`: the Bohr value lies above the bar.
  `lya_j32_within_error_bar`, `lya_j12_within_error_bar`: both Dirac fine-structure components
  (`α = 1/137.035999177`, a definition) lie inside the bar. The Lamb shift and hyperfine
  structure are not included.
* `deuterium_shift`: `121.5684456·(1 − (1 + 1/3670.48296788)/(1 + 1/1836.15267343)) ∈ (0.03306, 0.03308)` nm.
* `lya_energy`, `limit_energy`: `¾ h c R_H / e ∈ (10.198, 10.199)` eV, `h c R_H / e ∈ (13.598, 13.599)` eV
  (`R_H = 10967758.34` m⁻¹ rounded; exact `h, c, e`).
* `z3_example`: `91.1753·4 = 364.7012` and `121.567·4 = 486.268`.
-/

namespace WikiPhysics.LymanSeries

noncomputable section

theorem bohr_radius (m k e2 r v N : ℝ) (h1 : m * v ^ 2 * r = k * e2) (h2 : m * v * r = N) :
    r * (m * k * e2) = N ^ 2 := by
  linear_combination (-(r * m)) * h1 + (m * v * r + N) * h2

theorem bohr_energy (m k e2 r v : ℝ) (hr : r ≠ 0) (h1 : m * v ^ 2 * r = k * e2) :
    (1 / 2) * m * v ^ 2 - k * e2 / r = -(k * e2) / (2 * r) := by
  have hv : m * v ^ 2 = k * e2 / r := by rw [eq_div_iff hr]; linarith
  calc (1 / 2) * m * v ^ 2 - k * e2 / r = (1 / 2) * (m * v ^ 2) - k * e2 / r := by ring
    _ = -(k * e2) / (2 * r) := by rw [hv]; ring

theorem rydberg_lyman (n : ℝ) : (-(1 / n ^ 2)) - (-1) = 1 - 1 / n ^ 2 := by ring

theorem fs_ground (a : ℝ) : 1 + a ^ 2 / 1 ^ 2 * (1 / (1 / 2 + 1 / 2) - 3 / 4) = 1 + a ^ 2 / 4 := by ring
theorem fs_2p32 (a : ℝ) : 1 + a ^ 2 / 2 ^ 2 * (2 / (3 / 2 + 1 / 2) - 3 / 4) = 1 + a ^ 2 / 16 := by ring
theorem fs_2p12 (a : ℝ) : 1 + a ^ 2 / 2 ^ 2 * (2 / (1 / 2 + 1 / 2) - 3 / 4) = 1 + 5 * a ^ 2 / 16 := by ring
theorem fs_transition_32 (a : ℝ) : (1 + a ^ 2 / 4) - (1 / 4) * (1 + a ^ 2 / 16) = 3 / 4 + 15 / 64 * a ^ 2 := by ring
theorem fs_transition_12 (a : ℝ) : (1 + a ^ 2 / 4) - (1 / 4) * (1 + 5 * a ^ 2 / 16) = 3 / 4 + 11 / 64 * a ^ 2 := by ring

/-! ## Inputs with published bars -/

axiom Rinf : ℝ
axiom Rinf_bar : (10973731.568145 : ℝ) ≤ Rinf ∧ Rinf ≤ 10973731.568169
axiom mpme : ℝ
axiom mpme_bar : (1836.15267332 : ℝ) ≤ mpme ∧ mpme ≤ 1836.15267354

/-- Lyman limit in nm: `10⁹ (1 + mₑ/m_p) / R∞`. -/
def lymanLimit : ℝ := 1e9 * (1 + 1 / mpme) / Rinf

theorem inv_mpme_bounds : 1 / (1836.15267354 : ℝ) ≤ 1 / mpme ∧ 1 / mpme ≤ 1 / (1836.15267332 : ℝ) := by
  obtain ⟨a1, a2⟩ := mpme_bar
  constructor
  · exact one_div_le_one_div_of_le (by linarith) a2
  · exact one_div_le_one_div_of_le (by norm_num) a1

theorem lyman_limit_value : (91.17633 : ℝ) < lymanLimit ∧ lymanLimit < 91.17634 := by
  obtain ⟨r1, r2⟩ := Rinf_bar
  obtain ⟨i1, i2⟩ := inv_mpme_bounds
  have hR : 0 < Rinf := by linarith
  unfold lymanLimit
  constructor
  · rw [lt_div_iff₀ hR]; norm_num at i1 ⊢; nlinarith
  · rw [div_lt_iff₀ hR]; norm_num at i2 ⊢; nlinarith

theorem rinf_inverse : (91.1267 : ℝ) < 1e9 / Rinf ∧ 1e9 / Rinf < 91.1268 := by
  obtain ⟨r1, r2⟩ := Rinf_bar
  have hR : 0 < Rinf := by linarith
  constructor
  · rw [lt_div_iff₀ hR]; nlinarith
  · rw [div_lt_iff₀ hR]; nlinarith

def lyaBohr : ℝ := 4 / 3 * lymanLimit

theorem lya_bohr_value : (121.5684 : ℝ) < lyaBohr ∧ lyaBohr < 121.5685 := by
  obtain ⟨l1, l2⟩ := lyman_limit_value
  unfold lyaBohr
  constructor <;> linarith

/-! ## Fine structure and the measured line -/

def alpha : ℝ := 1 / 137.035999177

def lya32 : ℝ := lyaBohr / (1 + 15 / 48 * alpha ^ 2)
def lya12 : ℝ := lyaBohr / (1 + 11 / 48 * alpha ^ 2)

axiom lya_meas : ℝ
/-- Our bar around 121.56701 nm. -/
axiom lya_meas_bar : (121.566 : ℝ) ≤ lya_meas ∧ lya_meas ≤ 121.568

theorem lya_bohr_outside_error_bar : (121.568 : ℝ) < lyaBohr := by
  linarith [lya_bohr_value.1]

theorem lya_j32_within_error_bar : (121.566 : ℝ) ≤ lya32 ∧ lya32 ≤ 121.568 := by
  obtain ⟨l1, l2⟩ := lya_bohr_value
  have hf : (1.0000166 : ℝ) < 1 + 15 / 48 * alpha ^ 2 ∧ 1 + 15 / 48 * alpha ^ 2 < 1.0000167 := by
    constructor <;> norm_num [alpha]
  have hpos : (0 : ℝ) < 1 + 15 / 48 * alpha ^ 2 := by linarith [hf.1]
  unfold lya32
  constructor
  · rw [le_div_iff₀ hpos]; nlinarith [hf.2]
  · rw [div_le_iff₀ hpos]; nlinarith [hf.1]

theorem lya_j12_within_error_bar : (121.566 : ℝ) ≤ lya12 ∧ lya12 ≤ 121.568 := by
  obtain ⟨l1, l2⟩ := lya_bohr_value
  have hf : (1.0000122 : ℝ) < 1 + 11 / 48 * alpha ^ 2 ∧ 1 + 11 / 48 * alpha ^ 2 < 1.0000123 := by
    constructor <;> norm_num [alpha]
  have hpos : (0 : ℝ) < 1 + 11 / 48 * alpha ^ 2 := by linarith [hf.1]
  unfold lya12
  constructor
  · rw [le_div_iff₀ hpos]; nlinarith [hf.2]
  · rw [div_le_iff₀ hpos]; nlinarith [hf.1]

/-! ## Other worked numbers -/

theorem deuterium_shift :
    (0.03306 : ℝ) < 121.5684456 * (1 - (1 + 1 / 3670.48296788) / (1 + 1 / 1836.15267343)) ∧
      121.5684456 * (1 - (1 + 1 / 3670.48296788) / (1 + 1 / 1836.15267343)) < (0.03308 : ℝ) := by
  constructor <;> norm_num

theorem lya_energy :
    (10.198 : ℝ) < 3 / 4 * WikiPhysics.h * WikiPhysics.c * 10967758.34 / WikiPhysics.e ∧
      3 / 4 * WikiPhysics.h * WikiPhysics.c * 10967758.34 / WikiPhysics.e < 10.199 := by
  constructor <;> norm_num [WikiPhysics.h, WikiPhysics.c, WikiPhysics.e]

theorem limit_energy :
    (13.598 : ℝ) < WikiPhysics.h * WikiPhysics.c * 10967758.34 / WikiPhysics.e ∧
      WikiPhysics.h * WikiPhysics.c * 10967758.34 / WikiPhysics.e < 13.599 := by
  constructor <;> norm_num [WikiPhysics.h, WikiPhysics.c, WikiPhysics.e]

theorem z3_example : (91.1753 : ℝ) * 4 = 364.7012 ∧ (121.567 : ℝ) * 4 = 486.268 := by
  constructor <;> norm_num

end

end WikiPhysics.LymanSeries
