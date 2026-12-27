import WikiPhysics.Basic

/-!
# Conductance quantum (קוונטום המוליכות)

Checks of the derivation and worked numbers of the article.

* **Value**: with the exact SI values of `e` and `h`, `G₀ = 2e²/h` lies between
  7.7480917·10⁻⁵ and 7.7480918·10⁻⁵ S, and `1/G₀ = h/(2e²)` between 12906.403 and 12906.404 Ω;
  `G₀ = 2/R_K` with `R_K = h/e²`.
* **Derivation**: the velocity cancels, `(1/(2πħ v)) · v = 1/(2πħ)`, and with `h = 2πħ`
  the current per spin is `(e/h)·eV = (e²/h) V`; two spins give `2e²/h`.
  The finite-temperature integral `∫ (f_L − f_R) dE = μ_L − μ_R` is **not** formalised.
* **Worked numbers**: 1 mV gives 77.5 nA and about 4.84·10¹¹ electrons per second; the time
  `h/(eV)` at 1 mV is about 4.14 ps; `2.5 G₀` corresponds to about 5163 Ω and `9 G₀` to about
  1434 Ω; a gold single-atom contact at 0.1 V carries about 7.75 μA.
* **Channel counting**: `n_s = k_F²/(2π)`; `400/41.8` lies between 9 and 10 and `60/41.8`
  between 1 and 2, so `⌊·⌋` gives 9 and 1 channels.
* **Diffusive limit**: `9 · 0.1 = 0.9` and `9/(1 + 10) < 0.82`.
* **Quantum Hall**: `R_K/4` at ν = 4.
* **Temperature**: `k_B · 4.2 K` and `k_B · 0.6 K` in meV.

**Experimental axiom**: the conventional value of the von Klitzing constant adopted in 1990,
`R_K-90 = 25812.807 Ω`, was the CCE's estimate of `h/e²` from measurements available in 1988,
with relative standard uncertainty `2·10⁻⁷` (a published bar, quoted from memory). We encode it
as a measured `R_K` with `|R_K − 25812.807| ≤ 0.0052 Ω`. The theorem `RK_within_error_bar` proves
that `h/e²` from the exact 2019 SI values lies inside this bar, and `G0_from_RK` shows that
`2/R_K` then agrees with `G₀` to better than 2·10⁻⁴ μS.
Not checked: the saddle-point transmission `1/(1 + exp(−2πε))` numerically (exponentials of
`π` are not evaluated) and the thermal conductance quantum.
-/

namespace WikiPhysics.ConductanceQuantum

open Real

noncomputable section

def G0 : ℝ := 2 * e ^ 2 / h
def RK : ℝ := h / e ^ 2

theorem G0_bounds : 7.7480917e-5 < G0 ∧ G0 < 7.7480918e-5 := by
  unfold G0 e h; constructor <;> norm_num

theorem invG0_bounds : 12906.403 < 1 / G0 ∧ 1 / G0 < 12906.404 := by
  unfold G0 e h; constructor <;> norm_num

theorem RK_bounds : 25812.807 < RK ∧ RK < 25812.808 := by
  unfold RK e h; constructor <;> norm_num

theorem G0_eq_two_over_RK : G0 = 2 / RK := by
  unfold G0 RK
  have he : e ≠ 0 := by unfold e; norm_num
  have hh : h ≠ 0 := by unfold h; norm_num
  first | (field_simp; ring) | field_simp

/-! ## Derivation -/

/-- the group velocity cancels against the density of states -/
theorem velocity_cancels (ħ v : ℝ) (hħ : ħ ≠ 0) (hv : v ≠ 0) :
    (1 / (2 * π * ħ * v)) * v = 1 / (2 * π * ħ) := by
  have hπ : π ≠ 0 := Real.pi_ne_zero
  first | (field_simp; ring) | field_simp

/-- current per spin: `e · (1/(2πħ)) · eV = e²V/h` when `h = 2πħ` -/
theorem current_per_spin (ħ q V : ℝ) (hħ : ħ ≠ 0) :
    q * (1 / (2 * π * ħ)) * (q * V) = q ^ 2 / (2 * π * ħ) * V := by
  have hπ : π ≠ 0 := Real.pi_ne_zero
  first | (field_simp; ring) | field_simp

theorem two_spins (q hP V : ℝ) : 2 * (q ^ 2 / hP * V) = (2 * q ^ 2 / hP) * V := by ring

/-! ## Worked numbers -/

theorem current_1mV : 77.48e-9 < G0 * 1e-3 ∧ G0 * 1e-3 < 77.49e-9 := by
  obtain ⟨h1, h2⟩ := G0_bounds; constructor <;> linarith

theorem electrons_per_second :
    4.83e11 < G0 * 1e-3 / e ∧ G0 * 1e-3 / e < 4.84e11 := by
  unfold G0 e h; constructor <;> norm_num

theorem period_1mV : 4.13e-12 < h / (e * 1e-3) ∧ h / (e * 1e-3) < 4.14e-12 := by
  unfold e h; constructor <;> norm_num

theorem landauer_example : (1 : ℝ) + 1 + 0.5 = 2.5 := by norm_num

theorem R_2p5 : 5162 < 1 / (2.5 * G0) ∧ 1 / (2.5 * G0) < 5163 := by
  unfold G0 e h; constructor <;> norm_num

theorem R_9 : 1434 < 1 / (9 * G0) ∧ 1 / (9 * G0) < 1435 := by
  unfold G0 e h; constructor <;> norm_num

theorem gold_contact : 7.74e-6 < 0.1 * G0 ∧ 0.1 * G0 < 7.75e-6 := by
  obtain ⟨h1, h2⟩ := G0_bounds; constructor <;> linarith

/-! ## Channel counting -/

/-- 2D density of a spin-degenerate Fermi disc: `2 · π k_F² / (2π)² = k_F²/(2π)` -/
theorem sheet_density (kF : ℝ) : 2 * (π * kF ^ 2) / (2 * π) ^ 2 = kF ^ 2 / (2 * π) := by
  have hπ : π ≠ 0 := Real.pi_ne_zero
  first | (field_simp; ring) | field_simp

theorem nine_channels : (9 : ℝ) ≤ 2 * 200 / 41.8 ∧ 2 * 200 / 41.8 < (10 : ℝ) := by
  constructor <;> norm_num

theorem nine_channels_floor : ⌊(2 * 200 / 41.8 : ℝ)⌋ = 9 := by
  rw [Int.floor_eq_iff]; constructor <;> norm_num

theorem one_channel_floor : ⌊(2 * 30 / 41.8 : ℝ)⌋ = 1 := by
  rw [Int.floor_eq_iff]; constructor <;> norm_num

/-! ## Diffusive limit -/

theorem diffusive_simple : (9 : ℝ) * (1 / 10) = 0.9 := by norm_num
theorem diffusive_better : (9 : ℝ) * (1 / (10 + 1)) < 0.82 := by norm_num

/-! ## Quantum Hall plateau ν = 4 -/

theorem hall_nu4 : 6453.20 < RK / 4 ∧ RK / 4 < 6453.21 := by
  obtain ⟨h1, h2⟩ := RK_bounds; constructor <;> linarith

/-! ## Temperature scales (meV) -/

theorem kT_4K : 0.361 < kB * 4.2 / e * 1000 ∧ kB * 4.2 / e * 1000 < 0.362 := by
  unfold kB e; constructor <;> norm_num

theorem kT_06K : 0.051 < kB * 0.6 / e * 1000 ∧ kB * 0.6 / e * 1000 < 0.052 := by
  unfold kB e; constructor <;> norm_num

/-! ## Experimental axiom: the 1990 conventional value of R_K -/

/-- `h/e²` as estimated from measurements before 1990 -/
axiom RK_exp : ℝ
/-- published relative standard uncertainty 2·10⁻⁷, i.e. ±0.0052 Ω -/
axiom RK_exp_bar : 25812.807 - 0.0052 ≤ RK_exp ∧ RK_exp ≤ 25812.807 + 0.0052

theorem RK_within_error_bar : |RK - 25812.807| ≤ 0.0052 := by
  obtain ⟨h1, h2⟩ := RK_bounds
  rw [abs_le]; constructor <;> linarith

/-- the measured `R_K` and the exact SI value differ by less than twice the bar -/
theorem RK_exp_close : |RK - RK_exp| ≤ 0.0104 := by
  obtain ⟨h1, h2⟩ := RK_bounds
  obtain ⟨e1, e2⟩ := RK_exp_bar
  rw [abs_le]; constructor <;> linarith

/-- conductance quantum from the measured `R_K`: within 2·10⁻¹⁰ S of `G₀` -/
theorem G0_from_RK : |2 / RK_exp - G0| < 2e-10 := by
  obtain ⟨e1, e2⟩ := RK_exp_bar
  obtain ⟨g1, g2⟩ := G0_bounds
  have hpos : (0 : ℝ) < RK_exp := by linarith
  have hlo : 2 / (25812.807 + 0.0052) ≤ 2 / RK_exp := by
    rw [div_le_div_iff₀ (by norm_num) hpos]; linarith
  have hhi : 2 / RK_exp ≤ 2 / (25812.807 - 0.0052) := by
    rw [div_le_div_iff₀ hpos (by norm_num)]; linarith
  rw [abs_lt]; constructor
  · have : (2 : ℝ) / (25812.807 + 0.0052) > 7.7480917e-5 - 2e-10 + 1e-12 := by norm_num
    linarith
  · have : (2 : ℝ) / (25812.807 - 0.0052) < 7.7480917e-5 + 2e-10 - 1e-12 := by norm_num
    linarith

end

end WikiPhysics.ConductanceQuantum
