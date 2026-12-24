import WikiPhysics.Basic

/-!
# Bilayer graphene — effective mass, tunable gap, moiré density

Bernal bilayer with interlayer hopping γ₁ = 0.38 eV and Dirac velocity v = 10⁶ m/s:
low-energy bands E = ±ħ²k²/(2m*), m* = γ₁/(2v²). With an interlayer asymmetry u the bands
become a "Mexican hat" with gap Δ = uγ₁/√(γ₁² + u²) (McCann 2006).

* Experimental axiom: the largest band gap measured in dual-gated bilayer graphene, about
  250 meV, with *our* bar ± 20 meV. `measured_below_gamma` shows it is below the model's upper
  limit γ₁, and `gap_reaches_measured` that the model gives 0.250 eV at u = 0.332 eV. The value of u
  in the experiment is not used: this is a consistency check, not a prediction.
* `gap_below_gamma`: for every u ≥ 0 and γ > 0, uγ/√(γ² + u²) < γ.
* `gap_example`: at u = 0.2 eV the gap is between 0.176 and 0.178 eV.
* `effective_mass`: γ₁ e/(2v²) is between 0.0334 and 0.0335 electron masses for every mₑ in its bar.
* `cyclotron`: ħω_c = (ħe/mₑ)B/(m*/mₑ) with ħe/mₑ = 1.1577 × 10⁻⁴ eV/T, B = 10 T and
  m* = 0.0334 mₑ is between 34.6 and 34.7 meV.
* `moire_density`: with the moiré period L = 12.81 nm at 1.1°, four electrons per cell of area
  (√3/2)L² give a density between 2.81 × 10¹² and 2.82 × 10¹² cm⁻².
-/

namespace WikiPhysics.BilayerGraphene

def barGap : Bar := pm 0.250 0.020
axiom gapMax : ℝ
axiom gapMax_measured : barGap.mem gapMax

theorem gap_below_gamma (u γ : ℝ) (hu : 0 ≤ u) (hγ : 0 < γ) :
    u * γ / Real.sqrt (γ ^ 2 + u ^ 2) < γ := by
  have hs : u < Real.sqrt (γ ^ 2 + u ^ 2) := by
    rw [Real.lt_sqrt hu]; nlinarith
  have hpos : 0 < Real.sqrt (γ ^ 2 + u ^ 2) := by linarith
  rw [div_lt_iff₀ hpos]; nlinarith

theorem measured_below_gamma (g : ℝ) (hg : barGap.mem g) : g < 0.38 := by
  obtain ⟨_, h2⟩ := hg; norm_num [barGap, pm] at h2; linarith

theorem gap_example :
    0.176 < 0.2 * 0.38 / Real.sqrt (0.38 ^ 2 + 0.2 ^ 2) ∧
    0.2 * 0.38 / Real.sqrt (0.38 ^ 2 + 0.2 ^ 2) < (0.178 : ℝ) := by
  have s1 : (0.4294 : ℝ) < Real.sqrt (0.38 ^ 2 + 0.2 ^ 2) := by
    rw [Real.lt_sqrt (by norm_num)]; norm_num
  have s2 : Real.sqrt (0.38 ^ 2 + 0.2 ^ 2) < (0.4295 : ℝ) := by
    rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have hpos : (0 : ℝ) < Real.sqrt (0.38 ^ 2 + 0.2 ^ 2) := by linarith
  constructor
  · rw [lt_div_iff₀ hpos]; nlinarith
  · rw [div_lt_iff₀ hpos]; nlinarith

theorem gap_reaches_measured :
    barGap.mem (0.332 * 0.38 / Real.sqrt (0.38 ^ 2 + 0.332 ^ 2)) := by
  have s1 : (0.5046 : ℝ) < Real.sqrt (0.38 ^ 2 + 0.332 ^ 2) := by
    rw [Real.lt_sqrt (by norm_num)]; norm_num
  have s2 : Real.sqrt (0.38 ^ 2 + 0.332 ^ 2) < (0.5047 : ℝ) := by
    rw [Real.sqrt_lt' (by norm_num)]; norm_num
  set s := Real.sqrt (0.38 ^ 2 + 0.332 ^ 2) with hs
  have hpos : (0 : ℝ) < s := by linarith
  refine ⟨?_, ?_⟩
  · show (0.250 : ℝ) - 0.020 ≤ 0.332 * 0.38 / s
    rw [le_div_iff₀ hpos]; nlinarith
  · show 0.332 * 0.38 / s ≤ (0.250 : ℝ) + 0.020
    rw [div_le_iff₀ hpos]; nlinarith

theorem effective_mass (m : ℝ) (hm : 9.1093837111e-31 ≤ m ∧ m ≤ 9.1093837167e-31) :
    0.0334 < 0.38 * e / (2 * (1e6) ^ 2) / m ∧ 0.38 * e / (2 * (1e6) ^ 2) / m < 0.0335 := by
  obtain ⟨h1, h2⟩ := hm
  have hpos : 0 < m := by linarith
  unfold e
  constructor
  · rw [lt_div_iff₀ hpos]; nlinarith
  · rw [div_lt_iff₀ hpos]; nlinarith

theorem cyclotron : (0.0346 : ℝ) < 1.1577e-4 * 10 / 0.0334 ∧ (1.1577e-4 : ℝ) * 10 / 0.0334 < 0.0347 := by
  norm_num

theorem moire_density :
    2.81e12 < 4 / (Real.sqrt 3 / 2 * 12.81 ^ 2) * 1e14 ∧
    4 / (Real.sqrt 3 / 2 * 12.81 ^ 2) * 1e14 < (2.82e12 : ℝ) := by
  have s1 : (1.73205 : ℝ) < Real.sqrt 3 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
  have s2 : Real.sqrt 3 < (1.73206 : ℝ) := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have hpos : (0 : ℝ) < Real.sqrt 3 / 2 * 12.81 ^ 2 := by positivity
  constructor
  · have : 2.81e12 / 1e14 < 4 / (Real.sqrt 3 / 2 * 12.81 ^ 2) := by
      rw [lt_div_iff₀ hpos]; nlinarith
    have h14 : (0 : ℝ) < 1e14 := by norm_num
    calc (2.81e12 : ℝ) = 2.81e12 / 1e14 * 1e14 := by norm_num
      _ < 4 / (Real.sqrt 3 / 2 * 12.81 ^ 2) * 1e14 := by
        exact mul_lt_mul_of_pos_right this h14
  · have : 4 / (Real.sqrt 3 / 2 * 12.81 ^ 2) < 2.82e12 / 1e14 := by
      rw [div_lt_iff₀ hpos]; nlinarith
    have h14 : (0 : ℝ) < 1e14 := by norm_num
    calc 4 / (Real.sqrt 3 / 2 * 12.81 ^ 2) * 1e14 < 2.82e12 / 1e14 * 1e14 := by
          exact mul_lt_mul_of_pos_right this h14
      _ = 2.82e12 := by norm_num

end WikiPhysics.BilayerGraphene
