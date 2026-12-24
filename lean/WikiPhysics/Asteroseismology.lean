import WikiPhysics.Basic

/-!
# Asteroseismology — scaling relations calibrated on the Sun

* Experimental axioms (Huber et al. 2011, ApJ 743, 143): for the Sun,
  large frequency separation Δν☉ = 135.1 ± 0.1 μHz and frequency of maximum power
  ν_max☉ = 3090 ± 30 μHz.
* Scaling relation: R/R☉ = (ν_max/ν_max☉)(Δν/Δν☉)⁻²(T_eff/T☉)^{1/2}. For an illustrative red
  giant (ν_max = 100 μHz, Δν = 9.0 μHz, T_eff = 4800 K, T☉ = 5777 K, taken as exact), the solar
  bars propagate to (R/R☉)² ∈ [43.2, 45.2], i.e. R ≈ 6.6 R☉. This is propagation of the solar
  calibration bars only; the scaling relations themselves carry a few-percent systematic error
  that is not modelled here.
* Weak exclusion: such a star cannot have the solar radius ((R/R☉)² = 1 is excluded).
* Algebra: Δν ∝ ρ̄^{1/2} gives the mean density ratio (Δν/Δν☉)²; asymptotic small separation
  δν₀₂ = 6 D₀.
-/

namespace WikiPhysics.Asteroseismology

def dnuSun : Bar := ⟨135.1 - 0.1, 135.1 + 0.1⟩
def numaxSun : Bar := ⟨3090 - 30, 3090 + 30⟩

axiom dnu_sun : ℝ
axiom dnu_sun_measured : dnuSun.mem dnu_sun
axiom numax_sun : ℝ
axiom numax_sun_measured : numaxSun.mem numax_sun

/-- (R/R☉)² for ν_max = 100, Δν = 9, T = 4800, T☉ = 5777. -/
noncomputable def radiusSq (d n : ℝ) : ℝ := 100 ^ 2 * 4800 * d ^ 4 / (5777 * 9 ^ 4 * n ^ 2)

theorem radiusSq_within (d n : ℝ) (hd : dnuSun.mem d) (hn : numaxSun.mem n) :
    (43.2 : ℝ) ≤ radiusSq d n ∧ radiusSq d n ≤ (45.2 : ℝ) := by
  obtain ⟨d1, d2⟩ := hd
  obtain ⟨n1, n2⟩ := hn
  have d1' : (135.1 - 0.1 : ℝ) ≤ d := d1
  have d2' : d ≤ (135.1 + 0.1 : ℝ) := d2
  have n1' : (3090 - 30 : ℝ) ≤ n := n1
  have n2' : n ≤ (3090 + 30 : ℝ) := n2
  have hd0 : (0 : ℝ) ≤ 135 := by norm_num
  have hn0 : (0 : ℝ) ≤ 3060 := by norm_num
  have a1 : (135 : ℝ) ^ 4 ≤ d ^ 4 := pow_le_pow_left₀ hd0 (by linarith) 4
  have a2 : d ^ 4 ≤ (135.2 : ℝ) ^ 4 := pow_le_pow_left₀ (by linarith) (by linarith) 4
  have b1 : (3060 : ℝ) ^ 2 ≤ n ^ 2 := pow_le_pow_left₀ hn0 (by linarith) 2
  have b2 : n ^ 2 ≤ (3120 : ℝ) ^ 2 := pow_le_pow_left₀ (by linarith) (by linarith) 2
  have hpos : (0 : ℝ) < 5777 * 9 ^ 4 * n ^ 2 := by positivity
  unfold radiusSq
  constructor
  · rw [le_div_iff₀ hpos]; nlinarith
  · rw [div_le_iff₀ hpos]; nlinarith

theorem solar_radius_excluded (d n : ℝ) (hd : dnuSun.mem d) (hn : numaxSun.mem n) :
    radiusSq d n ≠ 1 := by
  intro h; have := (radiusSq_within d n hd hn).1; rw [h] at this; norm_num at this

/-- Mean density ratio from Δν ∝ √ρ̄: (9/135.1)² ≈ 0.00444. -/
theorem density_ratio : (0.00443 : ℝ) < (9 / 135.1) ^ 2 ∧ (9 / 135.1 : ℝ) ^ 2 < 0.00444 := by
  constructor <;> norm_num

/-- Asymptotic relation ν(n,l) = Δν(n + l/2 + ε) − l(l+1)D₀:
ν(n,0) − ν(n−1,2) = 6 D₀ (the small separation δν₀₂). -/
theorem small_separation (Δ ε D n : ℝ) :
    (Δ * (n + 0 / 2 + ε) - 0 * (0 + 1) * D) - (Δ * ((n - 1) + 2 / 2 + ε) - 2 * (2 + 1) * D)
      = 6 * D := by ring

end WikiPhysics.Asteroseismology
