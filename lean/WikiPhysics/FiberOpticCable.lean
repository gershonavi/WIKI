import WikiPhysics.Basic

/-!
# Fiber-optic cable

Checks for the Hebrew article "כבל סיב אופטי":

* decibels: a loss of `L` dB leaves the fraction `10^(-L/10)`; losses in series add;
  a 3 dB loss leaves slightly more than one half (between 0.5 and 0.502), 6 dB = 3 dB twice;
* delay: `n/c` per kilometre — 4.89–4.90 μs for silica (`n = 1.468`), 5.0–5.56 μs for the
  quoted range of speeds 180 000–200 000 km/s, 10–11.2 ms round trip over 1000 km;
  a hollow core (`n = 1.0003`) cuts the delay by 31–32 %;
* the loss budget of the article's example link (11.9 dB, margin 12.1 dB);
* numerical aperture and the single-mode condition `V < 2.405`;
* modal dispersion of a step-index multimode fiber (about 49 ns/km);
* Rayleigh scattering at 850 nm is 11 times that at 1550 nm.
-/

namespace WikiPhysics.FiberOpticCable

open WikiPhysics

/-- Fraction of power left after a loss of `L` dB. -/
noncomputable def frac (L : ℝ) : ℝ := (10 : ℝ) ^ (-L / 10)

/-- Losses in series add in decibels because fractions multiply. -/
theorem frac_add (a b : ℝ) : frac (a + b) = frac a * frac b := by
  unfold frac
  rw [← Real.rpow_add (by norm_num)]
  ring_nf

theorem six_dB : frac 6 = frac 3 ^ 2 := by
  rw [sq, ← frac_add]; norm_num

/-- `frac 3` satisfies `f^10 = 10^(-3)`. -/
theorem frac3_pow : frac 3 ^ 10 = 1 / 1000 := by
  unfold frac
  rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
  rw [show (-3 / 10 : ℝ) * ((10 : ℕ) : ℝ) = ((-3 : ℤ) : ℝ) by norm_num, Real.rpow_intCast]
  norm_num

/-- A 3 dB loss leaves a little more than half the power: `1/1024 < 1/1000 < 0.502^10`. -/
theorem three_dB_half : 1 / 2 < frac 3 ∧ frac 3 < 0.502 := by
  have hpos : 0 < frac 3 := by unfold frac; positivity
  have key := frac3_pow
  constructor
  · by_contra hc
    push_neg at hc
    have := pow_le_pow_left₀ hpos.le hc 10
    rw [key] at this
    norm_num at this
  · by_contra hc
    push_neg at hc
    have := pow_le_pow_left₀ (by norm_num) hc 10
    rw [key] at this
    norm_num at this

/-! ## Propagation delay -/

/-- Delay per kilometre in silica, `n = 1.468`: between 4.89 and 4.90 μs. -/
theorem delay_silica : 4.89e-6 < 1.468 * 1000 / c ∧ 1.468 * 1000 / c < 4.90e-6 := by
  norm_num [c]

/-- The quoted range 180 000–200 000 km/s means 5.0–5.56 μs per km. -/
theorem delay_range :
    (1 : ℝ) / 200000 = 5.0e-6 ∧ (5.55e-6 : ℝ) < 1 / 180000 ∧ (1 : ℝ) / 180000 < 5.56e-6 := by
  norm_num

/-- Round trip over 1000 km: 10 to about 11.1 ms. -/
theorem round_trip :
    2 * 1000 / (200000 : ℝ) = 0.010 ∧ 2 * 1000 / (180000 : ℝ) < 0.0112 := by
  norm_num

/-- A hollow core reduces the delay by `1 - 1.0003/1.468`, between 31 and 32 %. -/
theorem hollow_saving : 0.31 < 1 - 1.0003 / (1.468 : ℝ) ∧ 1 - 1.0003 / (1.468 : ℝ) < 0.32 := by
  norm_num

/-! ## Loss budget -/

/-- 40 km at 0.25 dB/km, two connectors of 0.6 dB, seven splices of 0.1 dB. -/
theorem budget : 40 * 0.25 + 2 * 0.6 + 7 * 0.1 = (11.9 : ℝ) ∧ (0 - 11.9) - (-24) = (12.1 : ℝ) := by
  norm_num

/-! ## Guiding -/

/-- Snell at the core–cladding boundary: guided rays inside the fiber at angle `θ` to the axis obey
`n₁ cos θ ≥ n₂`; at the entrance `sin θₐ = n₁ sin θ`, so `sin² θₐ ≤ n₁² - n₂²`. -/
theorem na_bound (n1 n2 s co : ℝ) (hsc : s ^ 2 + co ^ 2 = 1) (hn2 : 0 ≤ n2)
    (hg : n2 ≤ n1 * co) : (n1 * s) ^ 2 ≤ n1 ^ 2 - n2 ^ 2 := by
  have h2 : n2 ^ 2 ≤ (n1 * co) ^ 2 := pow_le_pow_left₀ hn2 hg 2
  have e1 : (n1 * s) ^ 2 = n1 ^ 2 - (n1 * co) ^ 2 := by linear_combination n1 ^ 2 * hsc
  linarith

/-- Standard single-mode fiber: `n₁ = 1.4682`, `n₂ = 1.4629` give NA between 0.124 and 0.125. -/
theorem smf_na :
    (0.124 : ℝ) ^ 2 < 1.4682 ^ 2 - 1.4629 ^ 2 ∧ (1.4682 : ℝ) ^ 2 - 1.4629 ^ 2 < 0.125 ^ 2 := by
  norm_num

/-- Single-mode condition with core radius 4.1 μm and NA 0.12: `V = 2π a NA/λ < 2.405` at
1310 nm (and hence at 1550 nm). -/
theorem smf_single_mode : 2 * Real.pi * 4.1 * 0.12 / 1.31 < 2.405 := by
  have := Real.pi_lt_d2
  rw [div_lt_iff₀ (by norm_num)]
  nlinarith

/-- Multimode 50 μm core (radius 25 μm), NA 0.2, at 850 nm: `V` between 36.9 and 37.0, so
`V²/2 ≈ 680` modes in a step-index profile. -/
theorem mmf_V : 36.9 < 2 * Real.pi * 25 * 0.2 / 0.85 ∧ 2 * Real.pi * 25 * 0.2 / 0.85 < 37.0 := by
  have p1 := Real.pi_gt_d4
  have p2 := Real.pi_lt_d4
  constructor
  · rw [lt_div_iff₀ (by norm_num)]; nlinarith
  · rw [div_lt_iff₀ (by norm_num)]; nlinarith

/-- Modal dispersion of a step-index fiber: the steepest guided ray travels a path longer by
the factor `n₁/n₂`, so the spread per length is `(n₁/c)(n₁/n₂ - 1)`. With `n₁ = 1.48` and
`n₂ = 1.48·0.99` (Δ = 1 %), it is between 49 and 50 ns/km. -/
theorem modal_dispersion :
    49e-9 < 1.48 * 1000 / c * (1 / 0.99 - 1) ∧ 1.48 * 1000 / c * (1 / 0.99 - 1) < 50e-9 := by
  norm_num [c]

/-- Rayleigh scattering ∝ λ⁻⁴: at 850 nm it is about 11 times its value at 1550 nm. -/
theorem rayleigh_ratio : 11 < ((1550 : ℝ) / 850) ^ 4 ∧ ((1550 : ℝ) / 850) ^ 4 < 11.1 := by
  norm_num

/-! ## Loose-tube strain window -/

/-- Fiber laid as a helix of radius `r` and pitch `p`: its length per unit cable length is
`√(1 + (2πr/p)²)`. Moving to a smaller radius shortens it — this is the slack that lets the
cable stretch without straining the fiber. -/
theorem helix_shorter (k r r' : ℝ) (h0 : 0 ≤ r') (h : r' < r) (hk : 0 < k) :
    Real.sqrt (1 + (k * r') ^ 2) < Real.sqrt (1 + (k * r) ^ 2) := by
  apply Real.sqrt_lt_sqrt (by positivity)
  have : k * r' < k * r := mul_lt_mul_of_pos_left h hk
  have : 0 ≤ k * r' := by positivity
  nlinarith

end WikiPhysics.FiberOpticCable
