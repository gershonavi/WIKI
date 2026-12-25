import WikiPhysics.Basic

/-!
# Capillary length (אורך נימי)

**Experimental axiom:** the surface tension of water at 20 °C,
`σ = 72.74 ± 0.36 mN/m` (IAPWS R1-76(2014), the uncertainty stated in its table).
`capillary_length_within_error_bar` propagates it to `ℓ_c = √(σ/(ρ g)) ∈ (2.718, 2.734) mm`
with `ρ = 998.21 kg/m³` and standard gravity `g = 9.80665 m/s²` taken as exact inputs.
**This is propagation only**: no independent measurement of `ℓ_c` is compared.

Exact checks of the derivations in the article:
* `bond_number`: `Bo = Δρ g L²/γ = (L/ℓ_c)²`;
* `jurin`: Jurin's height `2γ cosθ/(ρ g r) = 2ℓ_c² cosθ / r`;
* `puddle`: the puddle thickness `e = 2ℓ_c sin(θ/2)` satisfies the edge balance
  `ρ g e²/2 = γ(1 − cos θ)`;
* `wall_meniscus`: the rise at a vertical wall `h² = 2ℓ_c²(1 − sin θ)` solves
  `ρ g h²/2 = γ(1 − sin θ)`;
* `wave_speed_min`: capillary–gravity waves, `c² = g(1/k + ℓ_c² k) ≥ 2 g ℓ_c`, with equality at
  `k = 1/ℓ_c` (`wave_speed_at_min`);
* `soap_film_height`: `2·0.025/(1000·9.80665·10⁻⁶) ∈ (5.09, 5.10)` m.
-/

namespace WikiPhysics.CapillaryLength

open WikiPhysics

/-- IAPWS surface tension of water at 20 °C (N/m). -/
axiom sigma20 : ℝ
noncomputable def sigmaBar : Bar := pm 72.74e-3 0.36e-3
axiom sigma20_bar : sigmaBar.mem sigma20

theorem capillary_length_within_error_bar :
    (2.718e-3:ℝ) < Real.sqrt (sigma20 / (998.21 * 9.80665)) ∧
      Real.sqrt (sigma20 / (998.21 * 9.80665)) < (2.734e-3:ℝ) := by
  have hb := sigma20_bar
  simp only [sigmaBar, pm, Bar.mem] at hb
  obtain ⟨h1, h2⟩ := hb
  constructor
  · rw [Real.lt_sqrt (by norm_num), lt_div_iff₀ (by norm_num)]
    nlinarith
  · rw [Real.sqrt_lt' (by norm_num), div_lt_iff₀ (by norm_num)]
    nlinarith

/-- Bond number in terms of the capillary length. -/
theorem bond_number (dρ g L γ : ℝ) (hρ : dρ ≠ 0) (hg : g ≠ 0) (hγ : γ ≠ 0) :
    dρ * g * L ^ 2 / γ = L ^ 2 / (γ / (dρ * g)) := by
  field_simp

/-- Jurin's law with `ℓ_c² = γ/(ρ g)`. -/
theorem jurin (γ ρ g r θ : ℝ) (hρ : ρ ≠ 0) (hg : g ≠ 0) (hr : r ≠ 0) :
    2 * γ * Real.cos θ / (ρ * g * r) = 2 * (γ / (ρ * g)) * Real.cos θ / r := by
  field_simp

/-- Puddle: `e = 2ℓ sin(θ/2)` balances `ρ g e²/2 = γ(1 − cos θ)` when `ℓ² = γ/(ρg)`. -/
theorem puddle (ρ g γ ℓ θ : ℝ) (hℓ : ℓ ^ 2 * (ρ * g) = γ) :
    ρ * g * (2 * ℓ * Real.sin (θ / 2)) ^ 2 / 2 = γ * (1 - Real.cos θ) := by
  have hc : Real.cos θ = 1 - 2 * Real.sin (θ / 2) ^ 2 := by
    have := Real.cos_sq_half θ
    have h2 := Real.sin_sq_add_cos_sq (θ / 2)
    rw [show θ = 2 * (θ / 2) by ring, Real.cos_two_mul]
    nlinarith
  rw [hc, ← hℓ]
  ring

/-- Vertical wall: `h² = 2ℓ²(1 − sin θ)` solves `ρ g h²/2 = γ(1 − sin θ)`. -/
theorem wall_meniscus (ρ g γ ℓ θ h : ℝ) (hℓ : ℓ ^ 2 * (ρ * g) = γ)
    (hh : h ^ 2 = 2 * ℓ ^ 2 * (1 - Real.sin θ)) :
    ρ * g * h ^ 2 / 2 = γ * (1 - Real.sin θ) := by
  rw [hh, ← hℓ]; ring

/-- Minimum phase speed of capillary–gravity waves: `1/k + ℓ² k ≥ 2ℓ`. -/
theorem wave_speed_min (ℓ k : ℝ) (hk : 0 < k) : 2 * ℓ ≤ 1 / k + ℓ ^ 2 * k := by
  have key : 1 / k + ℓ ^ 2 * k - 2 * ℓ = (ℓ * k - 1) ^ 2 / k := by
    field_simp; ring
  have : 0 ≤ (ℓ * k - 1) ^ 2 / k := div_nonneg (sq_nonneg _) hk.le
  linarith

theorem wave_speed_at_min (ℓ : ℝ) (hℓ : 0 < ℓ) : 1 / (1 / ℓ) + ℓ ^ 2 * (1 / ℓ) = 2 * ℓ := by
  field_simp; ring

/-- A vertical soap film 1 µm thick, `γ = 0.025 N/m`: `H_max = 2γ/(ρ g e) ≈ 5.1 m`. -/
theorem soap_film_height :
    (5.09:ℝ) < 2 * 0.025 / (1000 * 9.80665 * 1e-6) ∧ 2 * 0.025 / (1000 * 9.80665 * 1e-6) < (5.10:ℝ) := by
  constructor
  · rw [lt_div_iff₀ (by norm_num)]; norm_num
  · rw [div_lt_iff₀ (by norm_num)]; norm_num

end WikiPhysics.CapillaryLength
