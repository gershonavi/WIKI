import WikiPhysics.Basic

/-!
# Kelvin–Helmholtz instability (אי-יציבות קלווין–הלמהולץ)

Checks of the derivation and the worked numbers in the article.

Derivation steps (exact):
* `kinematic_to_pressure`: with `A₁ = -i(ω - kU₁)a/k`, the Bernoulli term
  `-i(ω - kU₁)A₁` equals `-(ω - kU₁)² a/k` (over ℂ, using `i² = -1`).
* `dynamic_condition`: the pressure jump `p₁ - p₂ = γ k² a` with
  `p₁ = ρ₁((ω-kU₁)²/k - g)a`, `p₂ = -ρ₂((ω-kU₂)²/k + g)a` is equivalent (for `k, a ≠ 0`)
  to Kelvin's dispersion relation `ρ₁(ω-kU₁)² + ρ₂(ω-kU₂)² = gkΔρ + γk³`.
* `quarter_discriminant`: the quarter discriminant of that quadratic in `ω` equals
  `(ρ₁+ρ₂)(gkΔρ + γk³) - k²ρ₁ρ₂(U₁-U₂)²`.
* `vortex_sheet_growth`: for equal densities and no restoring force the growth rate is
  `k√(ρ²ΔU²/(2ρ)²) = kΔU/2`.
* `restoring_amgm`: `4ab ≤ (a/k + bk)²` (so `a/k + bk ≥ 2√(ab)`), with equality at
  `k = √(a/b)` (`restoring_min_at`).
* `mixing_energy`: `½(U² + (U+D)²) - (U + D/2)² = D²/4`, the kinetic energy freed when two
  parcels share their momentum (the energy argument for `Ri < 1/4`).
* `thin_layer_limit`: `(1-2α)² - (1 - 4α + 8α²) = -4α²`, the small-`α` check of
  Rayleigh's piecewise-linear shear layer.

Numbers (air over water, `ρ₁ = 1000`, `ρ₂ = 1.2`, `g = 9.81`, `γ = 0.073`):
* `kstar_bounds`: `k* = √(gΔρ/γ) ∈ (366.3, 366.4) m⁻¹`; `lambda_star_bounds`:
  `2π/k* ∈ (0.01714, 0.01716) m`;
* `root_bounds`: `√(gγΔρ) ∈ (26.74, 26.75)`; `ucrit_bounds`: `ΔU_crit ∈ (6.67, 6.69) m/s`;
* `vortex_example`, `richardson_examples`: `0.628·2/2`, `Ri = 0.25` and `0.0625`.

No experimental axiom. The inputs (`γ = 0.073 N/m`, `ρ_air = 1.2 kg/m³`, `N ≈ 0.01 s⁻¹`)
are round textbook values used as exact inputs. Not checked here: the cutoff `α = 0.6392`
and the maximum `0.201` of the piecewise-linear layer (computed numerically), Michalke's
numbers for the tanh profile (quoted), and the growth rates at 10 m/s.
-/

namespace WikiPhysics.KelvinHelmholtzInstability

noncomputable section

theorem kinematic_to_pressure (w a k : ℂ) (hk : k ≠ 0) :
    -Complex.I * w * (-Complex.I * w * a / k) = -(w ^ 2 * a / k) := by
  linear_combination (w ^ 2 * a / k) * Complex.I_sq

theorem dynamic_condition (ρ1 ρ2 U1 U2 g γ k a ω : ℂ) (hk : k ≠ 0) (ha : a ≠ 0) :
    ρ1 * ((ω - k * U1) ^ 2 / k - g) * a - (-ρ2 * ((ω - k * U2) ^ 2 / k + g) * a) = γ * k ^ 2 * a ↔
      ρ1 * (ω - k * U1) ^ 2 + ρ2 * (ω - k * U2) ^ 2 = g * k * (ρ1 - ρ2) + γ * k ^ 3 := by
  constructor
  · intro h
    have e : a / k * (ρ1 * (ω - k * U1) ^ 2 + ρ2 * (ω - k * U2) ^ 2
        - (g * k * (ρ1 - ρ2) + γ * k ^ 3)) = 0 := by
      have : a / k * (ρ1 * (ω - k * U1) ^ 2 + ρ2 * (ω - k * U2) ^ 2
          - (g * k * (ρ1 - ρ2) + γ * k ^ 3))
          = ρ1 * ((ω - k * U1) ^ 2 / k - g) * a - (-ρ2 * ((ω - k * U2) ^ 2 / k + g) * a)
            - γ * k ^ 2 * a := by
        first | (field_simp; ring) | field_simp
      rw [this, h]; ring
    have hak : a / k ≠ 0 := div_ne_zero ha hk
    have := (mul_eq_zero.mp e).resolve_left hak
    linear_combination this
  · intro h
    have : ρ1 * ((ω - k * U1) ^ 2 / k - g) * a - (-ρ2 * ((ω - k * U2) ^ 2 / k + g) * a)
        = a / k * (ρ1 * (ω - k * U1) ^ 2 + ρ2 * (ω - k * U2) ^ 2) - g * (ρ1 - ρ2) * a := by
      first | (field_simp; ring) | field_simp
    rw [this, h]
    first | (field_simp; ring) | field_simp

theorem quarter_discriminant (ρ1 ρ2 U1 U2 g γ k : ℝ) :
    (k * (ρ1 * U1 + ρ2 * U2)) ^ 2
      - (ρ1 + ρ2) * (k ^ 2 * (ρ1 * U1 ^ 2 + ρ2 * U2 ^ 2) - g * k * (ρ1 - ρ2) - γ * k ^ 3)
      = (ρ1 + ρ2) * (g * k * (ρ1 - ρ2) + γ * k ^ 3) - k ^ 2 * ρ1 * ρ2 * (U1 - U2) ^ 2 := by
  ring

theorem vortex_sheet_growth (ρ k dU : ℝ) (hρ : 0 < ρ) (hdU : 0 ≤ dU) :
    k * Real.sqrt (ρ * ρ * dU ^ 2 / (ρ + ρ) ^ 2) = k * dU / 2 := by
  have h2 : ρ + ρ ≠ 0 := (by linarith : (0:ℝ) < ρ + ρ).ne'
  have h : ρ * ρ * dU ^ 2 / (ρ + ρ) ^ 2 = (dU / 2) ^ 2 := by
    first | (field_simp; ring) | field_simp
  rw [h, Real.sqrt_sq (by linarith)]; ring

theorem restoring_amgm (a b k : ℝ) (hk : 0 < k) :
    4 * a * b ≤ (a / k + b * k) ^ 2 := by
  have hk' : k ≠ 0 := hk.ne'
  have key : (a / k + b * k) ^ 2 = (a / k - b * k) ^ 2 + 4 * a * b := by
    first | (field_simp; ring) | field_simp
  rw [key]; nlinarith [sq_nonneg (a / k - b * k)]

theorem restoring_min_at (a b : ℝ) (ha : 0 ≤ a) (hb : 0 < b) :
    b * (Real.sqrt (a / b)) ^ 2 = a := by
  rw [Real.sq_sqrt (div_nonneg ha hb.le)]; field_simp

theorem mixing_energy (U D : ℝ) :
    (1 / 2) * (U ^ 2 + (U + D) ^ 2) - (U + D / 2) ^ 2 = D ^ 2 / 4 := by ring

theorem thin_layer_limit (α : ℝ) :
    (1 - 2 * α) ^ 2 - (1 - 4 * α + 8 * α ^ 2) = -4 * α ^ 2 := by ring

/-! ## Numbers: air over water -/

def kstar : ℝ := Real.sqrt (9.81 * 998.8 / 0.073)

theorem kstar_bounds : 366.3 < kstar ∧ kstar < 366.4 := by
  unfold kstar; constructor
  · rw [Real.lt_sqrt (by norm_num)]; norm_num
  · rw [Real.sqrt_lt' (by norm_num)]; norm_num

theorem lambda_star_bounds : 0.01714 < 2 * Real.pi / kstar ∧ 2 * Real.pi / kstar < 0.01716 := by
  obtain ⟨h1, h2⟩ := kstar_bounds
  have p1 := Real.pi_gt_d4
  have p2 := Real.pi_lt_d4
  have hk : 0 < kstar := by linarith
  constructor
  · rw [lt_div_iff₀ hk]; nlinarith
  · rw [div_lt_iff₀ hk]; nlinarith

def root : ℝ := Real.sqrt (9.81 * 0.073 * 998.8)

theorem root_bounds : 26.74 < root ∧ root < 26.75 := by
  unfold root; constructor
  · rw [Real.lt_sqrt (by norm_num)]; norm_num
  · rw [Real.sqrt_lt' (by norm_num)]; norm_num

def ucrit : ℝ := Real.sqrt (2 * (1000 + 1.2) / (1000 * 1.2) * root)

theorem ucrit_bounds : 6.67 < ucrit ∧ ucrit < 6.69 := by
  obtain ⟨h1, h2⟩ := root_bounds
  unfold ucrit; constructor
  · rw [Real.lt_sqrt (by norm_num)]; norm_num; linarith
  · rw [Real.sqrt_lt' (by norm_num)]; norm_num; linarith

theorem vortex_example : (0.628 : ℝ) * 2 / 2 = 0.628 := by norm_num

theorem richardson_examples :
    (0.01 : ℝ) ^ 2 / (10 / 500) ^ 2 = 0.25 ∧ (0.01 : ℝ) ^ 2 / (10 / 250) ^ 2 = 0.0625 := by
  norm_num

end

end WikiPhysics.KelvinHelmholtzInstability
