import WikiPhysics.Basic

/-!
# Hypersound (היפרסאונד)

No experimental axiom. Sound velocities and refractive indices (water 1500 m/s, n = 1.33;
fused silica 5970 m/s, n = 1.46) and the water absorption `α/f² = 2.5 × 10⁻¹⁴ s²/m` are input numbers.

Exact checks:
* Brillouin geometry: for `|k_s| = |k_i| = k`, the scattering vector obeys
  `q² = 2k²(1 − cos θ) = (2k sin(θ/2))²`;
* back-scattering shifts at 532 nm, `2 n v/λ`: water 7.50 GHz, fused silica between 32.76 and 32.77 GHz;
* zone-edge limit of a monatomic chain: with `v_s = a √(K/m)` and `ω_max = 2√(K/m)`, `ω_max = 2 v_s/a`;
  for `a = 0.3 nm`, `v_s = 5000 m/s`, `f_max = ω_max/2π` is between 5.30 and 5.31 THz;
* acoustic wavelength of 1 GHz in air (343 m/s): 343 nm, five times the mean free path of air
  molecules at normal conditions (68 nm, input);
* water at 1 GHz: `α = 2.5 × 10⁴ m⁻¹`, i.e. an amplitude decay length of 40 µm.
-/

namespace WikiPhysics.Hypersound

open Real

theorem brillouin_geometry (k θ : ℝ) :
    2 * k ^ 2 * (1 - Real.cos θ) = (2 * k * Real.sin (θ / 2)) ^ 2 := by
  have h : Real.cos θ = 1 - 2 * Real.sin (θ / 2) ^ 2 := by
    have h1 : Real.cos θ = Real.cos (2 * (θ / 2)) := by ring_nf
    rw [h1, Real.cos_two_mul]
    have := Real.sin_sq_add_cos_sq (θ / 2)
    linarith
  rw [h]; ring

theorem backscatter_water : 2 * 1.33 * 1500 / (532e-9 : ℝ) = 7.5e9 := by norm_num

theorem backscatter_silica :
    32.76e9 < 2 * 1.46 * 5970 / (532e-9 : ℝ) ∧ 2 * 1.46 * 5970 / (532e-9 : ℝ) < 32.77e9 := by
  constructor <;> norm_num

theorem zone_edge (a w0 : ℝ) (ha : a ≠ 0) : 2 * w0 = 2 * (a * w0) / a := by
  field_simp <;> ring

theorem zone_edge_numeric :
    5.30e12 < 2 * 5000 / 3e-10 / (2 * π) ∧ 2 * 5000 / 3e-10 / (2 * π) < 5.31e12 := by
  have h1 := Real.pi_gt_d4
  have h2 := Real.pi_lt_d4
  have hp := Real.pi_pos
  constructor
  · rw [lt_div_iff₀ (by positivity)]; nlinarith
  · rw [div_lt_iff₀ (by positivity)]; nlinarith

theorem air_wavelength : (343 : ℝ) / 1e9 = 343e-9 ∧ (343e-9 : ℝ) / 68e-9 > 5 := by
  constructor <;> norm_num

theorem water_absorption : (2.5e-14 : ℝ) * (1e9) ^ 2 = 2.5e4 ∧ 1 / (2.5e4 : ℝ) = 40e-6 := by
  constructor <;> norm_num

end WikiPhysics.Hypersound
