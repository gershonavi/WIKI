import WikiPhysics.Basic

/-!
# Moment (physics) (מומנט (פיזיקה))

* Lever (Archimedes): 3 kg at 1 m balances 1 kg at 3 m.
* First moment about a: Σ qᵢ(xᵢ − a) = Σ qᵢxᵢ − aΣqᵢ — independent of a exactly when Σqᵢ = 0
  (a dipole of a neutral pair: q(x₁ − a) − q(x₂ − a) = q(x₁ − x₂)).
* Parallel-axis theorem for any finite set of point masses.
* Axial potential of a dipole: q/(r − d/2) − q/(r + d/2) = qd/(r² − d²/4).
* Earth: moment of inertia factor C/MR² = 0.3307 (from precession). A uniform Earth (0.4) and a
  core + uniform mantle (≈ 0.3464, with the right mean density 5.50 g/cm³) are both excluded:
  the mantle itself must get denser with depth.
-/

namespace WikiPhysics.MomentPhysics

open Finset

theorem lever : (3 : ℝ) * 1 = 1 * 3 := by norm_num

theorem first_moment_shift {ι : Type*} (s : Finset ι) (q x : ι → ℝ) (a : ℝ) :
    ∑ i ∈ s, q i * (x i - a) = ∑ i ∈ s, q i * x i - a * ∑ i ∈ s, q i := by
  rw [mul_sum, ← sum_sub_distrib]
  exact sum_congr rfl (fun i _ => by ring)

theorem neutral_independent {ι : Type*} (s : Finset ι) (q x : ι → ℝ) (a b : ℝ)
    (h : ∑ i ∈ s, q i = 0) :
    ∑ i ∈ s, q i * (x i - a) = ∑ i ∈ s, q i * (x i - b) := by
  rw [first_moment_shift, first_moment_shift, h]; ring

theorem dipole_pair (q x₁ x₂ a : ℝ) : q * (x₁ - a) + (-q) * (x₂ - a) = q * (x₁ - x₂) := by ring

theorem parallel_axis {ι : Type*} (s : Finset ι) (m x : ι → ℝ) (a M X : ℝ)
    (hM : ∑ i ∈ s, m i = M) (hX : ∑ i ∈ s, m i * x i = M * X) :
    ∑ i ∈ s, m i * (x i - a) ^ 2 = ∑ i ∈ s, m i * (x i - X) ^ 2 + M * (X - a) ^ 2 := by
  have e : ∀ i ∈ s, m i * (x i - a) ^ 2
      = m i * (x i - X) ^ 2 + (2 * (X - a)) * (m i * x i) - (2 * (X - a) * X - (X - a) ^ 2) * m i :=
    fun i _ => by ring
  rw [sum_congr rfl e, sum_sub_distrib, sum_add_distrib, ← mul_sum, ← mul_sum, hX, hM]
  ring

theorem dipole_axis (q r d : ℝ) (h1 : r - d / 2 ≠ 0) (h2 : r + d / 2 ≠ 0) (h3 : r ^ 2 - d ^ 2 / 4 ≠ 0) :
    q / (r - d / 2) - q / (r + d / 2) = q * d / (r ^ 2 - d ^ 2 / 4) := by
  rw [div_sub_div _ _ h1 h2, show (r - d / 2) * (r + d / 2) = r ^ 2 - d ^ 2 / 4 by ring]
  congr 1; ring

/-! ## The Earth -/

/-- Uniform sphere: ∫₀^R r² · (2/3)r² · 4πr²ρ dr / (M R²) = 2/5. Two layers of densities ρc (r < aR)
and ρm: C/MR² = (2/5)(ρc a⁵ + ρm(1 − a⁵))/(ρc a³ + ρm(1 − a³)). -/
noncomputable def twoLayer (ρc ρm a : ℝ) : ℝ :=
  2 / 5 * (ρc * a ^ 5 + ρm * (1 - a ^ 5)) / (ρc * a ^ 3 + ρm * (1 - a ^ 3))

theorem uniform_limit (ρ a : ℝ) (h : ρ ≠ 0) : twoLayer ρ ρ a = 2 / 5 := by
  unfold twoLayer; field_simp; ring

theorem two_layer_value : 0.3463 < twoLayer 10.9 4.45 0.546 ∧ twoLayer 10.9 4.45 0.546 < 0.3465 := by
  unfold twoLayer; constructor <;> norm_num

/-- Mean density of the two-layer model, ρc a³ + ρm(1 − a³). -/
theorem two_layer_density : (pm 5.514 0.02).mem (10.9 * 0.546 ^ 3 + 4.45 * (1 - 0.546 ^ 3)) := by
  unfold Bar.mem pm; norm_num

axiom moiFactor : ℝ
axiom moiFactor_bar : (pm 0.3307 0.0001).mem moiFactor

theorem uniform_earth_excluded : ¬ (pm 0.3307 0.0001).mem (2 / 5) := by
  unfold Bar.mem pm; norm_num

theorem two_layer_excluded : ¬ (pm 0.3307 0.0001).mem (twoLayer 10.9 4.45 0.546) := by
  unfold Bar.mem pm twoLayer; norm_num

end WikiPhysics.MomentPhysics
