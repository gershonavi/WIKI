import WikiPhysics.Basic

/-!
# Superheating — worked numbers

* Young–Laplace: a bubble of radius r has excess pressure 2σ/r; with σ(100 °C) = 0.058918 N/m,
  r = 1 μm gives 1.178 bar, r = 10 μm gives 0.118 bar;
* the half-bubble force balance: Δp·πr² = σ·2πr ⇒ Δp = 2σ/r;
* homogeneous nucleation barrier W* = 16πσ³/(3Δp²); critical radius r* = 2σ/Δp ≈ 3 nm at 303 °C;
* gold, White et al. (Nature 2025): ions at 19 000 ± 4 000 K in a crystalline film (inelastic X-ray
  Doppler width). The Doppler relation T = m c²/(8 k_B ln 2) · (ΔE/2E₀)² with ΔE = 105 meV, E₀ = 7491.9 eV
  gives about 18 900 K, inside the bar; the "entropy catastrophe" ceiling 3T_m ≈ 4 012 K as an upper bound
  for a crystal is excluded.
-/

namespace WikiPhysics.Superheating

theorem laplace_force_balance (σ r : ℝ) (hr : 0 < r) : (2 * σ / r) * (Real.pi * r ^ 2) = σ * (2 * Real.pi * r) := by
  field_simp; ring

theorem laplace_1um : (2 * 0.058918 : ℝ) / 1e-6 = 117836 := by norm_num
theorem laplace_10um : (2 * 0.058918 : ℝ) / 1e-5 = 11783.6 := by norm_num

/-- Critical radius at 303 °C: σ = 0.01380 N/m, Δp = 8.83 MPa ⇒ r* ∈ (3.1, 3.2) nm. -/
theorem critical_radius : (3.1e-9 : ℝ) < 2 * 0.01380 / 8.83e6 ∧ (2 * 0.01380 : ℝ) / 8.83e6 < 3.2e-9 := by
  constructor <;> norm_num

/-- K = m c² (ΔE/2E₀)² / (8 k_B) for gold, ΔE = 0.105 eV (all energies in eV). -/
noncomputable def K : ℝ := 196.96657 * 931.4941e6 * (0.105 / (2 * 7491.9)) ^ 2 / (8 * 8.617333262e-5)

theorem K_value : (13069 : ℝ) < K ∧ K < 13070 := by
  unfold K; constructor <;> norm_num

/-- White et al. 2025: 19 000 ± 4 000 K. -/
axiom T_exp : ℝ
axiom T_measured : (pm 19000 4000).mem T_exp

theorem doppler_within_error_bar : (pm 19000 4000).mem (K / Real.log 2) := by
  have h1 := Real.log_two_gt_d9
  have h2 := Real.log_two_lt_d9
  have hK := K_value
  have hL : 0 < Real.log 2 := by linarith
  constructor
  · show (19000:ℝ) - 4000 ≤ K / Real.log 2
    rw [le_div_iff₀ hL]; nlinarith
  · show K / Real.log 2 ≤ (19000:ℝ) + 4000
    rw [div_le_iff₀ hL]; nlinarith

/-- The entropy-catastrophe ceiling 3 T_m (T_m = 1337.33 K) lies below the bar: excluded as a limit. -/
theorem entropy_catastrophe_excluded : ¬ (pm 19000 4000).mem (3 * 1337.33) := by
  rintro ⟨h1, h2⟩; revert h1 h2; norm_num

/-- Even the lower end of the bar is over 11 T_m. -/
theorem over_eleven_Tm : (11 : ℝ) * 1337.33 < 19000 - 4000 := by norm_num

end WikiPhysics.Superheating
