import WikiPhysics.Basic

/-!
# Maxwell–Boltzmann statistics (סטטיסטיקת מקסוול-בולצמן)

* The Lagrange condition ln gᵢ − ln Nᵢ − (α + β εᵢ) = 0 gives Nᵢ = gᵢ e^{−α−βεᵢ}.
* Normalization of the speed distribution: (a/π)^{3/2} · 4π · √π/(4 a^{3/2}) = 1.
* The speed density v² e^{−a v²} has zero slope at v² = 1/a: v_p = √(2k_BT/m).
* Degeneracy parameter nλ³ (λ = h/√(2π m k_B T)): air at 300 K and 1 atm, below 10⁻⁶ —
  classical; conduction electrons in copper at 300 K, above 6000 — not classical.
* Experiment: the molar heat capacity of copper at 298.15 K is 24.44 J mol⁻¹ K⁻¹.
  Classical (Maxwell–Boltzmann) conduction electrons would add (3/2)R to the lattice's
  3R, i.e. 37.4 J mol⁻¹ K⁻¹ — excluded.
-/

namespace WikiPhysics.MaxwellBoltzmannStatistics

open Real

theorem lagrange_solution (g N α β ε : ℝ) (hg : 0 < g) (hN : 0 < N)
    (h : log g - log N - (α + β * ε) = 0) : N = g * exp (-(α + β * ε)) := by
  have h1 : log N = log g - (α + β * ε) := by linarith
  have := congrArg exp h1
  rw [exp_log hN, exp_sub, exp_log hg] at this
  rw [this, div_eq_mul_inv, ← exp_neg]

/-- (a/π)^{3/2} · 4π · √π / (4 a^{3/2}) = 1. -/
theorem normalization (a : ℝ) (ha : 0 < a) :
    (a / π) ^ ((3 : ℝ) / 2) * (4 * π) * (√π / (4 * a ^ ((3 : ℝ) / 2))) = 1 := by
  have hπ := Real.pi_pos
  have h1 : (a / π) ^ ((3 : ℝ) / 2) = a ^ ((3 : ℝ) / 2) / π ^ ((3 : ℝ) / 2) :=
    Real.div_rpow ha.le hπ.le _
  have h2 : π ^ ((3 : ℝ) / 2) = π * √π := by
    rw [show (3 : ℝ) / 2 = 1 + 1 / 2 by norm_num, Real.rpow_add hπ, Real.rpow_one,
      Real.sqrt_eq_rpow]
  have ha32 : 0 < a ^ ((3 : ℝ) / 2) := by positivity
  have hs : 0 < √π := Real.sqrt_pos.mpr hπ
  rw [h1, h2]
  field_simp

/-- d/dv (v² e^{−a v²}) = 2v e^{−a v²}(1 − a v²). -/
theorem speed_peak (a v : ℝ) :
    HasDerivAt (fun x => x ^ 2 * exp (-(a * x ^ 2)))
      (2 * v * exp (-(a * v ^ 2)) * (1 - a * v ^ 2)) v := by
  have h1 : HasDerivAt (fun x : ℝ => x ^ 2) (2 * v) v := by
    simpa using hasDerivAt_pow 2 v
  have hin : HasDerivAt (fun x : ℝ => -(a * x ^ 2)) (-(a * (2 * v))) v := by
    simpa using ((hasDerivAt_pow 2 v).const_mul a).neg
  have h2 := hin.exp
  have := h1.mul h2
  convert this using 1
  ring

theorem peak_at (a v : ℝ) (h : a * v ^ 2 = 1) :
    2 * v * exp (-(a * v ^ 2)) * (1 - a * v ^ 2) = 0 := by
  rw [h]; ring

/-- Electrons in copper: n = 8.47×10²⁸ m⁻³, T = 300 K. (nλ³)² = n² h⁶ / (2π m k T)³ > 6000². -/
theorem copper_degenerate :
    (6000 : ℝ) ^ 2 * (2 * π * 9.1093837e-31 * kB * 300) ^ 3 < (8.47e28) ^ 2 * h ^ 6 := by
  have hπ := Real.pi_lt_d4
  have hpos : 0 < 2 * π * 9.1093837e-31 * kB * 300 := by unfold kB; positivity
  have hlt : 2 * π * 9.1093837e-31 * kB * 300 < 2 * 3.1416 * 9.1093837e-31 * kB * 300 := by
    unfold kB; nlinarith
  have := pow_lt_pow_left₀ hlt hpos.le (by norm_num : (3 : ℕ) ≠ 0)
  have h2 : (6000 : ℝ) ^ 2 * (2 * 3.1416 * 9.1093837e-31 * kB * 300) ^ 3 < (8.47e28) ^ 2 * h ^ 6 := by
    unfold kB h; norm_num
  nlinarith

/-- Air: n = 2.45×10²⁵ m⁻³, N₂ mass 28 u, T = 300 K: (nλ³)² < (10⁻⁶)². -/
theorem air_classical :
    (2.45e25) ^ 2 * h ^ 6 < (1e-6 : ℝ) ^ 2 * (2 * π * (28 * 1.66054e-27) * kB * 300) ^ 3 := by
  have hπ := Real.pi_gt_d4
  have hpos : 0 < 2 * 3.1415 * (28 * 1.66054e-27) * kB * 300 := by unfold kB; positivity
  have hlt : 2 * 3.1415 * (28 * 1.66054e-27) * kB * 300 < 2 * π * (28 * 1.66054e-27) * kB * 300 := by
    unfold kB; nlinarith
  have := pow_lt_pow_left₀ hlt hpos.le (by norm_num : (3 : ℕ) ≠ 0)
  have h2 : (2.45e25 : ℝ) ^ 2 * h ^ 6 < (1e-6 : ℝ) ^ 2 * (2 * 3.1415 * (28 * 1.66054e-27) * kB * 300) ^ 3 := by
    unfold kB h; norm_num
  nlinarith

/-- Gas constant, J mol⁻¹ K⁻¹ (exact: N_A k_B). -/
noncomputable def R : ℝ := NA * kB

/-- Molar heat capacity of copper at 298.15 K (J mol⁻¹ K⁻¹). -/
axiom cpCu : ℝ
axiom cpCu_bar : (pm 24.44 0.05).mem cpCu

/-- Lattice (3R) plus classical electron gas (3R/2): 4.5 R ≈ 37.4 J mol⁻¹ K⁻¹. -/
theorem classical_electrons_excluded : ¬ (pm 24.44 0.05).mem (3 * R + 3 / 2 * R) := by
  unfold R NA kB
  rintro ⟨_, h2⟩
  norm_num at h2

end WikiPhysics.MaxwellBoltzmannStatistics
