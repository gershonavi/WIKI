import WikiPhysics.Basic

/-!
# Feynman checkerboard (לוח השחמט של פיינמן)

Units ħ = c = 1, time step ε, amplitude per turn a = −iεm. The one-step rule
  ψ_R(n, s+1) = ψ_R(n−1, s) + a ψ_L(n−1, s),  ψ_L(n, s+1) = ψ_L(n+1, s) + a ψ_R(n+1, s)
reproduces the path sum. All statements below hold for an arbitrary commutative-ring element `a`.

* Hand count (start direction R): after 3 steps ψ_R(−1) = a², ψ_L(−1) = a + a³, ψ_R(1) = 2a², ψ_L(1) = a;
  after 4 steps ψ_R(0) = 2a² + a⁴ and ψ_L(0) = a + 2a³ — checked against the recursion.
* Continuum: (∂_t + ∂_x)ψ_R = −imψ_L, (∂_t − ∂_x)ψ_L = −imψ_R ⇒ Klein–Gordon, since (−im)² = −m².
* Transfer matrix at momentum p: eigenvalues λ = cos pε ± i√(sin²pε + ε²m²) solve
  λ² − 2λ cos pε + 1 + ε²m² = 0, and |λ|² = 1 + ε²m² (slightly non-unitary);
  over n steps the growth (1 + ε²m²)ⁿ ≤ exp(nε²m²) = exp(εm²t) → 1 as ε → 0.
* Bessel limit: with R = (t+x)/2ε right steps and L = (t−x)/2ε left steps, ε²RL = (t² − x²)/4.
* Kac (real turning weight a ≠ 0) cannot give stationary oscillation: |1 ± a| = 1 forces a = 0.
* Corner rate mc²/ħ ⇔ length scale ħ/(m_e c): from exact h, c and m_e (CODATA 2022) the reduced
  Compton wavelength lies in the CODATA bar 3.8615926744(12)·10⁻¹³ m (2σ bar used).
-/

namespace WikiPhysics.FeynmanCheckerboard

open Real

section HandCount
variable {α : Type*} [CommRing α] (a : α)

/-- 4-step amplitudes at x = 0 from the 3-step ones (x = ∓1). -/
theorem four_step_R : a ^ 2 + a * (a + a ^ 3) = 2 * a ^ 2 + a ^ 4 := by ring

/-- ψ_L(0,4) = ψ_L(1,3) + a ψ_R(1,3) with ψ_L(1,3) = a (RRL) and ψ_R(1,3) = 2a² (LRR, RLR). -/
theorem four_step_L : a + a * (2 * a ^ 2) = a + 2 * a ^ 3 := by ring

end HandCount

theorem klein_gordon (m : ℝ) : (-Complex.I * m) * (-Complex.I * m) = -((m : ℂ) ^ 2) := by
  ring_nf; rw [Complex.I_sq]; ring

theorem transfer_eigenvalue (co si e m y : ℝ) (hcs : co ^ 2 + si ^ 2 = 1) (hy : y ^ 2 = si ^ 2 + e ^ 2 * m ^ 2) :
    (co ^ 2 - y ^ 2) - 2 * co * co + 1 + e ^ 2 * m ^ 2 = 0 ∧ (2 * co * y) - 2 * y * co = 0 := by
  constructor
  · linear_combination (-1 : ℝ) * hcs - hy
  · ring

theorem transfer_modulus (co si e m : ℝ) (hcs : co ^ 2 + si ^ 2 = 1) :
    co ^ 2 + (si ^ 2 + e ^ 2 * m ^ 2) = 1 + e ^ 2 * m ^ 2 := by linarith

theorem norm_growth (x : ℝ) (hx : 0 ≤ x) (n : ℕ) : (1 + x) ^ n ≤ Real.exp (n * x) := by
  calc (1 + x) ^ n ≤ (Real.exp x) ^ n :=
        pow_le_pow_left₀ (by linarith) (by linarith [Real.add_one_le_exp x]) n
    _ = Real.exp (n * x) := by rw [← Real.exp_nat_mul]

theorem bessel_argument (ε t x : ℝ) (hε : ε ≠ 0) :
    ε ^ 2 * ((t + x) / (2 * ε)) * ((t - x) / (2 * ε)) = (t ^ 2 - x ^ 2) / 4 := by
  have h : ε ^ 2 * ((t + x) / (2 * ε)) * ((t - x) / (2 * ε)) = (ε / ε) ^ 2 * ((t + x) * (t - x)) / 4 := by ring
  rw [h, div_self hε]; ring

theorem kac_no_oscillation (a : ℝ) (h1 : (1 + a) ^ 2 = 1) (h2 : (1 - a) ^ 2 = 1) : a = 0 := by
  nlinarith

/-! ## Compton wavelength -/

axiom lambdaC : ℝ
axiom lambdaC_bar : (pm 3.8615926744e-13 0.0000000024e-13).mem lambdaC

theorem compton_within_error_bar : (pm 3.8615926744e-13 0.0000000024e-13).mem (h / (2 * π * m_e * c)) := by
  obtain ⟨m1, m2⟩ := m_e_bar
  have p1 := Real.pi_gt_d20
  have p2 := Real.pi_lt_d20
  have hm : 0 < m_e := m_e_pos
  have q1 : 3.14159265358979323846 * 9.1093837111e-31 ≤ π * m_e :=
    mul_le_mul p1.le m1 (by norm_num) (by linarith)
  have q2 : π * m_e ≤ 3.14159265358979323847 * 9.1093837167e-31 :=
    mul_le_mul p2.le m2 hm.le (by norm_num)
  have hpos : 0 < 2 * π * m_e * c := by unfold c; positivity
  unfold Bar.mem pm
  constructor
  · rw [le_div_iff₀ hpos]; unfold h c
    nlinarith [q2]
  · rw [div_le_iff₀ hpos]; unfold h c
    nlinarith [q1]

end WikiPhysics.FeynmanCheckerboard
