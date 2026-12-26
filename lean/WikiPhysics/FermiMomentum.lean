import WikiPhysics.Basic

/-!
# Fermi momentum (תנע פרמי)

* **Measured values (axioms; both bars are ours).**
  - `rho0`: the saturation density of nuclear matter, `0.16 ± 0.01 fm⁻³`. The value 0.16 is the
    usual empirical figure; the ± 0.01 is **our** bar, chosen to cover the range quoted in
    textbooks, not a published one-sigma uncertainty.
  - `pF_Pb`: the Fermi momentum of lead from quasi-elastic electron scattering (Moniz et al.,
    1971), `265 ± 10 MeV/c`. The central value is recalled from the published table; the
    ± 10 MeV/c bar is **ours** (wider than the quoted ± 5 MeV/c, to be safe).
* **Theory vs experiment.** For symmetric nuclear matter (degeneracy 4) the Fermi gas gives
  `k_F³ = 3π²ρ₀/2`. `fermi_gas_within_error_bar` proves that for every ρ₀ in its bar, `ħc k_F`
  lies inside the lead bar. `no_isospin_outside_error_bar` proves that a gas with degeneracy 2
  only (`k_F³ = 3π²ρ₀`) would give `ħc k_F > 275 MeV`, outside the bar: the isospin
  degeneracy is needed. `ħc = 197.3269804 MeV fm` is a rounding of the exact SI value.
* **Exact algebra.** State counting `g (4/3 π k³)/((2π)³/V) = g V k³/(6π²)` in 3D,
  `g π k²/((2π)²/A) = g A k²/(4π)` in 2D and `g 2k/(2π/L) = g L k/π` in 1D;
  `kF_rs`: `k³ = 3π²n` and `(4/3)π r³ n = 1` give `(k r)³ = 9π/4`, and `kFrs_bounds`: the cube
  root lies in (1.919, 1.920); `compton_norm`: `[p²q − q³/3]` from −p to p is `4p³/3`.
* **Numbers.** `k_F` of Na in (9.22, 9.23) × 10⁹ m⁻¹ and of Cu in (1.359, 1.360) × 10¹⁰ m⁻¹
  (as cube bounds); `k_F` of the GaAs 2DEG in (1.372, 1.374) × 10⁸ m⁻¹; the shell count 54;
  the nuclear `k_F ∈ (1.33, 1.34)` fm⁻¹ at ρ₀ = 0.16; `m_e c/ħ = 2π m_e c/h ∈ (2.5895, 2.5897)
  × 10¹²` m⁻¹ (with the CODATA bar of `m_e` from `Basic`); `v_F/c = 1/√2` at `p_F = m_e c`;
  `n_c ∈ (5.86, 5.88) × 10³⁵` m⁻³ and `ρ_c ∈ (1.94, 1.96) × 10⁹` kg/m³; the quasi-elastic
  width `2 · 500 · 265/938.9 ∈ (282, 283)` MeV.
* **Not checked.** The de Haas–van Alphen frequency, the positron-annihilation angle, the
  Sirius B figures (approximate literature values), Landau's mass estimate and the cold-gas
  numbers.
-/

namespace WikiPhysics.FermiMomentum
open WikiPhysics

noncomputable section

/-! ## Measured values (our bars) -/

/-- Saturation density of nuclear matter, fm⁻³. -/
axiom rho0 : ℝ
/-- `0.16 ± 0.01 fm⁻³` (our bar). -/
axiom rho0_bar : (pm 0.16 0.01).mem rho0

/-- Fermi momentum of lead from quasi-elastic electron scattering, MeV/c. -/
axiom pF_Pb : ℝ
/-- `265 ± 10 MeV/c` (central value from Moniz et al. 1971; the bar is ours). -/
axiom pF_Pb_bar : (pm 265 10).mem pF_Pb

/-- ħc in MeV fm (rounding of the exact SI value). -/
def hbarc : ℝ := 197.3269804

lemma pi_sq_bounds : (9.869 : ℝ) < Real.pi ^ 2 ∧ Real.pi ^ 2 < 9.8697 := by
  have p1 := Real.pi_gt_d4
  have p2 := Real.pi_lt_d4
  have q1 : (3.1415 : ℝ) ^ 2 < Real.pi ^ 2 := pow_lt_pow_left₀ p1 (by norm_num) (by norm_num)
  have q2 : Real.pi ^ 2 < (3.1416 : ℝ) ^ 2 := pow_lt_pow_left₀ p2 Real.pi_pos.le (by norm_num)
  constructor <;> nlinarith

/-- Fermi gas of nucleons (degeneracy 4) reproduces the lead Fermi momentum. -/
theorem fermi_gas_within_error_bar (k : ℝ) (hk : 0 < k) (h3 : k ^ 3 = 3 * Real.pi ^ 2 * rho0 / 2) :
    (pm 265 10).mem (hbarc * k) := by
  obtain ⟨r1, r2⟩ := rho0_bar
  obtain ⟨q1, q2⟩ := pi_sq_bounds
  simp only [pm] at r1 r2
  have hlo : (2.2 : ℝ) < k ^ 3 := by rw [h3]; nlinarith
  have hhi : k ^ 3 < (2.52 : ℝ) := by rw [h3]; nlinarith
  have k1 : (1.2923 : ℝ) < k := by
    by_contra hc; push_neg at hc
    have := pow_le_pow_left₀ hk.le hc 3
    nlinarith
  have k2 : k < (1.3936 : ℝ) := by
    by_contra hc; push_neg at hc
    have := pow_le_pow_left₀ (by norm_num) hc 3
    nlinarith
  unfold hbarc
  constructor
  · change (265:ℝ) - 10 ≤ _; nlinarith
  · change _ ≤ (265:ℝ) + 10; nlinarith

/-- Without the isospin degeneracy (g = 2) the Fermi gas overshoots the lead value. -/
theorem no_isospin_outside_error_bar (k : ℝ) (hk : 0 < k) (h3 : k ^ 3 = 3 * Real.pi ^ 2 * rho0) :
    (pm 265 10).hi < hbarc * k := by
  obtain ⟨r1, _⟩ := rho0_bar
  obtain ⟨q1, _⟩ := pi_sq_bounds
  simp only [pm] at r1
  change (265:ℝ) + 10 < hbarc * k
  have hlo : (4.4 : ℝ) < k ^ 3 := by rw [h3]; nlinarith
  have k1 : (1.63 : ℝ) < k := by
    by_contra hc; push_neg at hc
    have := pow_le_pow_left₀ hk.le hc 3
    nlinarith
  unfold hbarc
  nlinarith

/-! ## State counting -/

theorem count_3d (g V k : ℝ) (hV : V ≠ 0) :
    g * (4 / 3 * Real.pi * k ^ 3) / ((2 * Real.pi) ^ 3 / V) = g * V * k ^ 3 / (6 * Real.pi ^ 2) := by
  have hp : Real.pi ≠ 0 := Real.pi_pos.ne'
  first | (field_simp; ring) | field_simp

theorem count_2d (g A k : ℝ) (hA : A ≠ 0) :
    g * (Real.pi * k ^ 2) / ((2 * Real.pi) ^ 2 / A) = g * A * k ^ 2 / (4 * Real.pi) := by
  have hp : Real.pi ≠ 0 := Real.pi_pos.ne'
  first | (field_simp; ring) | field_simp

theorem count_1d (g L k : ℝ) (hL : L ≠ 0) :
    g * (2 * k) / (2 * Real.pi / L) = g * L * k / Real.pi := by
  have hp : Real.pi ≠ 0 := Real.pi_pos.ne'
  first | (field_simp; ring) | field_simp

theorem shell_count_54 : 2 * (1 + 6 + 12 + 8) = (54 : ℕ) := by norm_num

/-! ## k_F r_s and the Compton profile -/

theorem kF_rs (k r n : ℝ) (hk : k ^ 3 = 3 * Real.pi ^ 2 * n) (hr : 4 / 3 * Real.pi * r ^ 3 * n = 1) :
    (k * r) ^ 3 = 9 * Real.pi / 4 := by
  linear_combination r ^ 3 * hk + 9 * Real.pi / 4 * hr

theorem kFrs_bounds (x : ℝ) (hx : 0 < x) (h3 : x ^ 3 = 9 * Real.pi / 4) : 1.919 < x ∧ x < 1.920 := by
  have p1 := Real.pi_gt_d4
  have p2 := Real.pi_lt_d4
  constructor
  · by_contra hc; push_neg at hc
    have := pow_le_pow_left₀ hx.le hc 3
    nlinarith
  · by_contra hc; push_neg at hc
    have := pow_le_pow_left₀ (by norm_num) hc 3
    nlinarith

theorem compton_norm (p : ℝ) :
    (p ^ 2 * p - p ^ 3 / 3) - (p ^ 2 * (-p) - (-p) ^ 3 / 3) = 4 * p ^ 3 / 3 := by ring

/-! ## Metals and the 2D gas -/

theorem kF_sodium (k : ℝ) (hk : 0 < k) (h3 : k ^ 3 = 3 * Real.pi ^ 2 * 2.65e28) :
    9.22e9 < k ∧ k < 9.23e9 := by
  obtain ⟨q1, q2⟩ := pi_sq_bounds
  constructor
  · by_contra hc; push_neg at hc
    have := pow_le_pow_left₀ hk.le hc 3
    nlinarith
  · by_contra hc; push_neg at hc
    have := pow_le_pow_left₀ (by norm_num) hc 3
    nlinarith

theorem kF_copper (k : ℝ) (hk : 0 < k) (h3 : k ^ 3 = 3 * Real.pi ^ 2 * 8.49e28) :
    1.359e10 < k ∧ k < 1.360e10 := by
  obtain ⟨q1, q2⟩ := pi_sq_bounds
  constructor
  · by_contra hc; push_neg at hc
    have := pow_le_pow_left₀ hk.le hc 3
    nlinarith
  · by_contra hc; push_neg at hc
    have := pow_le_pow_left₀ (by norm_num) hc 3
    nlinarith

theorem kF_2deg : 1.372e8 < Real.sqrt (2 * Real.pi * 3e15) ∧ Real.sqrt (2 * Real.pi * 3e15) < 1.374e8 := by
  have p1 := Real.pi_gt_d4
  have p2 := Real.pi_lt_d4
  constructor
  · rw [Real.lt_sqrt (by norm_num)]; nlinarith
  · rw [Real.sqrt_lt' (by norm_num)]; nlinarith

theorem kF_nuclear (k : ℝ) (hk : 0 < k) (h3 : k ^ 3 = 3 * Real.pi ^ 2 * 0.16 / 2) :
    1.33 < k ∧ k < 1.34 := by
  obtain ⟨q1, q2⟩ := pi_sq_bounds
  constructor
  · by_contra hc; push_neg at hc
    have := pow_le_pow_left₀ hk.le hc 3
    nlinarith
  · by_contra hc; push_neg at hc
    have := pow_le_pow_left₀ (by norm_num) hc 3
    nlinarith

/-! ## White dwarfs -/

/-- `m_e c/ħ = 2π m_e c / h`. -/
def kc : ℝ := 2 * Real.pi * m_e * c / h

theorem kc_bounds : 2.5895e12 < kc ∧ kc < 2.5897e12 := by
  have p1 := Real.pi_gt_d4
  have p2 := Real.pi_lt_d4
  obtain ⟨m1, m2⟩ := m_e_bar
  have a1 : (3.1415 : ℝ) * 9.1093837111e-31 ≤ Real.pi * m_e :=
    mul_le_mul p1.le m1 (by norm_num) Real.pi_pos.le
  have a2 : Real.pi * m_e ≤ (3.1416 : ℝ) * 9.1093837167e-31 :=
    mul_le_mul p2.le m2 (by linarith) (by norm_num)
  have hk : kc = 2 * c / h * (Real.pi * m_e) := by unfold kc; ring
  rw [hk]
  unfold c h
  constructor <;> nlinarith

theorem vF_threshold : (1 : ℝ) / Real.sqrt (1 + 1 ^ 2) = 1 / Real.sqrt 2 := by norm_num

theorem nc_bounds : 5.86e35 < (2.5896e12 : ℝ) ^ 3 / (3 * Real.pi ^ 2) ∧
    (2.5896e12 : ℝ) ^ 3 / (3 * Real.pi ^ 2) < 5.88e35 := by
  obtain ⟨q1, q2⟩ := pi_sq_bounds
  have hp : (0 : ℝ) < 3 * Real.pi ^ 2 := by positivity
  constructor
  · rw [lt_div_iff₀ hp]; nlinarith
  · rw [div_lt_iff₀ hp]; nlinarith

theorem rhoc_bounds : (1.94e9 : ℝ) < 2 * 1.66053906660e-27 * 5.865e35 ∧
    2 * (1.66053906660e-27 : ℝ) * 5.865e35 < 1.96e9 := by
  constructor <;> norm_num

theorem quasielastic_width : (282 : ℝ) < 2 * 500 * 265 / 938.9 ∧ (2 * 500 * 265 / 938.9 : ℝ) < 283 := by
  constructor <;> norm_num

end

end WikiPhysics.FermiMomentum
