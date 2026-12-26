import WikiPhysics.Basic

/-!
# Non-equilibrium charge carriers (נושאי מטען לא בשיווי משקל)

**No experimental axiom.** The article's worked example (an n-type silicon wafer with
N_D = 10¹⁵ cm⁻³, textbook mobilities, n_i = 9.65 × 10⁹ cm⁻³, a chosen generation rate and
lifetime) is an illustration with typical inputs, not a comparison with one published
measurement with an error bar.

What is checked:
* `dielectric_relaxation`: `ρ₀ e^{−t/τ_M}` solves `dρ/dt = −ρ/τ_M`;
  `tauM_silicon`: `11.7 · 8.854e-14 / 1 ∈ (1.035e-12, 1.037e-12)` s.
* `quasi_fermi_product`: `n_i e^{(F_n−E_i)/kT} · n_i e^{(E_i−F_p)/kT} = n_i² e^{(F_n−F_p)/kT}`.
* `current_quasi_fermi`: with `D = μ kT/q` and `dn/dx = n (F_n' − qE)/kT`, the drift plus
  diffusion current `q n μ E + q D dn/dx` equals `μ n F_n'`.
* `ambipolar`: eliminating the Dember field from `Γ_n = Γ_p` with `μ = c D` gives
  `D_a = (n+p) D_n D_p/(n D_n + p D_p)`; `ambipolar_high`: for `n = p` it is
  `2 D_n D_p/(D_n + D_p)`.
* `gain_formula`: `τ / (ℓ²/(μV)) = τ μ V/ℓ²`.
* `surface_lifetime_low`: `1/(1/τ_b + 2S/W)` with the article's numbers lies in
  (130.4, 130.5) μs; `surface_lifetime_high`: with `π² D/W²` (`D/W² = 40000/3` s⁻¹) it lies
  in (7.5, 7.6) μs.
* Numbers: `p₀ = n_i²/N_D = 93122.5`; the majority quasi-Fermi shift `kT ln 1.01` lies in
  (0.255, 0.259) meV (from `1 − 1/x ≤ ln x ≤ x − 1`); `Δσ`, `σ₀`, their ratio, the transit
  time and the gain 13.5; `D_n`, `D_p`; `D_a` at three injection levels; the PCD lifetime
  `6.93/ln 2 ∈ (9.99, 10.0)` μs.

Not checked: the logarithms `kT ln(n/n_i)` that give the quasi-Fermi positions 0.2988,
0.1795 and the splitting 0.478 eV (logarithms of large numbers), and the sine-mode
derivation of `π² D/W²`.
-/

namespace WikiPhysics.NonequilibriumCarriers
open WikiPhysics

noncomputable section

theorem dielectric_relaxation (ρ0 τM t : ℝ) (hτ : τM ≠ 0) :
    HasDerivAt (fun s => ρ0 * Real.exp (-s / τM)) (-(ρ0 * Real.exp (-t / τM)) / τM) t := by
  have h1 : HasDerivAt (fun s : ℝ => -s / τM) (-1 / τM) t := by
    have := (hasDerivAt_id' t).neg.div_const τM
    simpa using this
  have h2 := (h1.exp).const_mul ρ0
  convert h2 using 1
  field_simp

theorem tauM_silicon : (1.035e-12 : ℝ) < 11.7 * 8.854e-14 / 1 ∧ (11.7 : ℝ) * 8.854e-14 / 1 < 1.037e-12 := by
  constructor <;> norm_num

theorem quasi_fermi_product (ni Fn Fp Ei kT : ℝ) :
    (ni * Real.exp ((Fn - Ei) / kT)) * (ni * Real.exp ((Ei - Fp) / kT))
      = ni ^ 2 * Real.exp ((Fn - Fp) / kT) := by
  have h : (Fn - Ei) / kT + (Ei - Fp) / kT = (Fn - Fp) / kT := by ring
  calc (ni * Real.exp ((Fn - Ei) / kT)) * (ni * Real.exp ((Ei - Fp) / kT))
      = ni ^ 2 * (Real.exp ((Fn - Ei) / kT) * Real.exp ((Ei - Fp) / kT)) := by ring
    _ = ni ^ 2 * Real.exp ((Fn - Fp) / kT) := by rw [← Real.exp_add, h]

/-- Drift + diffusion with the Einstein relation is `μ n dF_n/dx`. -/
theorem current_quasi_fermi (q μ n E kT dF : ℝ) (hq : q ≠ 0) (hk : kT ≠ 0) :
    q * n * μ * E + q * (μ * kT / q) * (n * (dF - q * E) / kT) = μ * n * dF := by
  first | (field_simp; ring) | field_simp

/-- Ambipolar diffusion coefficient from `Γ_n = Γ_p` with `μ_n = c D_n`, `μ_p = c D_p`. -/
theorem ambipolar (c Dn Dp n p : ℝ) (hc : c ≠ 0) (hd : n * Dn + p * Dp ≠ 0) :
    (Dp * (c * Dn) * n + Dn * (c * Dp) * p) / ((c * Dn) * n + (c * Dp) * p)
      = (n + p) * Dn * Dp / (n * Dn + p * Dp) := by
  have h2 : (c * Dn) * n + (c * Dp) * p = c * (n * Dn + p * Dp) := by ring
  have h3 : Dp * (c * Dn) * n + Dn * (c * Dp) * p = c * ((n + p) * Dn * Dp) := by ring
  rw [h2, h3, mul_div_mul_left _ _ hc]

theorem ambipolar_high (Dn Dp n : ℝ) (hn : n ≠ 0) (hd : Dn + Dp ≠ 0) :
    (n + n) * Dn * Dp / (n * Dn + n * Dp) = 2 * Dn * Dp / (Dn + Dp) := by
  have h1 : (n + n) * Dn * Dp = n * (2 * Dn * Dp) := by ring
  have h2 : n * Dn + n * Dp = n * (Dn + Dp) := by ring
  rw [h1, h2, mul_div_mul_left _ _ hn]

theorem gain_formula (τ ℓ μ V : ℝ) (hℓ : ℓ ≠ 0) (hμ : μ ≠ 0) (hV : V ≠ 0) :
    τ / (ℓ ^ 2 / (μ * V)) = τ * μ * V / ℓ ^ 2 := by
  first | (field_simp; ring) | field_simp

/-! ## Worked numbers -/

theorem p0_value : (9.65e9 : ℝ) ^ 2 / 1e15 = 93122.5 := by norm_num

theorem majority_shift : (0.255e-3 : ℝ) < 0.025852 * Real.log 1.01 ∧
    0.025852 * Real.log 1.01 < 0.259e-3 := by
  have u := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 1.01 by norm_num)
  have l := Real.one_sub_inv_le_log_of_pos (show (0 : ℝ) < 1.01 by norm_num)
  have e1 : (1 : ℝ) - (1.01 : ℝ)⁻¹ = 1 / 101 := by norm_num
  rw [e1] at l
  constructor <;> nlinarith

theorem delta_sigma : (2.93e-3 : ℝ) < e * (1350 + 480) * 1e13 ∧ e * (1350 + 480) * 1e13 < 2.94e-3 := by
  unfold e; constructor <;> norm_num

theorem sigma0 : (0.2162 : ℝ) < e * 1350 * 1e15 ∧ e * 1350 * 1e15 < 0.2163 := by
  unfold e; constructor <;> norm_num

theorem relative_change : (1830 : ℝ) * 1e13 / (1350 * 1e15) < 0.0136 ∧
    (0.0135 : ℝ) < 1830 * 1e13 / (1350 * 1e15) := by
  constructor <;> norm_num

theorem transit_time : (0.1 : ℝ) ^ 2 / (1350 * 10) < 7.41e-7 ∧ (7.40e-7 : ℝ) < 0.1 ^ 2 / (1350 * 10) := by
  constructor <;> norm_num

theorem gain_value : (1e-5 : ℝ) / (0.1 ^ 2 / (1350 * 10)) = 13.5 := by norm_num

theorem Dn_value : 1350 * (0.025852 : ℝ) = 34.9002 := by norm_num
theorem Dp_value : 480 * (0.025852 : ℝ) = 12.40896 := by norm_num

theorem Da_low : (12.48 : ℝ) < (1.01e15 + 1e13) * 34.9002 * 12.40896 / (1.01e15 * 34.9002 + 1e13 * 12.40896) ∧
    (1.01e15 + 1e13) * 34.9002 * 12.40896 / (1.01e15 * 34.9002 + 1e13 * (12.40896 : ℝ)) < 12.50 := by
  constructor <;> norm_num

theorem Da_mid : (15.80 : ℝ) < (2e15 + 1e15) * 34.9002 * 12.40896 / (2e15 * 34.9002 + 1e15 * 12.40896) ∧
    (2e15 + 1e15) * 34.9002 * 12.40896 / (2e15 * 34.9002 + 1e15 * (12.40896 : ℝ)) < 15.81 := by
  constructor <;> norm_num

theorem Da_high : (18.30 : ℝ) < 2 * 34.9002 * 12.40896 / (34.9002 + 12.40896) ∧
    2 * 34.9002 * 12.40896 / (34.9002 + (12.40896 : ℝ)) < 18.32 := by
  constructor <;> norm_num

theorem pcd_lifetime : (9.99 : ℝ) < 6.93 / Real.log 2 ∧ 6.93 / Real.log 2 < 10.0 := by
  have h1 := Real.log_two_gt_d9
  have h2 := Real.log_two_lt_d9
  have hp : 0 < Real.log 2 := by linarith
  constructor
  · rw [lt_div_iff₀ hp]; nlinarith
  · rw [div_lt_iff₀ hp]; nlinarith

theorem surface_lifetime_low : (130.4e-6 : ℝ) < 1 / (1 / 1e-3 + 2 * 100 / 0.03) ∧
    1 / (1 / (1e-3 : ℝ) + 2 * 100 / 0.03) < 130.5e-6 := by
  constructor <;> norm_num

/-- `D/W² = 12/0.03² = 40000/3` s⁻¹ (D = 12 cm²/s, W = 0.03 cm). -/
theorem diffusion_mode_rate : (12 : ℝ) / 0.03 ^ 2 = 40000 / 3 := by norm_num

theorem surface_lifetime_high : (7.5e-6 : ℝ) < 1 / (1000 + 40000 / 3 * Real.pi ^ 2) ∧
    1 / (1000 + 40000 / 3 * Real.pi ^ 2) < (7.6e-6 : ℝ) := by
  have p1 := Real.pi_gt_d4
  have p2 := Real.pi_lt_d4
  have q1 : (3.1415 : ℝ) ^ 2 ≤ Real.pi ^ 2 := pow_le_pow_left₀ (by norm_num) p1.le 2
  have q2 : Real.pi ^ 2 ≤ (3.1416 : ℝ) ^ 2 := pow_le_pow_left₀ Real.pi_pos.le p2.le 2
  have hp : (0 : ℝ) < 1000 + 40000 / 3 * Real.pi ^ 2 := by positivity
  constructor
  · rw [lt_div_iff₀ hp]; nlinarith
  · rw [div_lt_iff₀ hp]; nlinarith

end

end WikiPhysics.NonequilibriumCarriers
