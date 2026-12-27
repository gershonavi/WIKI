import Mathlib

/-!
# Kelvin equation (משוואת קלווין)

What is checked:
* `laplace_energy`: with `ΔP = 2γ/r`, the pressure work `ΔP·4πr²` equals the surface cost
  `γ·8πr` (energy argument for the Laplace pressure).
* `kelvin_from_balance`: dropping the small term, `V_m·(2γ/r) = RT·x` gives `x = 2γV_m/(rRT)`.
* `small_term`: for water at 25 °C, `V_m p₀/(RT) < 3e-5`.
* `dG_deriv`: the derivative of `ΔG(r) = −(4πr³/(3V))A + 4πr²γ` is `−(4πr²/V)A + 8πrγ`.
* `critical_radius`: that derivative vanishes at `r* = 2γV/A` (`A = RT ln S`).
* `barrier`: `ΔG(r*) = (4π/3) r*² γ`.
* `kelvin_length_within_bar`: from the surface-tension axiom, the Kelvin length
  `ℓ_K = 2γV_m/(RT)` of water at 25 °C lies between 1.04 nm and 1.06 nm.
* `droplet_10nm`: for `r = 10 nm`, `0.104 < ℓ_K/r < 0.106` and `p/p₀ > 1.104`.
* `pore_50`: at 50 % humidity the filled-pore radius `ℓ_K/ln 2` lies between 1.50 and 1.53 nm.
* `nucleus_radius`: at `S = 4`, `r* = ℓ_K/ln 4` lies between 0.75 and 0.765 nm.
* `nucleus_molecules`, `barrier_kT`: the critical nucleus (r* = 0.757 nm) holds between 60
  and 61 molecules and the barrier is between 41.5 and 42.5 kT.

**Experimental axiom (our bar).** `water_surface_tension`: γ of water at 25 °C lies between
0.0718 and 0.0721 N/m. The tabulated value is about 0.0720 N/m (71.97 mN/m); the bar is ours,
not a published uncertainty. Molar mass 18.015 g/mol, density 997.05 kg/m³ and
`p₀ = 3170 Pa` are inputs; R, k_B and N_A are exact SI values.

Not checked: the thermodynamic identities `∂μ/∂P = V_m` and `RT/P`, the Ostwald ripening and
solubility statements, the Tolman correction and the figure.
-/

namespace WikiPhysics.KelvinEquation

noncomputable section

def Rgas : ℝ := 8.314462618
def T25 : ℝ := 298.15
def Vm : ℝ := 18.015e-3 / 997.05

theorem laplace_energy (γ r dr : ℝ) (hr : r ≠ 0) :
    (2 * γ / r) * (4 * Real.pi * r ^ 2 * dr) = γ * (8 * Real.pi * r * dr) := by
  first | (field_simp; ring) | field_simp

theorem kelvin_from_balance (γ V r R T x : ℝ) (hr : r ≠ 0) (hR : R ≠ 0) (hT : T ≠ 0)
    (h : V * (2 * γ / r) = R * T * x) : x = 2 * γ * V / (r * R * T) := by
  rw [eq_div_iff (mul_ne_zero (mul_ne_zero hr hR) hT)]
  have h2 : V * (2 * γ / r) * r = 2 * γ * V := by
    first | (field_simp; ring) | field_simp
  calc x * (r * R * T) = (R * T * x) * r := by ring
    _ = V * (2 * γ / r) * r := by rw [h]
    _ = 2 * γ * V := h2

theorem small_term : Vm * 3170 / (Rgas * T25) < (3e-5 : ℝ) := by
  unfold Vm Rgas T25
  norm_num

theorem dG_deriv (A V γ r : ℝ) :
    HasDerivAt (fun r : ℝ => -(4 * Real.pi / (3 * V)) * A * r ^ 3 + 4 * Real.pi * γ * r ^ 2)
      (-(4 * Real.pi * r ^ 2 / V) * A + 8 * Real.pi * r * γ) r := by
  have h3 : HasDerivAt (fun r : ℝ => r ^ 3) (3 * r ^ 2) r := by
    simpa using hasDerivAt_pow 3 r
  have h2 : HasDerivAt (fun r : ℝ => r ^ 2) (2 * r) r := by
    simpa using hasDerivAt_pow 2 r
  have h := (h3.const_mul (-(4 * Real.pi / (3 * V)) * A)).add (h2.const_mul (4 * Real.pi * γ))
  convert h using 1
  first | ring | (field_simp; ring)

theorem critical_radius (A V γ : ℝ) (hA : A ≠ 0) (hV : V ≠ 0) :
    -(4 * Real.pi * (2 * γ * V / A) ^ 2 / V) * A + 8 * Real.pi * (2 * γ * V / A) * γ = 0 := by
  first | (field_simp; ring) | field_simp

theorem barrier (γ r : ℝ) (hr : r ≠ 0) :
    -(4 * Real.pi * r ^ 3 / 3) * (2 * γ / r) + 4 * Real.pi * r ^ 2 * γ
      = 4 * Real.pi / 3 * r ^ 2 * γ := by
  first | (field_simp; ring) | field_simp

/-- Surface tension of water at 25 °C (N/m); our bar. -/
axiom gammaW : ℝ
axiom water_surface_tension : (0.0718 : ℝ) < gammaW ∧ gammaW < (0.0721 : ℝ)

def kelvinLength : ℝ := 2 * gammaW * Vm / (Rgas * T25)

theorem coeff_bounds :
    (1.457e-8 : ℝ) < 2 * Vm / (Rgas * T25) ∧ 2 * Vm / (Rgas * T25) < (1.458e-8 : ℝ) := by
  unfold Vm Rgas T25
  constructor <;> norm_num

theorem kelvin_length_within_bar :
    (1.04e-9 : ℝ) < kelvinLength ∧ kelvinLength < (1.06e-9 : ℝ) := by
  obtain ⟨g1, g2⟩ := water_surface_tension
  obtain ⟨c1, c2⟩ := coeff_bounds
  have e : kelvinLength = gammaW * (2 * Vm / (Rgas * T25)) := by
    unfold kelvinLength; ring
  rw [e]
  generalize 2 * Vm / (Rgas * T25) = c at c1 c2 ⊢
  constructor <;> nlinarith

theorem droplet_10nm :
    (0.104 : ℝ) < kelvinLength / 10e-9 ∧ kelvinLength / 10e-9 < (0.106 : ℝ) ∧
      (1.104 : ℝ) < Real.exp (kelvinLength / 10e-9) := by
  obtain ⟨h1, h2⟩ := kelvin_length_within_bar
  have a1 : (0.104 : ℝ) < kelvinLength / 10e-9 := by
    rw [lt_div_iff₀ (by norm_num)]; linarith
  have a2 : kelvinLength / 10e-9 < (0.106 : ℝ) := by
    rw [div_lt_iff₀ (by norm_num)]; linarith
  refine ⟨a1, a2, ?_⟩
  have := Real.add_one_le_exp (kelvinLength / 10e-9)
  linarith

theorem pore_50 :
    (1.50e-9 : ℝ) < kelvinLength / Real.log 2 ∧ kelvinLength / Real.log 2 < (1.53e-9 : ℝ) := by
  obtain ⟨h1, h2⟩ := kelvin_length_within_bar
  have l1 := Real.log_two_gt_d9
  have l2 := Real.log_two_lt_d9
  have hl : 0 < Real.log 2 := by linarith
  constructor
  · rw [lt_div_iff₀ hl]; nlinarith
  · rw [div_lt_iff₀ hl]; nlinarith

theorem nucleus_radius :
    (0.75e-9 : ℝ) < kelvinLength / Real.log 4 ∧ kelvinLength / Real.log 4 < (0.765e-9 : ℝ) := by
  obtain ⟨h1, h2⟩ := kelvin_length_within_bar
  have e4 : Real.log 4 = 2 * Real.log 2 := by
    have : (4 : ℝ) = 2 ^ 2 := by norm_num
    rw [this, Real.log_pow]; norm_num
  rw [e4]
  have l1 := Real.log_two_gt_d9
  have l2 := Real.log_two_lt_d9
  have hl : 0 < 2 * Real.log 2 := by linarith
  constructor
  · rw [lt_div_iff₀ hl]; nlinarith
  · rw [div_lt_iff₀ hl]; nlinarith

/-- `(4/3)π r³ / (V_m/N_A)` for `r = 0.757 nm`. -/
theorem nucleus_molecules :
    (60 : ℝ) < 4 / 3 * Real.pi * (0.757e-9) ^ 3 / (18.068e-6 / 6.02214076e23) ∧
      4 / 3 * Real.pi * (0.757e-9) ^ 3 / (18.068e-6 / 6.02214076e23) < (61 : ℝ) := by
  have p1 := Real.pi_gt_d4
  have p2 := Real.pi_lt_d4
  have e : 4 / 3 * Real.pi * (0.757e-9 : ℝ) ^ 3 / (18.068e-6 / 6.02214076e23)
      = Real.pi * (4 / 3 * (0.757e-9) ^ 3 / (18.068e-6 / 6.02214076e23)) := by ring
  rw [e]
  constructor <;> nlinarith

/-- `ΔG* / (k_B T) = (4π/3) r*² γ / (k_B T)` with `r* = 0.757 nm`, `γ = 0.072`. -/
theorem barrier_kT :
    (41.5 : ℝ) < 4 * Real.pi / 3 * (0.757e-9) ^ 2 * 0.072 / (1.380649e-23 * 298.15) ∧
      4 * Real.pi / 3 * (0.757e-9) ^ 2 * 0.072 / (1.380649e-23 * 298.15) < (42.5 : ℝ) := by
  have p1 := Real.pi_gt_d4
  have p2 := Real.pi_lt_d4
  have e : 4 * Real.pi / 3 * (0.757e-9 : ℝ) ^ 2 * 0.072 / (1.380649e-23 * 298.15)
      = Real.pi * (4 / 3 * (0.757e-9) ^ 2 * 0.072 / (1.380649e-23 * 298.15)) := by ring
  rw [e]
  constructor <;> nlinarith

end

end WikiPhysics.KelvinEquation
