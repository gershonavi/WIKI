import WikiPhysics.Basic

/-!
# Density of states (צפיפות מצבים)

Constants: `ħ = h/2π` with exact `h`, `e`, `k_B`, `N_A`; `m_e = 9.1093837015e-31 kg`
(CODATA, from memory).

Exact derivations:
* `dos3d_from_count`: with `N(E) = V/(3π²) (2mE/ħ²)^{3/2}` written as
  `N = V/(3π²) · K³`, `K² = 2mE/ħ²`, the derivative `dN/dK = V K²/π²` and
  `dK/dE = m/(ħ² K)`, so `dN/dE = V m K/(π² ħ²)` (equivalent to `(V/2π²)(2m/ħ²)^{3/2}√E`);
* `dos2d_const`: in 2-d, `N = A K²/(2π)` (with spin) and `dN/dE = A m/(π ħ²)`, independent of `E`;
* `dos_fermi`: for a 3-d free-electron gas `g(E_F) = 3n/(2E_F)` (from `n ∝ E_F^{3/2}`);
* `chain_dos_identity`: for `E = −2t cos θ`, `|dE/dθ| = 2t|sin θ| = √(4t² − E²)`
  (stated as the squared identity `(2t sin θ)² = 4t² − E²`);
* `photon_modes`: `(2πc/λ)² (2πc/λ²)/(π² c³) = 8π/λ⁴` (modes per volume per wavelength).

Numbers:
* `gamma_free_Cu`: the Sommerfeld coefficient `γ = π² R k_B/(2E_F)` for one electron per atom
  and `E_F = 7.00 eV` lies in (0.504, 0.506) mJ/(mol K²);
* `qw_sheet`: `0.067 m_e/(πħ²) · 10 meV` lies in (2.79, 2.81)×10¹⁵ m⁻² (2.8×10¹¹ cm⁻²);
* `graphene_n`: `E²/(πħ²v_F²)` at 0.1 eV, `v_F = 10⁶ m/s`, lies in (7.34, 7.36)×10¹⁵ m⁻²;
* `photon_count`: `8π V Δλ/λ⁴` for 1 cm³, 500–501 nm lies in (4.02, 4.03)×10¹¹.

Experiment (one axiom):
* `gamma_Cu`: the measured electronic heat-capacity coefficient of copper,
  0.695 mJ/(mol K²) (Kittel's table, from memory); the bar `[0.68, 0.71]` is **ours**.
  `free_electron_outside_error_bar`: the free-electron value is below it;
  `thermal_mass_ratio`: the ratio measured/free lies in (1.34, 1.41), the "thermal effective
  mass" `m_th/m ≈ 1.38`.
-/

namespace WikiPhysics.DensityOfStates

noncomputable section

theorem dos3d_from_count (V m ħ K : ℝ) (hK : K ≠ 0) (hħ : ħ ≠ 0) :
    (V * (3 * K ^ 2) / (3 * Real.pi ^ 2)) * (m / (ħ ^ 2 * K)) = V * m * K / (Real.pi ^ 2 * ħ ^ 2) := by
  have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'
  first | (field_simp; ring) | field_simp

theorem dos2d_const (A m ħ K : ℝ) (hK : K ≠ 0) (hħ : ħ ≠ 0) :
    (A * (2 * K) / (2 * Real.pi)) * (m / (ħ ^ 2 * K)) = A * m / (Real.pi * ħ ^ 2) := by
  have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'
  first | (field_simp; ring) | field_simp

/-- With `n = C E_F^{3/2}` and `g = (3/2) C E_F^{1/2}`: `g = 3n/(2E_F)`. -/
theorem dos_fermi (C s : ℝ) (hs : 0 < s) :
    (3 / 2) * C * s = 3 * (C * s ^ 3) / (2 * s ^ 2) := by
  have : s ≠ 0 := hs.ne'
  first | (field_simp; ring) | field_simp

theorem chain_dos_identity (t θ : ℝ) :
    (2 * t * Real.sin θ) ^ 2 = 4 * t ^ 2 - (-2 * t * Real.cos θ) ^ 2 := by
  have h := Real.sin_sq_add_cos_sq θ
  linear_combination (4 * t ^ 2) * h

theorem photon_modes (c lam : ℝ) (hc : c ≠ 0) (hl : lam ≠ 0) :
    (2 * Real.pi * c / lam) ^ 2 * (2 * Real.pi * c / lam ^ 2) / (Real.pi ^ 2 * c ^ 3)
      = 8 * Real.pi / lam ^ 4 := by
  have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'
  first | (field_simp; ring) | field_simp

def eC : ℝ := 1.602176634e-19
def kB : ℝ := 1.380649e-23
def NA : ℝ := 6.02214076e23
def me : ℝ := 9.1093837015e-31
def hP : ℝ := 6.62607015e-34

/-- `γ = π² N_A k_B²/(2 E_F)` in J/(mol K²). -/
def gamma_free : ℝ := Real.pi ^ 2 * NA * kB ^ 2 / (2 * 7.00 * eC)

theorem pi_sq_bounds : (3.1415 : ℝ) ^ 2 < Real.pi ^ 2 ∧ Real.pi ^ 2 < (3.1416 : ℝ) ^ 2 := by
  have p1 := Real.pi_gt_d4
  have p2 := Real.pi_lt_d4
  have p0 := Real.pi_pos
  constructor <;> nlinarith

theorem gamma_free_Cu : (0.504e-3 : ℝ) < gamma_free ∧ gamma_free < 0.506e-3 := by
  have h := pi_sq_bounds
  unfold gamma_free NA kB eC
  constructor
  · rw [lt_div_iff₀ (by norm_num)]; nlinarith [h.1]
  · rw [div_lt_iff₀ (by norm_num)]; nlinarith [h.2]

/-- `ħ² = h²/(4π²)`, so `m/(πħ²) = 4π m/h²`. -/
theorem qw_sheet : (2.79e15 : ℝ) < 4 * Real.pi * (0.067 * me) / hP ^ 2 * (0.010 * eC) ∧
    4 * Real.pi * (0.067 * me) / hP ^ 2 * (0.010 * eC) < 2.81e15 := by
  have p1 := Real.pi_gt_d4
  have p2 := Real.pi_lt_d4
  have e : 4 * Real.pi * (0.067 * me) / hP ^ 2 * (0.010 * eC)
      = (4 * (0.067 * me) / hP ^ 2 * (0.010 * eC)) * Real.pi := by ring
  rw [e]
  unfold me hP eC
  constructor <;> norm_num <;> linarith

/-- `E²/(πħ²v_F²) = 4π E²/(h² v_F²)`. -/
theorem graphene_n : (7.34e15 : ℝ) < 4 * Real.pi * (0.1 * eC) ^ 2 / (hP ^ 2 * 1e12) ∧
    4 * Real.pi * (0.1 * eC) ^ 2 / (hP ^ 2 * 1e12) < 7.36e15 := by
  have p1 := Real.pi_gt_d4
  have p2 := Real.pi_lt_d4
  have e : 4 * Real.pi * (0.1 * eC) ^ 2 / (hP ^ 2 * 1e12)
      = (4 * (0.1 * eC) ^ 2 / (hP ^ 2 * 1e12)) * Real.pi := by ring
  rw [e]
  unfold hP eC
  constructor <;> norm_num <;> linarith

theorem photon_count : (4.02e11 : ℝ) < 8 * Real.pi * 1e-6 * 1e-9 / (5e-7) ^ 4 ∧
    8 * Real.pi * 1e-6 * 1e-9 / (5e-7 : ℝ) ^ 4 < 4.03e11 := by
  have p1 := Real.pi_gt_d4
  have p2 := Real.pi_lt_d4
  have e : 8 * Real.pi * 1e-6 * 1e-9 / (5e-7 : ℝ) ^ 4 = (8 * 1e-6 * 1e-9 / (5e-7 : ℝ) ^ 4) * Real.pi := by
    ring
  rw [e]
  constructor <;> norm_num <;> linarith

/-- Measured Sommerfeld coefficient of copper, J/(mol K²). -/
axiom gamma_Cu : ℝ
axiom gamma_Cu_bar : (0.68e-3 : ℝ) ≤ gamma_Cu ∧ gamma_Cu ≤ 0.71e-3

theorem free_electron_outside_error_bar : gamma_free < gamma_Cu := by
  have := gamma_free_Cu; have := gamma_Cu_bar; linarith

theorem thermal_mass_ratio : 1.34 * gamma_free < gamma_Cu ∧ gamma_Cu < 1.41 * gamma_free := by
  have := gamma_free_Cu; have := gamma_Cu_bar
  constructor <;> nlinarith

end

end WikiPhysics.DensityOfStates
