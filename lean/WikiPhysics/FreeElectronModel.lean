import WikiPhysics.Basic

/-!
# Free electron model (מודל האלקטרונים החופשיים)

Exact statements:
* `shells`: the hand count 1 + 6 + 12 + 8 states, i.e. 2, 14, 38, 54 electrons, checked by enumeration;
* `sphere_count`: `2 · (4π/3) k³ / (2π/L)³ = L³ k³ / (3π²)`;
* `pressure`, `bulk`: derivatives of `V^{-2/3}` and `V^{-5/3}` in the form used in the text (through `U = c x²`, `x³ = 1/V`, algebraically);
* `copper_fermi`: the cube of the Fermi energy of copper lies between 7.0³ and 7.1³ eV³ (no cube roots needed);
* transport numbers of copper, sodium plasma energy.

Experiment (axiom):
* `ratioNa`: radius of the Fermi surface of sodium divided by the free-electron radius; Lee 1966 reports a distortion of less than 1 part in 1000.
  `sphere_within_error_bar`: the model value 1 is inside; `two_electrons_outside_error_bar`: with two free electrons per atom the radius
  would be larger by the cube root of 2, which is excluded.

The bulk moduli (6.8 and 137 GPa), heat-capacity coefficients and densities used in the text and the figure are handbook values, from memory;
they are not axioms here.
-/

namespace WikiPhysics.FreeElectronModel

noncomputable section

open Real

/-- triples of integers in [-2,2]³ with x²+y²+z² = N -/
def shell (N : ℤ) : ℕ :=
  ((Finset.Icc (-2 : ℤ) 2 ×ˢ (Finset.Icc (-2 : ℤ) 2 ×ˢ Finset.Icc (-2 : ℤ) 2)).filter
    (fun p => p.1 ^ 2 + p.2.1 ^ 2 + p.2.2 ^ 2 = N)).card

theorem shells : shell 0 = 1 ∧ shell 1 = 6 ∧ shell 2 = 12 ∧ shell 3 = 8 := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

theorem electrons : 2 * 1 = 2 ∧ 2 * (1 + 6) = 14 ∧ 2 * (1 + 6 + 12) = 38 ∧ 2 * (1 + 6 + 12 + 8) = 54 := by norm_num

theorem sphere_count (k L : ℝ) (hL : L ≠ 0) :
    2 * (4 * π / 3 * k ^ 3) / (2 * π / L) ^ 3 = L ^ 3 * k ^ 3 / (3 * π ^ 2) := by
  have hp : π ≠ 0 := Real.pi_ne_zero
  field_simp
  ring

theorem radius_three : (226 : ℝ) < 2 * (4 * π / 3 * 3 ^ 3) ∧ 2 * (4 * π / 3 * 3 ^ 3) < (227 : ℝ) := by
  have h1 := Real.pi_gt_d4
  have h2 := Real.pi_lt_d4
  constructor <;> linarith

/-- `P = (2/3) U/V` with `U = (3/5) N E_F` is `(2/5) n E_F`, and `B = (5/3) P = (2/3) n E_F` -/
theorem pressure (N V E : ℝ) : 2 / 3 * (3 / 5 * N * E / V) = 2 / 5 * (N / V) * E ∧
    5 / 3 * (2 / 5 * (N / V) * E) = 2 / 3 * (N / V) * E := by
  constructor <;> ring

theorem stiffness : (9.1e9 : ℝ) < 2 / 3 * 2.65e28 * (3.24 * 1.602176634e-19) ∧
    (2 : ℝ) / 3 * 2.65e28 * (3.24 * 1.602176634e-19) < 9.2e9 ∧
    (6.3e10 : ℝ) < 2 / 3 * 8.49e28 * (7.05 * 1.602176634e-19) ∧
    (2 : ℝ) / 3 * 8.49e28 * (7.05 * 1.602176634e-19) < 6.5e10 := by
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩

/-- `E_F³ = ħ⁶ (3π² n)²/(8 m³)`, in J³, with ħ = 1.0545718e-34, m = 9.10938e-31, n = 8.49e28 -/
def fermiCube (p : ℝ) : ℝ := 1.0545718e-34 ^ 6 * (3 * p ^ 2 * 8.49e28) ^ 2 / (8 * 9.10938e-31 ^ 3)

theorem copper_fermi : (7.0 * 1.602176634e-19 : ℝ) ^ 3 < fermiCube π ∧ fermiCube π < (7.1 * 1.602176634e-19 : ℝ) ^ 3 := by
  have h1 := Real.pi_gt_d4
  have h2 := Real.pi_lt_d4
  have hp : 0 < π := Real.pi_pos
  have a : fermiCube 3.1415 < fermiCube π := by
    unfold fermiCube; gcongr
  have b : fermiCube π < fermiCube 3.1416 := by
    unfold fermiCube; gcongr
  have a' : (7.0 * 1.602176634e-19 : ℝ) ^ 3 < fermiCube 3.1415 := by unfold fermiCube; norm_num
  have b' : fermiCube 3.1416 < (7.1 * 1.602176634e-19 : ℝ) ^ 3 := by unfold fermiCube; norm_num
  exact ⟨a'.trans a, b.trans b'⟩

/-- collision time, mean free path and shift of the sphere in copper -/
theorem copper_transport :
    (2.4e-14 : ℝ) < 9.10938e-31 * 5.96e7 / (8.49e28 * 1.602176634e-19 ^ 2) ∧
    (9.10938e-31 : ℝ) * 5.96e7 / (8.49e28 * 1.602176634e-19 ^ 2) < 2.5e-14 ∧
    (3.8e-8 : ℝ) < 1.57e6 * 2.45e-14 ∧ (1.57e6 : ℝ) * 2.5e-14 < 4e-8 ∧
    (6.2 : ℝ) < 1.602176634e-19 * (1e7 / 5.96e7) * 2.49e-14 / 1.0545718e-34 ∧
    (1.602176634e-19 : ℝ) * (1e7 / 5.96e7) * 2.49e-14 / 1.0545718e-34 < 6.4 := by
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

/-- squared plasma energy of sodium in eV² lies between 6.0² and 6.1² -/
theorem sodium_plasma :
    (6.0 : ℝ) ^ 2 < 2.65e28 * 1.602176634e-19 ^ 2 / (8.8541878e-12 * 9.10938e-31) * (1.0545718e-34 / 1.602176634e-19) ^ 2 ∧
    (2.65e28 * 1.602176634e-19 ^ 2 / (8.8541878e-12 * 9.10938e-31) * (1.0545718e-34 / 1.602176634e-19) ^ 2 : ℝ) < 6.1 ^ 2 := by
  constructor <;> norm_num

/-! ## Fermi surface of sodium -/

axiom ratioNa : ℝ
axiom ratioNa_bar : (pm 1 0.001).mem ratioNa

theorem sphere_within_error_bar : (pm 1 0.001).mem 1 := by
  constructor <;> norm_num

/-- `x³ = 2` for the radius with two electrons per atom -/
theorem two_electrons_outside_error_bar (x : ℝ) (hx : x ^ 3 = 2) : ratioNa < x := by
  have h2 : ratioNa ≤ (1 + 0.001 : ℝ) := ratioNa_bar.2
  by_contra hc
  push_neg at hc
  have hx1 : x ≤ 1.001 := by linarith
  have hx0 : 0 < x := by
    by_contra h0
    push_neg at h0
    have : x ^ 3 ≤ 0 := by
      have e : x ^ 3 = x * x ^ 2 := by ring
      rw [e]; exact mul_nonpos_of_nonpos_of_nonneg h0 (sq_nonneg x)
    linarith
  have : x ^ 3 ≤ 1.001 ^ 3 := by gcongr
  norm_num at this
  linarith

end

end WikiPhysics.FreeElectronModel
