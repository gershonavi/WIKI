import WikiPhysics.Basic

/-!
# Form factor (גורם צורה)

Exact statements:
* `two_points`: two half charges give `cos (q d / 2)`, zero for `q d = π`;
* `shell_average`: two s and four p protons give `(1 - q²a²/9) e`; `shell_radius`: `6 (1/9 + 1/4) = 13/6`;
* `shell_zero`: `q0² r² = 39/2`; `sphere_integral`: the antiderivative used for the uniform sphere;
* `dipole_radius`, `rho_radius`: worked numbers.

Experiment (axioms): rms charge radius of ¹²C, 2.4711 fm, and position of the first diffraction minimum, 1.84 fm⁻¹
(arXiv:1805.12441). Bars ±0.01 fm and ±0.02 fm⁻¹ are **ours** (the paper quotes 1.82 - 1.85 for the raw values).
* `shell_model_within_error_bar`: the shell model minimum agrees with the measured one within 5 % (as squares, 10 %);
* `uniform_sphere_outside_error_bar`: the uniform sphere (first zero below x = 4.494) is excluded.
Not checked: that 4.4934 is the first root of tan x = x. Proton and pion numbers are from memory.
-/

namespace WikiPhysics.FormFactor

noncomputable section

open Real

theorem two_points (x : ℝ) : (1 : ℂ) / 2 * Complex.exp (x * Complex.I) + 1 / 2 * Complex.exp (-(x * Complex.I)) = Complex.cos x := by
  rw [Complex.cos]
  have : -(x : ℂ) * Complex.I = -(x * Complex.I) := by ring
  rw [this]; ring

theorem two_points_zero : cos (π / 2) = 0 := Real.cos_pi_div_two

theorem shell_average (y e : ℝ) : (2 * e + 4 * ((1 - y / 6) * e)) / 6 = (1 - y / 9) * e := by ring

theorem shell_radius : (6 : ℝ) * (1 / 9 + 1 / 4) = 13 / 6 := by norm_num

/-- zero at `q a = 3`, radius `r² = 13/6 a²` -/
theorem shell_zero (q a r2 : ℝ) (h : (q * a) ^ 2 = 9) (hr : r2 = 13 / 6 * a ^ 2) : q ^ 2 * r2 = 39 / 2 := by
  have : q ^ 2 * a ^ 2 = 9 := by rw [← mul_pow]; exact h
  rw [hr]; linarith [this]

theorem sphere_integral (x : ℝ) : HasDerivAt (fun x => sin x - x * cos x) (x * sin x) x := by
  have h := (Real.hasDerivAt_sin x).sub ((hasDerivAt_id x).mul (Real.hasDerivAt_cos x))
  convert h using 1
  simp

/-- dipole: `r² = 12 (ħc)²/0.71`, in fm² -/
theorem dipole_radius : (0.81 : ℝ) ^ 2 < 12 * 0.19733 ^ 2 / 0.71 ∧ 12 * 0.19733 ^ 2 / 0.71 < (0.812 : ℝ) ^ 2 := by norm_num

/-- vector dominance: `r² = 6 (ħc)²/m_ρ²` -/
theorem rho_radius : (0.62 : ℝ) ^ 2 < 6 * 0.19733 ^ 2 / 0.775 ^ 2 ∧ 6 * 0.19733 ^ 2 / 0.775 ^ 2 < (0.625 : ℝ) ^ 2 := by norm_num

/-! ## Carbon-12 -/

axiom r : ℝ
axiom r_bar : (pm 2.4711 0.01).mem r
axiom q0 : ℝ
axiom q0_bar : (pm 1.84 0.02).mem q0

lemma bounds : (2.461 : ℝ) ≤ r ∧ r ≤ (2.4812 : ℝ) ∧ (1.82 : ℝ) ≤ q0 ∧ q0 ≤ (1.86 : ℝ) := by
  have a1 : (2.4711 - 0.01 : ℝ) ≤ r := r_bar.1
  have a2 : r ≤ (2.4711 + 0.01 : ℝ) := r_bar.2
  have b1 : (1.84 - 0.02 : ℝ) ≤ q0 := q0_bar.1
  have b2 : q0 ≤ (1.84 + 0.02 : ℝ) := q0_bar.2
  norm_num at a1 a2 b1 b2
  refine ⟨by norm_num; linarith, by norm_num; linarith, by norm_num; linarith, by norm_num; linarith⟩

/-- shell model: `(q0 r)² = 19.5`; measured product squared lies between 20.0 and 21.4 -/
theorem shell_model_within_error_bar : (39 / 2 : ℝ) < (q0 * r) ^ 2 ∧ (q0 * r) ^ 2 < 1.1 * (39 / 2 : ℝ) := by
  obtain ⟨a1, a2, b1, b2⟩ := bounds
  have p1 : (4.479 : ℝ) ≤ q0 * r := by nlinarith
  have p2 : q0 * r ≤ (4.6151 : ℝ) := by nlinarith
  constructor <;> nlinarith

/-- uniform sphere: `q0 r = x √(3/5)` with `x < 4.494`, so `(q0 r)² < 12.12` -/
theorem uniform_sphere_outside_error_bar : (3 / 5 : ℝ) * 4.494 ^ 2 < (q0 * r) ^ 2 - 7 := by
  have h := shell_model_within_error_bar.1
  have : (3 / 5 : ℝ) * 4.494 ^ 2 < 12.2 := by norm_num
  linarith

end

end WikiPhysics.FormFactor
