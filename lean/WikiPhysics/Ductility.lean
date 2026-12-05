import WikiPhysics.Basic

/-!
# Ductility

Checks for the Hebrew article "משיכות":

* elongation and reduction of area; with constant volume the true strain at the neck is
  `ln(A₀/A_f) = -ln(1 - q)`;
* Considère's criterion: for `σ = K εⁿ`, `dσ/dε = σ` exactly at `ε = n`;
* uniform engineering elongation `eⁿ - 1 ≥ n`;
* Barba's law and the ISO proportional gauge length `5.65 √S₀ ≈ 5 d`;
* Christensen's ductility measure: `d_i = (3ν/(1+ν))²` and
  `D = 3d_i² - 2d_i³ = 243 ν⁴ (1 + 2ν - 5ν²)/(1+ν)⁶`; `D(1/2) = 1`, `D(-1/2) = -1215 < 0`;
* Pugh's ratio: `K/G = 2(1+ν)/(3(1-2ν))` equals 1.75 at `ν = 0.26`;
* Griffith–Orowan: plastic work raises the fracture stress;
* a gram of gold drawn to a 5 µm wire is about 2.6 km long (density as a measured axiom).
-/

namespace WikiPhysics.Ductility

open WikiPhysics

/-- Constant volume: `A₀ l₀ = A l`. If the area falls by the fraction `q`, `A₀/A = 1/(1-q)`. -/
theorem area_ratio (A₀ q : ℝ) (hA : 0 < A₀) (hq : q < 1) :
    A₀ / (A₀ * (1 - q)) = 1 / (1 - q) := by
  have : (0 : ℝ) < 1 - q := by linarith
  field_simp <;> ring

/-- So the true fracture strain is `-ln(1-q)`; e.g. `q = 1/2` gives `ln 2`. -/
theorem true_strain (q : ℝ) (hq : q < 1) : Real.log (1 / (1 - q)) = -Real.log (1 - q) := by
  rw [one_div, Real.log_inv]

/-- Considère: with `σ(ε) = K εⁿ`, the slope `n K ε^(n-1)` equals `σ` at `ε = n`. -/
theorem considere (K n : ℝ) (hn : 0 < n) :
    HasDerivAt (fun ε => K * ε ^ n) (K * (n * n ^ (n - 1))) n ∧
      K * (n * n ^ (n - 1)) = K * n ^ n := by
  constructor
  · exact (Real.hasDerivAt_rpow_const (Or.inl hn.ne')).const_mul K
  · rw [Real.rpow_sub_one hn.ne']
    field_simp <;> ring

/-- Uniform engineering strain `e_u = eⁿ - 1` is at least `n` (from `eˣ ≥ 1 + x`). -/
theorem uniform_elongation (n : ℝ) : n ≤ Real.exp n - 1 := by
  have := Real.add_one_le_exp n
  linarith

/-- Barba: elongation `(e_u L₀ + β√A₀)/L₀ = e_u + β√A₀/L₀`, so it falls with gauge length. -/
theorem barba (eu β s L₀ : ℝ) (hL : 0 < L₀) : (eu * L₀ + β * s) / L₀ = eu + β * s / L₀ := by
  field_simp <;> ring

/-- ISO proportional specimen `L₀ = 5.65 √S₀` with `S₀ = π d²/4`: `L₀² = (5.65² π/4) d²`,
and `25.07 < 5.65² π/4 < 25.08`, i.e. `L₀ ≈ 5.007 d`. -/
theorem iso_gauge : (25.07 : ℝ) < 5.65 ^ 2 * Real.pi / 4 ∧ 5.65 ^ 2 * Real.pi / 4 < (25.08 : ℝ) := by
  have p1 := Real.pi_gt_d4
  have p2 := Real.pi_lt_d4
  constructor <;> nlinarith

/-- From `G/K = (3/2)(1-2ν)/(1+ν)`: `1 - (1-2ν)/(1+ν) = 3ν/(1+ν)`. -/
theorem christensen_di (ν : ℝ) (h : 0 < 1 + ν) : 1 - (1 - 2 * ν) / (1 + ν) = 3 * ν / (1 + ν) := by
  field_simp <;> ring

/-- Christensen's `D` in closed form. -/
theorem christensen_D (ν : ℝ) (h : 0 < 1 + ν) :
    3 * ((3 * ν / (1 + ν)) ^ 2) ^ 2 - 2 * ((3 * ν / (1 + ν)) ^ 2) ^ 3
      = 243 * ν ^ 4 * (1 + 2 * ν - 5 * ν ^ 2) / (1 + ν) ^ 6 := by
  field_simp <;> ring

/-- At the incompressible limit `ν = 1/2`, `D = 1`. -/
theorem D_half : (243 : ℝ) * (1 / 2) ^ 4 * (1 + 2 * (1 / 2) - 5 * (1 / 2) ^ 2) / (1 + 1 / 2) ^ 6 = 1 := by
  norm_num

/-- A strongly auxetic material, `ν = -1/2`, gets `D = -1215 < 0` (not "more ductile"). -/
theorem D_auxetic :
    (243 : ℝ) * (-1 / 2) ^ 4 * (1 + 2 * (-1 / 2) - 5 * (-1 / 2) ^ 2) / (1 + -1 / 2) ^ 6 = -1215 := by
  norm_num

/-- Pugh: from `E = 2G(1+ν) = 3K(1-2ν)`, `K/G = 2(1+ν)/(3(1-2ν))`; the threshold 1.75 is `ν = 0.26`. -/
theorem pugh_ratio (G K ν : ℝ) (hG : 0 < G) (hν : 1 - 2 * ν ≠ 0)
    (h : 2 * G * (1 + ν) = 3 * K * (1 - 2 * ν)) : K / G = 2 * (1 + ν) / (3 * (1 - 2 * ν)) := by
  rw [div_eq_div_iff hG.ne' (by intro h0; apply hν; linarith)]
  linarith

theorem pugh_threshold : (2 : ℝ) * (1 + 0.26) / (3 * (1 - 2 * 0.26)) = 1.75 := by norm_num

/-- Griffith–Orowan: `σ_f = √(2E(γ_s+γ_p)/(πa))` is at least the brittle value `√(2Eγ_s/(πa))`. -/
theorem orowan (E γs γp a : ℝ) (hE : 0 < E) (ha : 0 < a) (hp : 0 ≤ γp) :
    Real.sqrt (2 * E * γs / (Real.pi * a)) ≤ Real.sqrt (2 * E * (γs + γp) / (Real.pi * a)) := by
  apply Real.sqrt_le_sqrt
  apply div_le_div_of_nonneg_right _ (by positivity)
  nlinarith [mul_nonneg hE.le hp]

/-- Measured density of gold (g/cm³). -/
axiom ρAu : ℝ
axiom ρAu_bar : (pm 19.32 0.01).mem ρAu

/-- One gram of gold drawn to a 5 µm wire (`r = 2.5·10⁻⁴` cm): length `1/(ρ π r²)` cm,
between 2.6 km and 2.7 km. -/
theorem gold_wire :
    (2.6e5 : ℝ) < 1 / (ρAu * Real.pi * (2.5e-4) ^ 2) ∧
      1 / (ρAu * Real.pi * (2.5e-4) ^ 2) < (2.7e5 : ℝ) := by
  obtain ⟨h1, h2⟩ := ρAu_bar
  simp only [pm] at h1 h2
  have p1 := Real.pi_gt_d4
  have p2 := Real.pi_lt_d4
  have hρ : 0 < ρAu := by linarith
  have hpos : 0 < ρAu * Real.pi * (2.5e-4) ^ 2 :=
    mul_pos (mul_pos hρ Real.pi_pos) (by norm_num)
  have up : ρAu * Real.pi ≤ (19.32 + 0.01) * 3.1416 :=
    mul_le_mul h2 p2.le Real.pi_pos.le (by norm_num)
  have lo : (19.32 - 0.01) * 3.1415 ≤ ρAu * Real.pi :=
    mul_le_mul h1 p1.le (by norm_num) hρ.le
  constructor
  · rw [lt_div_iff₀ hpos]; nlinarith
  · rw [div_lt_iff₀ hpos]; nlinarith

end WikiPhysics.Ductility
