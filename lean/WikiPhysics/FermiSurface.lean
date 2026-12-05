import WikiPhysics.Basic

/-!
# Fermi surface

Checks for the Hebrew article "משטח פרמי":

* counting states: `2 · (4π k_F³/3) / (2π)³ = n` gives `k_F³ = 3π² n`;
* free-electron sphere of a monovalent fcc metal versus the Brillouin zone:
  `(k_F / |ΓL|)³ = 4/(√3 π)`, between 0.735 and 0.736 — the sphere fills 90 % of the distance to
  the hexagonal faces, which is why copper's Fermi surface develops "necks" there;
* copper (`a = 3.615 Å`, four electrons per cubic cell): `k_F ≈ 1.36 Å⁻¹`;
* Onsager: a dHvA frequency is `F = ħA/(2πe)`; for a circular orbit `A = π k_F²` this is
  `F = h k_F²/(4π e)` ≈ 6.1 × 10⁴ T for copper's free-electron "belly" (measured ≈ 5.9 × 10⁴ T);
* free-electron 2D Fermi circles in a square lattice: valence `Z` gives `k_F = √(2Z/π) · π/a`,
  0.80, 1.13 and 1.38 in units of `π/a` for `Z = 1, 2, 3`.
-/

namespace WikiPhysics.FermiSurface

open WikiPhysics

/-- Two spin states per `k`-point, `(2π)³/V` volume per point. -/
theorem kF_cubed (kF n : ℝ) (h : 2 * (4 / 3 * Real.pi * kF ^ 3) / (2 * Real.pi) ^ 3 = n) :
    kF ^ 3 = 3 * Real.pi ^ 2 * n := by
  have hp : Real.pi ≠ 0 := Real.pi_ne_zero
  rw [← h]
  field_simp <;> ring

/-- fcc, one electron per atom (`n = 4/a³`): `(k_F a)³ = 12π²`, `(|ΓL| a)² = 3π²`, so
`(k_F/|ΓL|)³ = 12π²/(3√3 π³) = 4/(√3 π)`. -/
theorem fcc_ratio (s : ℝ) (hs : s = Real.sqrt 3) :
    12 * Real.pi ^ 2 / (s * Real.pi) ^ 3 = 4 / (s * Real.pi) := by
  have h3 : s ^ 2 = 3 := by rw [hs, Real.sq_sqrt (by norm_num)]
  have hp : Real.pi ≠ 0 := Real.pi_ne_zero
  have hs0 : s ≠ 0 := by rw [hs]; positivity
  have e3 : (s * Real.pi) ^ 3 = 3 * Real.pi ^ 2 * (s * Real.pi) := by
    have : (s * Real.pi) ^ 3 = s ^ 2 * (s * Real.pi) * Real.pi ^ 2 := by ring
    rw [this, h3]; ring
  rw [e3]
  field_simp <;> ring

theorem fcc_ratio_value :
    0.735 < 4 / (Real.sqrt 3 * Real.pi) ∧ 4 / (Real.sqrt 3 * Real.pi) < 0.736 := by
  have s1 : (1.7320 : ℝ) < Real.sqrt 3 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
  have s2 : Real.sqrt 3 < (1.7321 : ℝ) := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have p1 := Real.pi_gt_d4
  have p2 := Real.pi_lt_d4
  have hpos : 0 < Real.sqrt 3 * Real.pi := by positivity
  have hm1 : 1.7320 * 3.1415 < Real.sqrt 3 * Real.pi := by nlinarith
  have hm2 : Real.sqrt 3 * Real.pi < 1.7321 * 3.1416 := by nlinarith
  constructor
  · rw [lt_div_iff₀ hpos]; nlinarith
  · rw [div_lt_iff₀ hpos]; nlinarith

/-- Copper: `3π² n` with `n = 4/(3.615 Å)³` lies between `(1.358 Å⁻¹)³` and `(1.360 Å⁻¹)³`. -/
theorem copper_kF :
    (1.358e10 : ℝ) ^ 3 < 3 * Real.pi ^ 2 * (4 / (3.615e-10) ^ 3) ∧
      3 * Real.pi ^ 2 * (4 / (3.615e-10 : ℝ) ^ 3) < (1.360e10) ^ 3 := by
  have p1 := Real.pi_gt_d4
  have p2 := Real.pi_lt_d4
  have q1 : (3.1415 : ℝ) ^ 2 < Real.pi ^ 2 := by nlinarith
  have q2 : Real.pi ^ 2 < (3.1416 : ℝ) ^ 2 := by nlinarith
  constructor <;> nlinarith

/-- Onsager frequency of a circular orbit, `F = h k²/(4π e)`, for copper's free-electron `k_F`. -/
theorem onsager_cu (k : ℝ) (h1 : 1.358e10 < k) (h2 : k < 1.360e10) :
    6.0e4 < h * k ^ 2 / (4 * Real.pi * e) ∧ h * k ^ 2 / (4 * Real.pi * e) < 6.1e4 := by
  have p1 := Real.pi_gt_d4
  have p2 := Real.pi_lt_d4
  have k2l : (1.358e10 : ℝ) ^ 2 < k ^ 2 := by nlinarith
  have k2u : k ^ 2 < (1.360e10 : ℝ) ^ 2 := by nlinarith
  have he : (0 : ℝ) < e := by norm_num [e]
  have hd : 0 < 4 * Real.pi * e := by positivity
  simp only [h, e] at *
  constructor
  · rw [lt_div_iff₀ hd]; nlinarith
  · rw [div_lt_iff₀ hd]; nlinarith

/-- `F = ħ A/(2π e)` with `ħ = h/(2π)` and `A = π k²` is `h k²/(4π e)`. -/
theorem onsager_circle (hh k ee : ℝ) (hp : Real.pi ≠ 0) (he : ee ≠ 0) :
    hh / (2 * Real.pi) * (Real.pi * k ^ 2) / (2 * Real.pi * ee) = hh * k ^ 2 / (4 * Real.pi * ee) := by
  field_simp <;> ring

/-! ## Two-dimensional square lattice -/

/-- `2 · π k_F² / (2π/a)² = Z` gives `(k_F a/π)² = 2Z/π`. -/
theorem square_kF (kF a Z : ℝ) (ha : a ≠ 0) (h : 2 * (Real.pi * kF ^ 2) / (2 * Real.pi / a) ^ 2 = Z) :
    (kF * a / Real.pi) ^ 2 = 2 * Z / Real.pi := by
  have hp : Real.pi ≠ 0 := Real.pi_ne_zero
  rw [← h]
  field_simp <;> ring

theorem square_values :
    (0.79 : ℝ) ^ 2 < 2 * 1 / Real.pi ∧ 2 * 1 / Real.pi < (0.80 : ℝ) ^ 2 ∧
      (1.12 : ℝ) ^ 2 < 2 * 2 / Real.pi ∧ 2 * 2 / Real.pi < (1.13 : ℝ) ^ 2 ∧
      (1.38 : ℝ) ^ 2 < 2 * 3 / Real.pi ∧ 2 * 3 / Real.pi < (1.39 : ℝ) ^ 2 := by
  have p1 := Real.pi_gt_d4
  have p2 := Real.pi_lt_d4
  have hp := Real.pi_pos
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals first
    | (rw [lt_div_iff₀ hp]; nlinarith)
    | (rw [div_lt_iff₀ hp]; nlinarith)

end WikiPhysics.FermiSurface
