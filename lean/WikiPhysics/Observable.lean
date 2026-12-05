import WikiPhysics.Basic

/-!
# Observable (נצפה)

* Spin-½ in units of ħ/2: σ_z = diag(1, −1), σ_x = [[0,1],[1,0]]. Each squares to the identity (so the
  only possible results are ±1), they anticommute, and their commutator is 2·J with J = iσ_y = [[0,1],[−1,0]],
  which is not zero: S_z and S_x are incompatible.
* A real symmetric 2×2 matrix always has a real eigenvalue (discriminant (a−d)² + 4b² ≥ 0); the
  non-symmetric generator J has none (λ² + 1 = 0) — a non-Hermitian operator cannot be an observable.
* Born rule: a spin at 60° to the z axis gives +ħ/2 with probability cos²30° = 3/4, mean cos 60° = 1/2,
  standard deviation √3/2 (in units of ħ/2).
* Particle in a box in (φ₁ + φ₂)/√2: ⟨E⟩ = 5/2 E₁, ΔE = 3/2 E₁.
* Spectrum = eigenvalues: hydrogen 1S–2S. The reduced-mass Bohr formula (3/4) R∞c μ/mₑ is within 10⁻⁵ of the
  measured 2 466 061 413 187 035(10) Hz (Parthey et al. 2011); the infinite-nuclear-mass formula is excluded,
  and so is the bare Bohr formula at the 10 Hz level (QED corrections are needed).
-/

namespace WikiPhysics.Observable

def sz : Matrix (Fin 2) (Fin 2) ℝ := !![1, 0; 0, -1]
def sx : Matrix (Fin 2) (Fin 2) ℝ := !![0, 1; 1, 0]
def J : Matrix (Fin 2) (Fin 2) ℝ := !![0, 1; -1, 0]

theorem sz_sq : sz * sz = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [sz, Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply]

theorem sx_sq : sx * sx = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [sx, Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply]

theorem anticommute : sz * sx + sx * sz = 0 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [sz, sx, Matrix.mul_apply, Fin.sum_univ_two]

theorem commutator : sz * sx - sx * sz = (2 : ℝ) • J := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [sz, sx, J, Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num

theorem incompatible : sz * sx - sx * sz ≠ 0 := by
  rw [commutator]; intro h
  have := congrFun (congrFun h 0) 1
  simp [J] at this

/-- Every real symmetric 2×2 matrix [[a,b],[b,d]] has a real eigenvalue. -/
theorem symmetric_has_real_eigenvalue (a b d : ℝ) :
    ∃ l : ℝ, l ^ 2 - (a + d) * l + (a * d - b ^ 2) = 0 := by
  have hD : 0 ≤ (a - d) ^ 2 + 4 * b ^ 2 := by positivity
  refine ⟨((a + d) + Real.sqrt ((a - d) ^ 2 + 4 * b ^ 2)) / 2, ?_⟩
  have := Real.sq_sqrt hD
  linear_combination (1 / 4 : ℝ) * this

/-- The generator J = [[0,1],[−1,0]] (characteristic polynomial λ² + 1) has no real eigenvalue. -/
theorem J_no_real_eigenvalue : ¬ ∃ l : ℝ, l ^ 2 + 1 = 0 := by
  rintro ⟨l, hl⟩; nlinarith [sq_nonneg l]

theorem born_60 : Real.cos (Real.pi / 6) ^ 2 = 3 / 4 := by
  rw [Real.cos_pi_div_six, div_pow, Real.sq_sqrt (by norm_num)]; norm_num

theorem mean_60 : Real.cos (Real.pi / 6) ^ 2 - Real.sin (Real.pi / 6) ^ 2 = Real.cos (Real.pi / 3) := by
  rw [Real.cos_pi_div_six, Real.sin_pi_div_six, Real.cos_pi_div_three, div_pow, Real.sq_sqrt (by norm_num)]
  norm_num

theorem variance_60 : (1 : ℝ) - (3 / 4 - 1 / 4) ^ 2 = (Real.sqrt 3 / 2) ^ 2 := by
  rw [div_pow, Real.sq_sqrt (by norm_num)]; norm_num

theorem sequential_stern_gerlach : (1 / 2 : ℝ) * (1 / 2) * (1 / 2) = 1 / 8 := by norm_num

/-- Box: E_n = n² E₁; state (φ₁+φ₂)/√2. -/
theorem box_mean : (1 / 2 : ℝ) * 1 + 1 / 2 * 4 = 5 / 2 := by norm_num
theorem box_spread : ((1 / 2 : ℝ) * 1 + 1 / 2 * 16) - (5 / 2) ^ 2 = (3 / 2) ^ 2 := by norm_num

/-- Hydrogen 1S–2S: eigenvalue difference of the Hamiltonian. -/
noncomputable def bohr : ℝ := 0.75 * 3289841960250800 * (183615267343 / 183715267343)

axiom f1S2S : ℝ
axiom f1S2S_bar : (pm 2466061413187035 10).mem f1S2S

theorem bohr_within_error_bar (f : ℝ) (hf : (pm 2466061413187035 10).mem f) :
    |bohr - f| < 1e-5 * f := by
  obtain ⟨h1, h2⟩ := hf
  norm_num at h1 h2
  unfold bohr
  rw [abs_lt]; constructor <;> norm_num <;> linarith

theorem infinite_mass_excluded (f : ℝ) (hf : (pm 2466061413187035 10).mem f) :
    ¬ |0.75 * 3289841960250800 - f| < 1e-5 * f := by
  obtain ⟨h1, h2⟩ := hf
  norm_num at h1 h2
  rw [abs_lt]; rintro ⟨_, h⟩; norm_num at h; linarith

theorem bare_bohr_excluded_at_measurement_precision (f : ℝ) (hf : (pm 2466061413187035 10).mem f) :
    1e9 < |bohr - f| := by
  obtain ⟨h1, h2⟩ := hf
  norm_num at h1 h2
  unfold bohr
  rw [lt_abs]; right; norm_num; linarith

end WikiPhysics.Observable
