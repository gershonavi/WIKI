import WikiPhysics.Basic

/-!
# Spin 1/2 — worked numbers and identities

* Stern–Gerlach: 2s + 1 = 2 beams ⇒ s = 1/2; |S|² = s(s+1)ħ² = (3/4)ħ²;
* Pauli algebra (real form, with J = iσ_y = [[0,1],[−1,0]]): σ_x² = σ_z² = 1, J² = −1, σ_x σ_z = −J;
* a rotation by α multiplies the spinor components by e^{∓iα/2}: cos(2π/2) = −1, cos(4π/2) = 1;
* Bloch sphere: probability of "up" along a direction at angle θ is cos²(θ/2) = (1 + cos θ)/2;
* the neutron 4π experiment: field integral for α = 4π at λ = 1.82 Å, and Rauch et al. (1978)
  α = 716.8 ± 3.8° against the spinor prediction 720° (a vector-like 360° is excluded).
-/

namespace WikiPhysics.SpinHalf

open Matrix

theorem beams_to_spin : (2 : ℝ) * (1 / 2) + 1 = 2 := by norm_num
theorem spin_magnitude_sq : (1 / 2 : ℝ) * (1 / 2 + 1) = 3 / 4 := by norm_num

def σx : Matrix (Fin 2) (Fin 2) ℝ := !![0, 1; 1, 0]
def σz : Matrix (Fin 2) (Fin 2) ℝ := !![1, 0; 0, -1]
/-- J = i σ_y, a real matrix. -/
def J : Matrix (Fin 2) (Fin 2) ℝ := !![0, 1; -1, 0]

theorem σx_sq : σx * σx = 1 := by
  unfold σx; rw [Matrix.mul_fin_two, Matrix.one_fin_two]; norm_num

theorem σz_sq : σz * σz = 1 := by
  unfold σz; rw [Matrix.mul_fin_two, Matrix.one_fin_two]; norm_num

theorem J_sq : J * J = -1 := by
  unfold J; rw [Matrix.mul_fin_two, Matrix.one_fin_two]
  ext i j; fin_cases i <;> fin_cases j <;> simp

theorem σx_σz : σx * σz = -J := by
  unfold σx σz J; rw [Matrix.mul_fin_two]
  ext i j; fin_cases i <;> fin_cases j <;> simp

/-- The amplitude factor cos(α/2) of a rotation: −1 at α = 2π, +1 at α = 4π. -/
theorem two_pi_sign : Real.cos (2 * Real.pi / 2) = -1 := by
  rw [show 2 * Real.pi / 2 = Real.pi by ring]; exact Real.cos_pi

theorem four_pi_sign : Real.cos (4 * Real.pi / 2) = 1 := by
  rw [show 4 * Real.pi / 2 = 2 * Real.pi by ring]; exact Real.cos_two_pi

/-- Bloch sphere: cos²(θ/2) = (1 + cos θ)/2. -/
theorem bloch_probability (θ : ℝ) : Real.cos (θ / 2) ^ 2 = (1 + Real.cos θ) / 2 := by
  have e : 2 * (θ / 2) = θ := by ring
  rw [Real.cos_sq (θ / 2), e]; ring

/-- Neutron speed at λ = 1.82 Å: h/(m_n λ) ∈ (2173, 2175) m/s. -/
theorem neutron_speed : (2173 : ℝ) < h / (1.67492750e-27 * 1.82e-10) ∧
    h / (1.67492750e-27 * 1.82e-10) < 2175 := by
  unfold h; constructor <;> norm_num

/-- Field integral for α = 4π: 4π v / γ_n with γ_n = 1.83247171 × 10⁸ rad/(s·T) and
v ∈ (2173, 2175): ∈ (1.490, 1.492) × 10⁻⁴ T·m, i.e. ≈ 149 G·cm (Rauch et al. 1975). -/
theorem field_integral (v : ℝ) (h1 : 2173 < v) (h2 : v < 2175) :
    (1.490e-4 : ℝ) < 4 * Real.pi * v / 1.83247171e8 ∧ 4 * Real.pi * v / 1.83247171e8 < 1.492e-4 := by
  have p1 := Real.pi_gt_d4
  have p2 := Real.pi_lt_d4
  constructor
  · rw [lt_div_iff₀ (by norm_num)]; nlinarith
  · rw [div_lt_iff₀ (by norm_num)]; nlinarith

/-- Rauch, Wilfing, Bauspiess & Bonse (1978): spinor periodicity α = 716.8 ± 3.8 degrees. -/
axiom alpha4pi : ℝ
axiom alpha4pi_measured : (pm 716.8 3.8).mem alpha4pi

theorem spinor_within_error_bar : (pm 716.8 3.8).mem 720 := by
  constructor <;> norm_num

/-- A vector-like object would return after 360°: excluded. -/
theorem vector_like_excluded : ¬ (pm 716.8 3.8).mem 360 := by
  rintro ⟨h1, h2⟩; revert h1 h2; norm_num

end WikiPhysics.SpinHalf
