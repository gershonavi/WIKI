import WikiPhysics.Basic

/-!
# Geoid — גאואיד

* No experimental axiom. The WGS 84 constants a, 1/f, GM and ω are defining constants of the reference system.
* `sea_on_sphere`: equal potential at pole and equator gives GM(a−b)/(ab) = ω²a²/2.
* `flattening_between`: the WGS 84 flattening lies between q/2 (all mass in the centre) and 5q/4 (uniform density).
  That 5q/4 is the uniform-fluid value is quoted (Newton), not proved.
* `bruns`, `buried_mass`: N = T/γ and the example of 10.7 m. `degree_n`: Δg_n = (n−1)T_n/R from the radial derivative.
* `coefficients`: Σ(2n+1) = (N+1)². `clock_shift`: 1.09·10⁻¹⁶ per metre.
-/

namespace WikiPhysics.GeoidShape

noncomputable section

def a : ℝ := 6378137
def f : ℝ := 1 / 298.257223563
def GM : ℝ := 3.986004418e14
def w : ℝ := 7.292115e-5
def q : ℝ := w ^ 2 * a ^ 3 / GM

theorem sea_on_sphere (K A B s : ℝ) (hA : A ≠ 0) (hB : B ≠ 0) (h : K / B = K / A + 1 / 2 * s ^ 2 * A ^ 2) :
    K * ((A - B) / (A * B)) = 1 / 2 * s ^ 2 * A ^ 2 := by
  have e : K * ((A - B) / (A * B)) = K / B - K / A := by
    first
      | (field_simp; done)
      | (field_simp; ring)
      | (rw [div_sub_div _ _ hB hA, mul_div_assoc', mul_comm A B]; congr 1; ring)
  rw [e, h]; ring

theorem q_value : 1 / 289 < q ∧ q < 1 / 288.8 := by
  unfold q w a GM; constructor <;> norm_num

theorem flattening_between : q / 2 < f ∧ f < 5 / 4 * q := by
  obtain ⟨h1, h2⟩ := q_value
  have hf : (1 : ℝ) / 298.258 < f ∧ f < 1 / 298.257 := by unfold f; constructor <;> norm_num
  constructor
  · have : (1 : ℝ) / 288.8 / 2 < 1 / 298.258 := by norm_num
    linarith [hf.1]
  · have : (1 : ℝ) / 298.257 < 5 / 4 * (1 / 289) := by norm_num
    linarith [hf.2]

theorem axis_difference : |a * f - 21385| < 1 := by unfold a f; rw [abs_lt]; constructor <;> norm_num

theorem level_surfaces : |(9.780 * 100 / 9.832 : ℝ) - 99.47| < 0.01 := by rw [abs_lt]; constructor <;> norm_num

theorem bruns (W0 T g N : ℝ) (hg : g ≠ 0) (h : W0 = W0 - g * N + T) : N = T / g := by
  rw [eq_div_iff hg]; linarith

theorem buried_mass : 10.6 < 6.674e-11 * (4 / 3 * Real.pi * 50000 ^ 3 * 300) / 100000 / 9.81 ∧
    6.674e-11 * (4 / 3 * Real.pi * 50000 ^ 3 * 300) / 100000 / 9.81 < 10.8 := by
  have h1 := Real.pi_gt_d4
  have h2 := Real.pi_lt_d4
  constructor
  · rw [lt_div_iff₀ (by norm_num), lt_div_iff₀ (by norm_num)]; norm_num at h1 ⊢; linarith
  · rw [div_lt_iff₀ (by norm_num), div_lt_iff₀ (by norm_num)]; norm_num at h2 ⊢; linarith

theorem degree_n (n R T : ℝ) : (n + 1) / R * T - 2 / R * T = (n - 1) / R * T := by ring

theorem wide_and_narrow : |(6.371e6 * 1e-4 / 9.81 : ℝ) - 65| < 0.1 ∧ |(6.371e6 * 1e-4 / (99 * 9.81) : ℝ) - 0.656| < 0.001 := by
  refine ⟨?_, ?_⟩ <;> rw [abs_lt] <;> constructor <;> norm_num

theorem coefficients (m : ℕ) : ∑ n ∈ Finset.range (m + 1), (2 * n + 1) = (m + 1) ^ 2 := by
  induction m with
  | zero => simp
  | succ k ih => rw [Finset.sum_range_succ, ih]; ring

theorem egm : (361 : ℕ) ^ 2 = 130321 ∧ (2161 : ℕ) ^ 2 = 4669921 := by constructor <;> norm_num

theorem clock_shift : |(9.80665 / 299792458 ^ 2 : ℝ) - 1.09e-16| < 0.01e-16 := by
  rw [abs_lt]; constructor <;> norm_num

end

end WikiPhysics.GeoidShape
