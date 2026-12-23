import WikiPhysics.Basic

/-!
# Aerodynamic potential-flow (panel) codes — cylinder pressure, speed of sound, compressibility

* Experimental axiom: molar gas constant, Moldover et al. (1988), R = 8.314471 ± 0.000014.
* Propagated bar: the ISA sea-level speed of sound a = √(γRT/M) (γ = 1.4, T = 288.15 K,
  M = 0.0289644 kg/mol) satisfies 340.29² ≤ a² ≤ 340.30² for every R in the bar; the ISA table
  value 340.294 m/s lies inside. This propagates the axiom's bar; it is not a test of panel methods.
* Theory (algebra): potential flow round a cylinder gives C_p(θ) = 1 − 4 sin²θ: C_p = 1 at the
  stagnation points, −3 at the shoulders, 0 at θ = 30°, and C_p(π − θ) = C_p(θ) (fore–aft symmetry,
  hence zero pressure drag: d'Alembert). The Prandtl–Glauert factor at M = 0.416 is ≈ 1.0996.
-/

namespace WikiPhysics.PanelMethod

def moldoverR : Bar := ⟨8.314471 - 0.000014, 8.314471 + 0.000014⟩

axiom gasConstant : ℝ
axiom moldover_measured : moldoverR.mem gasConstant

theorem sound_speed_sq (R : ℝ) (hR : moldoverR.mem R) :
    (340.29 : ℝ) ^ 2 ≤ 1.4 * R * 288.15 / 0.0289644 ∧
    1.4 * R * 288.15 / 0.0289644 ≤ (340.30 : ℝ) ^ 2 := by
  obtain ⟨h1, h2⟩ := hR
  have h1' : (8.314471 - 0.000014 : ℝ) ≤ R := h1
  have h2' : R ≤ (8.314471 + 0.000014 : ℝ) := h2
  constructor
  · rw [le_div_iff₀ (by norm_num)]; nlinarith
  · rw [div_le_iff₀ (by norm_num)]; nlinarith

theorem isa_table_value_inside : (340.29 : ℝ) ≤ 340.294 ∧ (340.294 : ℝ) ≤ 340.30 := by
  constructor <;> norm_num

theorem measured_sound_speed :
    (340.29 : ℝ) ^ 2 ≤ 1.4 * gasConstant * 288.15 / 0.0289644 ∧
    1.4 * gasConstant * 288.15 / 0.0289644 ≤ (340.30 : ℝ) ^ 2 :=
  sound_speed_sq _ moldover_measured

/-- Surface speed on a cylinder is 2V sin θ, so C_p = 1 − (2 sin θ)². -/
noncomputable def cp (θ : ℝ) : ℝ := 1 - 4 * Real.sin θ ^ 2

theorem cp_stagnation : cp 0 = 1 := by simp [cp]

theorem cp_shoulder : cp (Real.pi / 2) = -3 := by
  simp [cp]; norm_num

theorem cp_thirty : cp (Real.pi / 6) = 0 := by
  simp [cp, Real.sin_pi_div_six]; norm_num

theorem cp_symmetric (θ : ℝ) : cp (Real.pi - θ) = cp θ := by
  simp [cp, Real.sin_pi_sub]

theorem cp_ge_minus_three (θ : ℝ) : -3 ≤ cp θ := by
  have := Real.sin_sq_le_one θ
  unfold cp; linarith

theorem prandtl_glauert_factor :
    (1.0996 : ℝ) ≤ 1 / Real.sqrt (1 - 0.416 ^ 2) ∧ 1 / Real.sqrt (1 - 0.416 ^ 2) ≤ (1.0997 : ℝ) := by
  have lo : (0.90935 : ℝ) ≤ Real.sqrt (1 - 0.416 ^ 2) := by
    rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
  have hi : Real.sqrt (1 - 0.416 ^ 2) ≤ (0.90940 : ℝ) := by
    rw [Real.sqrt_le_left (by norm_num)]; norm_num
  have hp : (0 : ℝ) < Real.sqrt (1 - 0.416 ^ 2) := by linarith
  constructor
  · rw [le_div_iff₀ hp]; nlinarith
  · rw [div_le_iff₀ hp]; nlinarith

theorem airliner_mach : (0.7346 : ℝ) ≤ 250 / 340.294 ∧ (250 / 340.294 : ℝ) ≤ 0.7347 := by
  constructor <;> norm_num

end WikiPhysics.PanelMethod
