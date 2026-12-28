import WikiPhysics.Basic

/-!
# Action (physics) — פעולה

* `thrown_ball`: −m g² T³/24 = −32.08 J s for 1 kg, 2 s; `deviation`: the pointwise identity behind S[x+η] = S[x] + ∫ ½ m η̇² dt.
* `two_segments`, `four_segments`: the discretised search finds heights 4.905 m and 3.679 m, with S ≥ −24.06 and S ≥ −30.08.
* `energy_conserved`: d/dt (p q̇ − L) = 0 along a solution; `oscillator_second_variation`: the sign changes at T = π/ω.
* `free_action_x`, `free_action_t`: ∂S/∂x = m v and ∂S/∂t = −E for S = m x²/(2t).
* `oscillator_area`: the phase-space ellipse has area E/ν; `rest_energy_expansion`: the exact identity behind −mc²√(1−v²/c²) ≈ −mc² + ½mv².
* `ball_width`, `electron_width`: widths of the region that contributes to the path sum.

**Experimental axiom** (published): free fall of atoms, measured through the phase k g T² of their action, and of a glass corner cube agree to 7 parts in 10⁹
(Peters, Chung, Chu, Nature 400 (1999) 849). `ratio` is g_atom/g_glass. `same_action_within_error_bar`: the prediction, ratio 1, is inside the bar.
`phase_agreement`: at 3.7 million radians this leaves less than 0.03 rad.
-/

namespace WikiPhysics.ActionPhysicsMain

noncomputable section

theorem thrown_ball : |-(1 * 9.81 ^ 2 * 2 ^ 3 / 24) - (-32.0787 : ℝ)| < 0.0001 := by
  rw [abs_lt]; constructor <;> norm_num

/-- pointwise: L(x+η) − L(x) = m x′ η′ − m g η + ½ m η′² -/
theorem deviation (m g x v e w : ℝ) :
    (1 / 2 * m * (v + w) ^ 2 - m * g * (x + e)) - (1 / 2 * m * v ^ 2 - m * g * x) = (m * v * w - m * g * e) + 1 / 2 * m * w ^ 2 := by ring

theorem two_segments (h : ℝ) : (4.905 : ℝ) ^ 2 - 9.81 * 4.905 ≤ h ^ 2 - 9.81 * h := by nlinarith [sq_nonneg (h - 4.905)]

theorem two_segments_value : |(4.905 : ℝ) ^ 2 - 9.81 * 4.905 - (-24.06)| < 0.001 := by rw [abs_lt]; constructor <;> norm_num

def S4 (a b : ℝ) : ℝ := 2 * a ^ 2 + 2 * (b - a) ^ 2 - 4.905 * (2 * a + b)

theorem four_segments (a b : ℝ) : S4 3.67875 4.905 ≤ S4 a b := by
  unfold S4
  nlinarith [sq_nonneg (a - 3.67875), sq_nonneg ((b - 4.905) - (a - 3.67875))]

theorem four_segments_value : |S4 3.67875 4.905 - (-30.074)| < 0.001 := by
  unfold S4; rw [abs_lt]; constructor <;> norm_num

/-- p q′ − L with p = m q′, L = ½ m q′² − V(q): the derivative m q′ q″ + V′ q′ vanishes when m q″ = −V′ -/
theorem energy_conserved (m : ℝ) (q v V : ℝ → ℝ) (a F t : ℝ) (h1 : HasDerivAt q (v t) t) (h2 : HasDerivAt v a t) (h3 : HasDerivAt V (-F) (q t))
    (newton : m * a = F) : HasDerivAt (fun s => 1 / 2 * m * (v s) ^ 2 + V (q s)) 0 t := by
  have k1 := (h2.pow 2).const_mul (1 / 2 * m)
  have k2 := h3.comp t h1
  have k3 := k1.add k2
  convert k3 using 1
  rw [← newton]
  push_cast
  ring

theorem oscillator_second_variation (T w : ℝ) (hT : 0 < T) (hw : 0 < w) (h : T < Real.pi / w) : 0 < Real.pi ^ 2 / T ^ 2 - w ^ 2 := by
  rw [lt_div_iff₀ hw] at h
  have h1 : (T * w) ^ 2 < Real.pi ^ 2 := by
    apply pow_lt_pow_left₀ h (by positivity) (by norm_num)
  have h2 : 0 < T ^ 2 := by positivity
  rw [sub_pos, lt_div_iff₀ h2]
  nlinarith

theorem free_action_x (m x t : ℝ) : HasDerivAt (fun y => m * y ^ 2 / (2 * t)) (m * (x / t)) x := by
  have h := ((hasDerivAt_pow 2 x).const_mul m).div_const (2 * t)
  convert h using 1
  push_cast
  ring

theorem free_action_t (m x t : ℝ) (ht : t ≠ 0) : HasDerivAt (fun s => m * x ^ 2 / 2 * s⁻¹) (-(1 / 2 * m * (x / t) ^ 2)) t := by
  have h := (hasDerivAt_inv ht).const_mul (m * x ^ 2 / 2)
  convert h using 1
  first | (field_simp; done) | (field_simp; ring1)

/-- squares of the half-axes multiply to (2E/ω)², so the area π a b is 2πE/ω = E/ν -/
theorem oscillator_area (m E w : ℝ) (hm : m ≠ 0) (hw : w ≠ 0) : (2 * m * E) * (2 * E / (m * w ^ 2)) = (2 * E / w) ^ 2 := by
  first | (field_simp; done) | (field_simp; ring1)

/-- with s = √(1−b²): 1 − s = b²/(1+s), which tends to b²/2 -/
theorem rest_energy_expansion (b s : ℝ) (hs : 0 ≤ s) (h : s ^ 2 = 1 - b ^ 2) : 1 - s = b ^ 2 / (1 + s) := by
  rw [eq_div_iff (by linarith)]; linear_combination -h

theorem ball_width : (9e-18 : ℝ) ^ 2 < 1.0546e-34 / 1.2337 ∧ (1.0546e-34 : ℝ) / 1.2337 < (1e-17) ^ 2 := by constructor <;> norm_num

theorem electron_width : (6.8e-11 : ℝ) ^ 2 < 1.0546e-34 * 4 * 1e-16 / (9.11e-31 * 9.8697) ∧
    (1.0546e-34 : ℝ) * 4 * 1e-16 / (9.11e-31 * 9.8696) < (6.9e-11) ^ 2 := by constructor <;> norm_num

axiom ratio : ℝ
/-- g(atom)/g(glass), agreement within 7 parts in 10⁹ -/
axiom ratio_bar : (pm 1 7e-9).mem ratio

theorem same_action_within_error_bar : (pm 1 7e-9).mem 1 := by constructor <;> norm_num

theorem phase_agreement : |3.7e6 * (ratio - 1)| < 0.03 := by
  obtain ⟨a, b⟩ := ratio_bar
  have a' : (1 : ℝ) - 7e-9 ≤ ratio := a
  have b' : ratio ≤ (1 : ℝ) + 7e-9 := b
  rw [abs_lt]; constructor <;> linarith

end

end WikiPhysics.ActionPhysicsMain
