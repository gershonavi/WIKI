import WikiPhysics.Basic

/-!
# Neutron interferometer (אינטרפרומטר נייטרונים)

Exact statements:
* `interference`: `|1 + e^{iΔ}|² = 2 (1 + cos Δ)`, written with real and imaginary parts; `spin_360`, `spin_720`:
  the spin-½ factor `1 + cos (α/2)` is 0 after one turn and 2 after two;
* `cow_formula`: `(2π/λ) L · m g H / (2E)` with `E = h²/(2 m λ²)` equals `2π m² g λ L H / h²`;
* worked numbers.

Experiment (axioms, published errors):
* `period`: Rauch et al. 1975, 144 ± 8 G cm. `period_within_error_bar`: the 4π prediction (149 G cm) is inside the
  bar; `single_turn_outside_error_bar`: the 2π prediction is excluded.
* `q1975`: 54.3 ± 2.0 rad and `q1988`: 56.03 ± 0.03 rad (table in Abele and Leeb 2012).
  `cow1975_outside_error_bar`: the uncorrected 1975 value is below the gravity formula: the crystal bends;
  `cow1988_close`: in 1988 the difference is under 1.2 %. The file does **not** claim agreement within the bar.
Inputs: neutron mass 1.674927e-27 kg, gyromagnetic ratio 1.83247e8 (CODATA, rounded), local g = 9.80 (rounded).
Not checked: the bending correction, dynamical diffraction, the scattering length of aluminium (from memory).
-/

namespace WikiPhysics.NeutronInterferometer

noncomputable section

open Real

theorem interference (d : ℝ) : (1 + cos d) ^ 2 + sin d ^ 2 = 2 * (1 + cos d) := by
  have := sin_sq_add_cos_sq d
  nlinarith

theorem spin_360 : 1 + cos (2 * π / 2) = 0 := by
  have : 2 * π / 2 = π := by ring
  rw [this, cos_pi]; norm_num

theorem spin_720 : 1 + cos (4 * π / 2) = 2 := by
  have : 4 * π / 2 = 2 * π := by ring
  rw [this, cos_two_pi]; norm_num

theorem cow_formula (p lam L m g H hh : ℝ) (hl : lam ≠ 0) (hm : m ≠ 0) (h0 : hh ≠ 0) :
    2 * p / lam * L * (m * g * H / (2 * (hh ^ 2 / (2 * m * lam ^ 2)))) = 2 * p * m ^ 2 * g * lam * (L * H) / hh ^ 2 := by
  field_simp
  try ring

def mn : ℝ := 1.674927e-27
def gam : ℝ := 1.83247e8

theorem speed : (2737 : ℝ) < h / (mn * 1.445e-10) ∧ h / (mn * 1.445e-10) < (2739 : ℝ) := by
  unfold h mn; norm_num

/-! ## Spinor rotation -/

/-- field integral for `n` full turns, in G cm (1 T m = 10⁶ G cm) -/
def Bl (n : ℝ) : ℝ := n * (2 * π) * (h / (mn * 1.82e-10)) / gam * 1e6

theorem Bl_eq (n : ℝ) : Bl n = n * π * (2 * (h / (mn * 1.82e-10)) / gam * 1e6) := by unfold Bl; ring

theorem coef : (23.72 : ℝ) < 2 * (h / (mn * 1.82e-10)) / gam * 1e6 ∧ 2 * (h / (mn * 1.82e-10)) / gam * 1e6 < (23.73 : ℝ) := by
  unfold h mn gam; norm_num

axiom period : ℝ
axiom period_bar : (pm 144 8).mem period

theorem Bl_two : (149 : ℝ) < Bl 2 ∧ Bl 2 < (149.2 : ℝ) := by
  obtain ⟨a, b⟩ := coef
  have p1 := pi_gt_d4
  have p2 := pi_lt_d4
  rw [Bl_eq]
  constructor <;> nlinarith

theorem period_within_error_bar : (pm 144 8).mem (Bl 2) := by
  obtain ⟨a, b⟩ := Bl_two
  constructor
  · show (144 : ℝ) - 8 ≤ Bl 2
    linarith
  · show Bl 2 ≤ (144 : ℝ) + 8
    linarith

theorem single_turn_outside_error_bar : Bl 1 < period := by
  have h1 : (144 : ℝ) - 8 ≤ period := period_bar.1
  have h2 := Bl_two.2
  have h3 : Bl 2 = 2 * Bl 1 := by unfold Bl; ring
  linarith

/-! ## Gravity -/

def q (lam A : ℝ) : ℝ := 2 * π * mn ^ 2 * 9.80 * lam * A / h ^ 2

theorem q_eq (lam A : ℝ) : q lam A = π * (2 * mn ^ 2 * 9.80 * lam * A / h ^ 2) := by unfold q; ring

theorem q75 : (59.7 : ℝ) < q 1.445e-10 10.52e-4 ∧ q 1.445e-10 10.52e-4 < (59.9 : ℝ) := by
  have a : (19.03 : ℝ) < 2 * mn ^ 2 * 9.80 * 1.445e-10 * 10.52e-4 / h ^ 2 := by unfold mn h; norm_num
  have b : 2 * mn ^ 2 * 9.80 * 1.445e-10 * 10.52e-4 / h ^ 2 < (19.05 : ℝ) := by unfold mn h; norm_num
  have p1 := pi_gt_d4
  have p2 := pi_lt_d4
  rw [q_eq]
  constructor <;> nlinarith

theorem q88 : (56.4 : ℝ) < q 1.417e-10 10.132e-4 ∧ q 1.417e-10 10.132e-4 < (56.6 : ℝ) := by
  have a : (17.97 : ℝ) < 2 * mn ^ 2 * 9.80 * 1.417e-10 * 10.132e-4 / h ^ 2 := by unfold mn h; norm_num
  have b : 2 * mn ^ 2 * 9.80 * 1.417e-10 * 10.132e-4 / h ^ 2 < (17.99 : ℝ) := by unfold mn h; norm_num
  have p1 := pi_gt_d4
  have p2 := pi_lt_d4
  rw [q_eq]
  constructor <;> nlinarith

axiom q1975 : ℝ
axiom q1975_bar : (pm 54.3 2.0).mem q1975
axiom q1988 : ℝ
axiom q1988_bar : (pm 56.03 0.03).mem q1988

theorem cow1975_outside_error_bar : q1975 < q 1.445e-10 10.52e-4 := by
  have a : q1975 ≤ (54.3 : ℝ) + 2.0 := q1975_bar.2
  have b := q75.1
  linarith

theorem cow1988_close : |q1988 - q 1.417e-10 10.132e-4| < 0.012 * 56.4 := by
  have a : (56.03 : ℝ) - 0.03 ≤ q1988 := q1988_bar.1
  have b : q1988 ≤ (56.03 : ℝ) + 0.03 := q1988_bar.2
  obtain ⟨c1, c2⟩ := q88
  rw [abs_lt]
  constructor <;> linarith

theorem aluminium : (0.15 : ℝ) < 2 * 3.1415 / (6.026e28 * 3.449e-15 * 2e-10) * 1000 ∧
    2 * 3.1416 / (6.026e28 * 3.449e-15 * 2e-10) * 1000 < (0.152 : ℝ) := by norm_num

end

end WikiPhysics.NeutronInterferometer
