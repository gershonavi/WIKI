import WikiPhysics.Basic

/-!
# Diamond anvil cell — תא סדן יהלום

Checks of the worked numbers in the article.

* `pressure_300um`: a force of 1000 N on a culet of diameter 300 µm (area π·(150 µm)²)
  gives 14.1–14.2 GPa; `force_100GPa_300um`: 100 GPa on that culet needs 7.06–7.08 kN;
  `force_100GPa_50um`: on a 50 µm culet only 196–197 N.
* Ruby gauge (Mao, Xu & Bell 1986 quasi-hydrostatic form, `A = 1904 GPa`, `B = 7.665`,
  `λ₀ = 694.24 nm`). The formula `P = (A/B)((λ/λ₀)^B − 1)` has a non-integer power that is not
  evaluated here. Instead `ruby_cubic` evaluates its Taylor polynomial to third order,
  `A(x + (B−1)x²/2 + (B−1)(B−2)x³/6)` with `x = λ/λ₀ − 1`, for `λ = 700.00 nm`:
  16.23–16.25 GPa (the full formula, evaluated numerically, gives 16.24 GPa; the fourth-order
  term is ~0.0003 GPa). `ruby_linear`: the linear estimate `A x` is 15.79–15.80 GPa.
  `ruby_slope`: the low-pressure slope `λ₀/A` is 0.3646 nm/GPa to 4 digits.
* **Experimental axiom** `piermarini_slope`: the linear ruby R1 shift measured by Piermarini et al.
  (1975), ≈ 0.365 nm/GPa. The value is quoted from memory and the bar [0.360, 0.370] nm/GPa is
  **ours**. `ruby_slope_within_error_bar`: the low-pressure limit of the 1986 calibration lies in it
  (a consistency check of two calibrations, not an independent prediction).
* Second-order Birch–Murnaghan equation of state `P = (3K₀/2)(f⁷ − f⁵)`, `f = (V₀/V)^{1/3}`:
  `bm_example`: for `V/V₀ = 0.729 = 0.9³` (so `f = 10/9`) and `K₀ = 160 GPa`, P is 95.3–95.4 GPa;
  `bm_small_strain`: to first order in `f − 1`, `P ≈ 3K₀(f − 1)`, i.e. `P ≈ K₀ (−ΔV/V₀)`.
* `earth_center_ratio`: 640 GPa is more than 1.7 times the ≈ 360 GPa at Earth's centre.
-/

namespace WikiPhysics.DiamondAnvilCell

noncomputable section

def culetArea (d : ℝ) : ℝ := Real.pi * (d / 2) ^ 2

theorem pressure_300um :
    (14.1e9 : ℝ) < 1000 / culetArea 300e-6 ∧ 1000 / culetArea 300e-6 < 14.2e9 := by
  have h1 := Real.pi_gt_d4
  have h2 := Real.pi_lt_d4
  unfold culetArea
  have hp : 0 < Real.pi * ((300e-6 : ℝ) / 2) ^ 2 := by positivity
  constructor
  · rw [lt_div_iff₀ hp]; nlinarith
  · rw [div_lt_iff₀ hp]; nlinarith

theorem force_100GPa_300um :
    (7060 : ℝ) < 100e9 * culetArea 300e-6 ∧ 100e9 * culetArea 300e-6 < 7080 := by
  have h1 := Real.pi_gt_d4
  have h2 := Real.pi_lt_d4
  unfold culetArea; constructor <;> nlinarith

theorem force_100GPa_50um :
    (196 : ℝ) < 100e9 * culetArea 50e-6 ∧ 100e9 * culetArea 50e-6 < 197 := by
  have h1 := Real.pi_gt_d4
  have h2 := Real.pi_lt_d4
  unfold culetArea; constructor <;> nlinarith

def A : ℝ := 1904
def B : ℝ := 7.665
def lam0 : ℝ := 694.24

def xr (lam : ℝ) : ℝ := lam / lam0 - 1
def rubyCubic (lam : ℝ) : ℝ :=
  A * (xr lam + (B - 1) * xr lam ^ 2 / 2 + (B - 1) * (B - 2) * xr lam ^ 3 / 6)

theorem ruby_cubic : (16.23 : ℝ) < rubyCubic 700 ∧ rubyCubic 700 < 16.25 := by
  unfold rubyCubic xr A B lam0; constructor <;> norm_num

theorem ruby_linear : (15.79 : ℝ) < A * xr 700 ∧ A * xr 700 < 15.80 := by
  unfold xr A lam0; constructor <;> norm_num

theorem ruby_slope : (0.3646 : ℝ) < lam0 / A ∧ lam0 / A < 0.3647 := by
  unfold lam0 A; constructor <;> norm_num

/-- Piermarini et al. (1975) linear ruby R1 shift, nm/GPa (value from memory; bar ours). -/
axiom piermarini_slope : ℝ
axiom piermarini_slope_bar : (0.360 : ℝ) ≤ piermarini_slope ∧ piermarini_slope ≤ 0.370

theorem ruby_slope_within_error_bar :
    (0.360 : ℝ) ≤ lam0 / A ∧ lam0 / A ≤ 0.370 := by
  have h := ruby_slope; constructor <;> linarith [h.1, h.2]

theorem ruby_slope_close_to_measured : |lam0 / A - piermarini_slope| ≤ 0.0101 := by
  have h := ruby_slope
  have hb := piermarini_slope_bar
  rw [abs_le]; constructor <;> linarith [h.1, h.2, hb.1, hb.2]

def bm2 (K0 f : ℝ) : ℝ := 3 * K0 / 2 * (f ^ 7 - f ^ 5)

theorem bm_example : (95.3 : ℝ) < bm2 160 (10 / 9) ∧ bm2 160 (10 / 9) < 95.4 := by
  unfold bm2; constructor <;> norm_num

theorem bm_volume : ((9 : ℝ) / 10) ^ 3 = 0.729 := by norm_num

/-- f⁷ − f⁵ = 2(f − 1) + (f − 1)² · (polynomial), so P ≈ 3K₀(f − 1) for small strain. -/
theorem bm_small_strain (K0 e : ℝ) :
    bm2 K0 (1 + e) = 3 * K0 * e + e ^ 2 * (3 * K0 / 2) *
      (11 + 25 * e + 30 * e ^ 2 + 20 * e ^ 3 + 7 * e ^ 4 + e ^ 5) := by
  unfold bm2; ring

theorem earth_center_ratio : (640 : ℝ) / 360 > 1.7 := by norm_num

end

end WikiPhysics.DiamondAnvilCell
