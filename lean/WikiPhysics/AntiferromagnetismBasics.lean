import Mathlib

/-!
# Antiferromagnetism — אנטי-פרומגנטיות

* `ordering`: in the two-sublattice mean-field model a non-zero staggered solution needs T = Cλ/2. `susceptibility`: χ = C/(T + θ) with θ = Cλ/2.
* `transverse`: if H − λM_B is parallel to M_A and H is not in the plane direction of M_A, then M_A + M_B = H/λ (written in components).
* `frustration_ratio`: (λ + λ')/(λ − λ') = r gives λ'/λ = (r − 1)/(r + 1); `manganese_oxide`: 0.67–0.69.
* `exchange_exact`: the two-site energy E = (U − √(U² + 16t²))/2 lies between −4t²/U and 0. `exchange_number`.
* `singlet_triplet`, `triangle`: spin algebra and the eight states of the frustrated triangle (checked by enumeration).
* `bragg`: the neutron angles as sines. `neel_state_not_ground`: 1/4 − ln 2 < −1/4.
* RbMnF₃: J/k = 3.4 ± 0.3 K is a PUBLISHED neutron result (axiom, Windsor and Stevenson 1966); T_N = 82.6 K (Moruzzi and Teaney 1964, no bar quoted).
  `simulation_agrees`: 82.6 lies in the interval allowed by the bar with the Monte Carlo constant 1.4429 (cited, not proved);
  `mean_field_excluded`: the mean-field value is more than 25 K too high for every J inside the bar.
-/

namespace WikiPhysics.AntiferromagnetismBasics

noncomputable section

theorem ordering (C lam T MA MB : ℝ) (hT : 0 < T) (hC : 0 < C) (hl : 0 < lam) (hM : MA ≠ 0)
    (h1 : MA = -(C * lam / (2 * T)) * MB) (h2 : MB = -(C * lam / (2 * T)) * MA) : T = C * lam / 2 ∧ MB = -MA := by
  have hx : 0 < C * lam / (2 * T) := by positivity
  set x := C * lam / (2 * T) with hdef
  have h3 : (x ^ 2 - 1) * MA = 0 := by
    have : MA = x ^ 2 * MA := by
      calc MA = -x * MB := h1
        _ = -x * (-x * MA) := by rw [← h2]
        _ = x ^ 2 * MA := by ring
    linear_combination -this
  have h4 : x ^ 2 - 1 = 0 := (mul_eq_zero.mp h3).resolve_right hM
  have h5 : x = 1 := by nlinarith
  constructor
  · rw [hdef, div_eq_one_iff_eq (by positivity)] at h5
    linarith
  · rw [h2, h5]; ring

theorem susceptibility (C lam T M H : ℝ) (hT : 0 < T) (hC : 0 < C) (hl : 0 < lam) (h : M / 2 = C / (2 * T) * (H - lam * (M / 2))) :
    M = C / (T + C * lam / 2) * H := by
  have h1 : 0 < T + C * lam / 2 := by positivity
  have h2 : M * T = C * (H - lam * (M / 2)) := by
    have : C / (2 * T) * (H - lam * (M / 2)) * (2 * T) = C * (H - lam * (M / 2)) := by field_simp
    rw [← h] at this
    linarith
  rw [div_mul_eq_mul_div, eq_div_iff (ne_of_gt h1)]
  linarith

/-- MA = (a, s), MB = (−a, s), field (0, H): the effective field on A is parallel to MA -/
theorem transverse (a s H lam : ℝ) (ha : a ≠ 0) (h : (0 - lam * (-a)) * s = (H - lam * s) * a) : lam * (s + s) = H := by
  have h1 : a * (lam * (s + s) - H) = 0 := by linear_combination h
  have h2 := (mul_eq_zero.mp h1).resolve_left ha
  linarith

theorem frustration_ratio (l l' r : ℝ) (hl : l ≠ 0) (hr : r + 1 ≠ 0) (h : l + l' = r * (l - l')) : l' / l = (r - 1) / (r + 1) := by
  rw [div_eq_div_iff hl hr]; linear_combination h

theorem manganese_oxide : (0.67 : ℝ) < (610 / 116 - 1) / (610 / 116 + 1) ∧ ((610 : ℝ) / 116 - 1) / (610 / 116 + 1) < 0.69 := by constructor <;> norm_num

theorem exchange_exact (t U : ℝ) (hU : 0 < U) : -(4 * t ^ 2 / U) ≤ (U - Real.sqrt (U ^ 2 + 16 * t ^ 2)) / 2 ∧ (U - Real.sqrt (U ^ 2 + 16 * t ^ 2)) / 2 ≤ 0 := by
  constructor
  · have h : Real.sqrt (U ^ 2 + 16 * t ^ 2) ≤ U + 8 * t ^ 2 / U := by
      rw [Real.sqrt_le_iff]
      constructor
      · positivity
      · have e : (U + 8 * t ^ 2 / U) ^ 2 = U ^ 2 + 16 * t ^ 2 + (8 * t ^ 2 / U) ^ 2 := by
          first | (field_simp; done) | (field_simp; ring)
        rw [e]; linarith [sq_nonneg (8 * t ^ 2 / U)]
    have e2 : 8 * t ^ 2 / U = 2 * (4 * t ^ 2 / U) := by ring
    linarith
  · have h : U ≤ Real.sqrt (U ^ 2 + 16 * t ^ 2) := by
      have k : U ^ 2 ≤ U ^ 2 + 16 * t ^ 2 := by nlinarith [sq_nonneg t]
      exact le_trans (le_abs_self _) (Real.abs_le_sqrt k)
    linarith

theorem exchange_number : (4 : ℝ) * 0.4 ^ 2 / 5 = 0.128 := by norm_num

/-- S₁·S₂ = (S(S+1) − 3/2)/2 for total spin 0 and 1 -/
theorem singlet_triplet : ((0 : ℝ) * (0 + 1) - 3 / 2) / 2 = -3 / 4 ∧ ((1 : ℝ) * (1 + 1) - 3 / 2) / 2 = 1 / 4 ∧ ((-3 / 4 : ℝ) + 1 / 4) / 2 = -1 / 4 := by
  refine ⟨by norm_num, by norm_num, by norm_num⟩

/-- number of unhappy bonds of a triangle of up/down spins -/
def unhappy (s : Bool × Bool × Bool) : ℕ := (if s.1 = s.2.1 then 1 else 0) + (if s.2.1 = s.2.2 then 1 else 0) + (if s.1 = s.2.2 then 1 else 0)

theorem triangle : (∀ s, 1 ≤ unhappy s) ∧ (Finset.univ.filter fun s => unhappy s = 1).card = 6 ∧ (Finset.univ.filter fun s => unhappy s = 3).card = 2 := by
  refine ⟨by decide, by decide, by decide⟩

/-- spin flop: the gain H²/(2λ) equals the anisotropy K at H² = 2λK; the MnF₂ number uses rounded literature fields -/
theorem spin_flop (lam K H : ℝ) (hl : lam ≠ 0) (h : H ^ 2 = 2 * lam * K) : H ^ 2 / (2 * lam) = K := by
  rw [h]; field_simp

theorem manganese_fluoride : (9.2 : ℝ) ^ 2 < 2 * 53 * 0.8 ∧ (2 : ℝ) * 53 * 0.8 < 9.3 ^ 2 := by constructor <;> norm_num

theorem bragg : (0.103 : ℝ) < 1.06 / (2 * 5.12) ∧ (1.06 : ℝ) / (2 * 5.12) < 0.104 ∧ (0.207 : ℝ) < 1.06 / (2 * 2.56) ∧ (1.06 : ℝ) / (2 * 2.56) < 0.208 := by
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩

theorem neel_state_not_ground : 1 / 4 - Real.log 2 < -(1 / 4) := by linarith [Real.log_two_gt_d9]

axiom exchangeRbMnF3 : ℝ
axiom exchangeRbMnF3_bar : |exchangeRbMnF3 - 3.4| ≤ 0.3

theorem simulation_agrees : (1.4429 : ℝ) * (2 * (5 / 2) * (5 / 2 + 1)) * (3.4 - 0.3) < 82.6 ∧ (82.6 : ℝ) < 1.4429 * (2 * (5 / 2) * (5 / 2 + 1)) * (3.4 + 0.3) := by
  constructor <;> norm_num

theorem mean_field_excluded : 25 < 2 / 3 * 6 * ((5 / 2) * (5 / 2 + 1)) * exchangeRbMnF3 - 82.6 := by
  have h := abs_le.mp exchangeRbMnF3_bar
  linarith [h.1]

end

end WikiPhysics.AntiferromagnetismBasics
