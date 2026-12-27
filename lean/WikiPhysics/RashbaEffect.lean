import WikiPhysics.Basic

/-!
# Rashba effect — אפקט רשבה

* `char_poly`: the determinant of the 2×2 Rashba term minus λ is λ² − α²(kx² + ky²), written with real and imaginary parts;
* `eigenvalues`: hence λ = ±αk; `complete_square`: E± = A(k ± k₀)² − A k₀², with k₀ = α/2A, A = ħ²/2m;
* `alpha_from_minimum`: α = 2E_R/k₀;
* `BiTeI_within_error_bar`: 2E_R/k₀ from the two measured quantities agrees with the quoted coupling 3.8 ± 0.4 eV·Å
  (**our** bar; the three numbers come from one experiment, so this is a consistency check, not a prediction);
* `gold_mass_within_error_bar`: the mass from E_R and k₀ for Au(111) agrees with 0.26 ± 0.03 (**our** bar);
* `kp_beats_vacuum`: the k·p coefficient of InAs exceeds the vacuum one by more than 10⁷;
* `dos_sum`, `precession_length`, `zeeman_gap`, `mixed_square`: the remaining algebra and numbers.

**Not checked:** the k·p formula itself, the tight-binding estimate, spin directions, and the Majorana criterion.
-/

namespace WikiPhysics.RashbaEffect

open Real

noncomputable section

/-- Off-diagonal entries α(ky ± i kx): their product is real and equals α²(ky² + kx²). -/
theorem char_poly (a kx ky l : ℝ) :
    ((-l : ℂ)) * (-l) - ((a : ℂ) * (ky + Complex.I * kx)) * ((a : ℂ) * (ky - Complex.I * kx))
      = l ^ 2 - a ^ 2 * (kx ^ 2 + ky ^ 2) := by
  linear_combination (a : ℂ) ^ 2 * (kx : ℂ) ^ 2 * Complex.I_sq

theorem eigenvalues (a k l : ℝ) (h : l ^ 2 - a ^ 2 * k ^ 2 = 0) : l = a * k ∨ l = -(a * k) := by
  have e : (l - a * k) * (l + a * k) = 0 := by linear_combination h
  rcases mul_eq_zero.mp e with h1 | h1
  · left; linarith
  · right; linarith

theorem complete_square (A a k : ℝ) (hA : A ≠ 0) :
    A * k ^ 2 + a * k = A * (k + a / (2 * A)) ^ 2 - A * (a / (2 * A)) ^ 2 ∧
    A * k ^ 2 - a * k = A * (k - a / (2 * A)) ^ 2 - A * (a / (2 * A)) ^ 2 := by
  constructor <;> first | (field_simp; ring) | field_simp

theorem alpha_from_minimum (A a : ℝ) (hA : A ≠ 0) (ha : a ≠ 0) :
    2 * (A * (a / (2 * A)) ^ 2) / (a / (2 * A)) = a := by
  first | (field_simp; ring) | field_simp

axiom alpha_BiTeI : ℝ
axiom alpha_BiTeI_bar : 3.4 ≤ alpha_BiTeI ∧ alpha_BiTeI ≤ 4.2

theorem BiTeI_within_error_bar : 3.4 ≤ 2 * 0.1 / (0.052 : ℝ) ∧ 2 * 0.1 / (0.052 : ℝ) ≤ 4.2 ∧
    |2 * 0.1 / (0.052 : ℝ) - alpha_BiTeI| < 0.5 := by
  have h := alpha_BiTeI_bar
  have h1 : (3.84 : ℝ) < 2 * 0.1 / 0.052 := by norm_num
  have h2 : 2 * 0.1 / 0.052 < (3.85 : ℝ) := by norm_num
  refine ⟨by linarith, by linarith, ?_⟩
  rw [abs_lt]; constructor <;> linarith [h.1, h.2]

axiom mass_Au : ℝ
axiom mass_Au_bar : 0.23 ≤ mass_Au ∧ mass_Au ≤ 0.29

theorem gold_mass_within_error_bar : 0.23 ≤ 3.81 * 0.012 ^ 2 / (0.0021 : ℝ) ∧ 3.81 * 0.012 ^ 2 / (0.0021 : ℝ) ≤ 0.29 ∧
    |3.81 * 0.012 ^ 2 / (0.0021 : ℝ) - mass_Au| < 0.04 := by
  have h := mass_Au_bar
  have h1 : (0.26 : ℝ) < 3.81 * 0.012 ^ 2 / 0.0021 := by norm_num
  have h2 : 3.81 * 0.012 ^ 2 / 0.0021 < (0.262 : ℝ) := by norm_num
  refine ⟨by linarith, by linarith, ?_⟩
  rw [abs_lt]; constructor <;> linarith [h.1, h.2]

/-- The k·p coefficient (Å²) for gap Eg and spin–orbit splitting D. -/
def kp (P2 Eg D : ℝ) : ℝ := P2 / 3 * (1 / Eg ^ 2 - 1 / (Eg + D) ^ 2)

theorem kp_zero (P2 Eg : ℝ) : kp P2 Eg 0 = 0 := by unfold kp; simp

theorem kp_InAs : 114 < kp 82 0.417 0.39 ∧ kp 82 0.417 0.39 < 116 := by
  unfold kp; constructor <;> norm_num

theorem kp_beats_vacuum : 1e7 * (0.00386 ^ 2 / 4) < kp 82 0.417 0.39 := by
  have h := kp_InAs.1
  have : (1e7 : ℝ) * (0.00386 ^ 2 / 4) < 40 := by norm_num
  linarith

theorem dos_sum (k0 q c : ℝ) (hq : q ≠ 0) : c * ((k0 - q) / q) + c * ((k0 + q) / q) = 2 * c * (k0 / q) := by
  first | (field_simp; ring) | field_simp

theorem precession_length : 2380 < π / (2 * (0.05 * 0.1 / 7.62)) ∧ π / (2 * (0.05 * 0.1 / 7.62)) < 2400 := by
  have h1 := Real.pi_gt_d4
  have h2 := Real.pi_lt_d4
  have e : π / (2 * (0.05 * 0.1 / 7.62)) = 762 * π := by
    rw [div_eq_iff (by norm_num)]; ring
  rw [e]; constructor <;> linarith

theorem zeeman_gap (B : ℝ) (hB : 0 ≤ B) (a : ℝ) : √((a * 0) ^ 2 + B ^ 2) - -√((a * 0) ^ 2 + B ^ 2) = 2 * B := by
  have : √((a * 0) ^ 2 + B ^ 2) = B := by
    rw [show (a * 0) ^ 2 + B ^ 2 = B ^ 2 by ring, Real.sqrt_sq hB]
  rw [this]; ring

/-- Rashba and Dresselhaus together: the squared effective field, with s = sin φ, c = cos φ. -/
theorem mixed_square (a b s c : ℝ) (h : s ^ 2 + c ^ 2 = 1) :
    (a * s + b * c) ^ 2 + (a * c + b * s) ^ 2 = a ^ 2 + b ^ 2 + 2 * a * b * (2 * s * c) := by
  linear_combination (a ^ 2 + b ^ 2) * h

end

end WikiPhysics.RashbaEffect
