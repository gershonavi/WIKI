import WikiPhysics.Basic

/-!
# Interpretations of quantum mechanics

Checks for the Hebrew article "פרשנויות של מכניקת הקוונטים":

* CHSH: if each of the four outcomes `a, a', b, b'` is predetermined to be ±1 (local hidden variables),
  then `a(b + b') + a'(b − b') = ±2`, so the average `S` is at most 2;
* quantum mechanics with `E(θ) = −cos θ` at the optimal angles gives `S = 4 cos(π/4) = 2√2 > 2`;
* the measured values (Weihs et al. 1998: 2.73 ± 0.02; Hensen et al. 2015: 2.42 ± 0.20) lie entirely above
  2 — local hidden variables are excluded — and below the quantum bound 2√2 (imperfect visibility);
* decoherence: for 1 g at 300 K separated by 1 cm, `(λ_th/Δx)² = ħ²/(2mk_BTΔx²)` is about 1.3 × 10⁻⁴¹ —
  coherence is lost some 10⁴¹ times faster than the object relaxes thermally.
-/

namespace WikiPhysics.QuantumInterpretations

theorem chsh_local (a a' b b' : ℝ) (ha : a = 1 ∨ a = -1) (ha' : a' = 1 ∨ a' = -1)
    (hb : b = 1 ∨ b = -1) (hb' : b' = 1 ∨ b' = -1) :
    a * (b + b') + a' * (b - b') = 2 ∨ a * (b + b') + a' * (b - b') = -2 := by
  rcases ha with rfl | rfl <;> rcases ha' with rfl | rfl <;> rcases hb with rfl | rfl <;>
    rcases hb' with rfl | rfl <;> norm_num

/-- Averaging values that are each ±2 gives at most 2 in absolute value. -/
theorem chsh_average {n : ℕ} (s : Fin n → ℝ) (p : Fin n → ℝ) (hp : ∀ i, 0 ≤ p i)
    (hsum : ∑ i, p i = 1) (hs : ∀ i, s i = 2 ∨ s i = -2) : |∑ i, p i * s i| ≤ 2 := by
  calc |∑ i, p i * s i| ≤ ∑ i, |p i * s i| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ i, p i * 2 := by
        apply Finset.sum_congr rfl
        intro i _
        rw [abs_mul, abs_of_nonneg (hp i)]
        rcases hs i with h | h <;> rw [h] <;> norm_num
    _ = 2 := by rw [← Finset.sum_mul, hsum, one_mul]

theorem chsh_quantum : 4 * Real.cos (Real.pi / 4) = 2 * Real.sqrt 2 := by
  rw [Real.cos_pi_div_four]; ring

theorem tsirelson_gt_two : (2 : ℝ) < 2 * Real.sqrt 2 := by
  have : (1 : ℝ) < Real.sqrt 2 := by
    rw [Real.lt_sqrt (by norm_num)]; norm_num
  linarith

theorem sqrt2_bounds : 1.414 < Real.sqrt 2 ∧ Real.sqrt 2 < 1.415 := by
  constructor
  · rw [Real.lt_sqrt (by norm_num)]; norm_num
  · rw [Real.sqrt_lt' (by norm_num)]; norm_num

/-- Weihs et al., PRL 81 (1998) 5039. -/
axiom S_weihs : ℝ
axiom S_weihs_bar : (pm 2.73 0.02).mem S_weihs
/-- Hensen et al., Nature 526 (2015) 682. -/
axiom S_hensen : ℝ
axiom S_hensen_bar : (pm 2.42 0.20).mem S_hensen

/-- Every value in either error bar exceeds the local bound 2 and stays below 2√2. -/
theorem local_hidden_variables_excluded (S : ℝ) (h : (pm 2.73 0.02).mem S ∨ (pm 2.42 0.20).mem S) :
    2 < S ∧ S < 2 * Real.sqrt 2 := by
  have := sqrt2_bounds.1
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp only [pm] at h1 h2 <;> constructor <;> linarith

theorem weihs_within_quantum : 2 < S_weihs ∧ S_weihs < 2 * Real.sqrt 2 :=
  local_hidden_variables_excluded S_weihs (Or.inl S_weihs_bar)

theorem hensen_within_quantum : 2 < S_hensen ∧ S_hensen < 2 * Real.sqrt 2 :=
  local_hidden_variables_excluded S_hensen (Or.inr S_hensen_bar)

/-- `(λ_th/Δx)² = (h/2π)² / (2 m k_B T Δx²)` for m = 1 g, T = 300 K, Δx = 1 cm. -/
theorem decoherence_ratio :
    1.3e-41 < (h / (2 * Real.pi)) ^ 2 / (2 * 1e-3 * kB * 300 * 1e-2 ^ 2) ∧
      (h / (2 * Real.pi)) ^ 2 / (2 * 1e-3 * kB * 300 * 1e-2 ^ 2) < 1.4e-41 := by
  have h1 := Real.pi_gt_d2
  have h2 := Real.pi_lt_d2
  have e : (h / (2 * Real.pi)) ^ 2 / (2 * 1e-3 * kB * 300 * 1e-2 ^ 2) =
      (h ^ 2 / (4 * 2 * 1e-3 * kB * 300 * 1e-4)) / Real.pi ^ 2 := by
    have := Real.pi_pos.ne'
    simp only [kB]; field_simp; ring
  rw [e]
  have p1 : (3.14 : ℝ) ^ 2 < Real.pi ^ 2 := pow_lt_pow_left₀ h1 (by norm_num) (by norm_num)
  have p2 : Real.pi ^ 2 < (3.15 : ℝ) ^ 2 := pow_lt_pow_left₀ h2 (by positivity) (by norm_num)
  have hp : 0 < Real.pi ^ 2 := by positivity
  simp only [h, kB]
  constructor
  · rw [lt_div_iff₀ hp]; nlinarith
  · rw [div_lt_iff₀ hp]; nlinarith

end WikiPhysics.QuantumInterpretations
