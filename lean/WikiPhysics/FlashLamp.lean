import WikiPhysics.Basic

/-!
# Flash lamp (מנורת הבזק)

Exact statements:
* `discharge`: `V = V₀/(1 + t/t₀)` with `t₀ = C K²/V₀` solves `C V' = -V²/K²`, the capacitor equation with the lamp law
  `V = K √I`; `quarter`: after `t₀` the current is a quarter of the peak and 3/4 of the energy is spent;
* `half_voltage`: halving the voltage divides the current by four; `root_law`: energy limit for a shorter flash;
* worked numbers.

No experimental axiom. The laws `V = K₀ √I` and `E_x ∝ √t` are empirical and are assumed; the current-density limits,
efficiencies and lifetimes are rounded values from the literature, without published error bars.
-/

namespace WikiPhysics.FlashLamp

noncomputable section

theorem discharge (V0 t0 C K t : ℝ) (hV : 0 < V0) (hC : 0 < C) (hK : 0 < K) (ht : 0 ≤ t) (h0 : t0 = C * K ^ 2 / V0) :
    HasDerivAt (fun t => V0 / (1 + t / t0)) (-((V0 / (1 + t / t0)) ^ 2 / K ^ 2) / C) t := by
  have ht0 : 0 < t0 := by rw [h0]; positivity
  have hd : (1 + t / t0) ≠ 0 := by positivity
  have h1 : HasDerivAt (fun t : ℝ => 1 + t / t0) (1 / t0) t := by
    simpa using ((hasDerivAt_id t).div_const t0).const_add 1
  have h2 := (hasDerivAt_const t V0).div h1 hd
  convert h2 using 1
  have hk : C * K ^ 2 = t0 * V0 := by rw [h0]; field_simp
  have e : -((V0 / (1 + t / t0)) ^ 2 / K ^ 2) / C = -(V0 ^ 2 / (1 + t / t0) ^ 2) / (C * K ^ 2) := by
    field_simp
  rw [e, hk]
  field_simp
  try ring

theorem quarter (V0 : ℝ) (h : V0 ≠ 0) : (V0 / (1 + 1)) ^ 2 / V0 ^ 2 = 1 / 4 ∧
    1 - (V0 / (1 + 1)) ^ 2 / V0 ^ 2 = 3 / 4 := by
  have e : (V0 / (1 + 1)) ^ 2 / V0 ^ 2 = 1 / 4 := by field_simp; norm_num
  constructor
  · exact e
  · rw [e]; norm_num

theorem half_voltage (V K : ℝ) : (V / 2 / K) ^ 2 = (V / K) ^ 2 / 4 := by ring

theorem root_law (k A t : ℝ) (ht : 0 ≤ t) : k * A * √(t / 4) = k * A * √t / 2 := by
  have : √(t / 4) = √t / 2 := by
    rw [Real.sqrt_div ht, show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  rw [this]; ring

theorem camera : (330e-6 * 300 ^ 2 / 2 : ℝ) = 14.85 ∧ (14.85 / 0.5e-3 : ℝ) = 29700 := by norm_num

theorem lamp : ((1000 / 20) ^ 2 : ℝ) = 2500 ∧ (1000 / 2500 : ℝ) = 0.4 ∧ (330e-6 * 20 ^ 2 / 300 : ℝ) = 0.44e-3 := by norm_num

theorem black_body : (5.2e8 : ℝ) < 5.670374e-8 * 9800 ^ 4 ∧ (5.670374e-8 * 9800 ^ 4 : ℝ) < (5.3e8 : ℝ) ∧
    (8 : ℝ) < (9800 / 5772) ^ 4 ∧ ((9800 / 5772) ^ 4 : ℝ) < (8.4 : ℝ) := by norm_num

theorem heat_depth : (28e-6 : ℝ) ^ 2 < 8e-7 * 1e-3 ∧ (8e-7 * 1e-3 : ℝ) < (29e-6 : ℝ) ^ 2 := by norm_num

theorem freeze : (800 * 10e-6 : ℝ) = 8e-3 ∧ (1.5 * 10e-6 : ℝ) = 15e-6 := by norm_num

end

end WikiPhysics.FlashLamp
