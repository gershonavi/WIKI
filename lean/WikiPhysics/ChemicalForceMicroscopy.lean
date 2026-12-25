import WikiPhysics.Basic

/-!
# Chemical force microscopy (מיקרוסקופיית כוח כימית)

No experimental axiom. The surface energies, tip radius and effective modulus in the article
are illustrative input numbers, not measurements checked here.

Exact checks:
* JKR contact: with `u = a^{3/2}` and `s² = 6πWK`, the load `P = K u²/R − s u` equals
  `(K/R)(u − Rs/(2K))² − (3/2)πWR`, so the pull-off force (the minimum of P) is `(3/2)πWR`,
  reached at `u* = Rs/(2K)`;
* at pull-off the contact radius cubed is a quarter of the zero-load value:
  `(3πWR²/(2K)) / (6πWR²/K) = 1/4`;
* the DMT pull-off force `2πRW` is 4/3 of the JKR value;
* capillary force: Laplace pressure `γ/r` on the wetted area `π · 2R · (2r cos θ)` gives
  `4πRγ cos θ`, independent of the meniscus radius `r`;
* Bell–Evans: the most probable rupture force `F* = (k_BT/x) ln(r x/(k₀ k_BT))` satisfies
  `k₀ exp(F* x/k_BT) = r x/k_BT`, the stationarity condition `k' = k²/r` of the rupture-force
  density for `k(F) = k₀ exp(F x/k_BT)`;
* numbers: JKR pull-off for `W = 0.04 J/m²`, `R = 50 nm` between 9.42 and 9.43 nN; thermal rms
  force `√(k k_B T)` for `k = 0.06 N/m` at 298.15 K between 15.71 and 15.72 pN.
-/

namespace WikiPhysics.ChemicalForceMicroscopy

open WikiPhysics Real

/-- JKR load in terms of `u = a^{3/2}`, completed to a square. -/
theorem jkr_square (K R W s u : ℝ) (hK : K ≠ 0) (hR : R ≠ 0) (hs : s ^ 2 = 6 * π * W * K) :
    K * u ^ 2 / R - s * u = K / R * (u - R * s / (2 * K)) ^ 2 - 3 / 2 * π * W * R := by
  have h1 : R * s ^ 2 / (4 * K) = 3 / 2 * π * W * R := by
    rw [hs]; field_simp <;> ring
  rw [← h1]
  field_simp <;> ring

/-- The JKR pull-off force: the load never falls below `−(3/2)πWR`, and reaches it. -/
theorem jkr_pull_off (K R W s : ℝ) (hK : 0 < K) (hR : 0 < R) (hs : s ^ 2 = 6 * π * W * K) :
    (∀ u : ℝ, -(3 / 2 * π * W * R) ≤ K * u ^ 2 / R - s * u) ∧
      K * (R * s / (2 * K)) ^ 2 / R - s * (R * s / (2 * K)) = -(3 / 2 * π * W * R) := by
  constructor
  · intro u
    rw [jkr_square K R W s u hK.ne' hR.ne' hs]
    have : 0 ≤ K / R * (u - R * s / (2 * K)) ^ 2 := mul_nonneg (div_pos hK hR).le (sq_nonneg _)
    linarith
  · rw [jkr_square K R W s _ hK.ne' hR.ne' hs]
    simp

/-- At pull-off, `a³` is one quarter of its zero-load value. -/
theorem jkr_radius_ratio (W R K : ℝ) (hW : W ≠ 0) (hR : R ≠ 0) (hK : K ≠ 0) :
    (3 * π * W * R ^ 2 / (2 * K)) / (6 * π * W * R ^ 2 / K) = 1 / 4 := by
  have hpi : π ≠ 0 := Real.pi_pos.ne'
  field_simp <;> ring

/-- DMT over JKR pull-off force. -/
theorem dmt_over_jkr (R W : ℝ) (hR : R ≠ 0) (hW : W ≠ 0) :
    (2 * π * R * W) / (3 / 2 * π * R * W) = 4 / 3 := by
  have hpi : π ≠ 0 := Real.pi_pos.ne'
  field_simp <;> ring

/-- Capillary force of a small meniscus between a sphere and a flat. -/
theorem capillary_force (γ r R θ : ℝ) (hr : r ≠ 0) :
    γ / r * (π * (2 * R * (2 * r * Real.cos θ))) = 4 * π * R * γ * Real.cos θ := by
  field_simp <;> ring

/-- Bell–Evans most probable rupture force. -/
noncomputable def Fstar (kT x r k0 : ℝ) : ℝ := kT / x * Real.log (r * x / (k0 * kT))

theorem bell_evans_stationary (kT x r k0 : ℝ) (hkT : 0 < kT) (hx : 0 < x) (hr : 0 < r)
    (hk0 : 0 < k0) :
    k0 * Real.exp (Fstar kT x r k0 * x / kT) = r * x / kT := by
  have hkT' : kT ≠ 0 := hkT.ne'
  have hx' : x ≠ 0 := hx.ne'
  have hk0' : k0 ≠ 0 := hk0.ne'
  have h1 : Fstar kT x r k0 * x / kT = Real.log (r * x / (k0 * kT)) := by
    unfold Fstar; field_simp
  rw [h1, Real.exp_log (by positivity)]
  field_simp

/-- The stationarity condition `(x/kT) k = k²/r` holds exactly at `k = r x/kT`. -/
theorem stationarity_condition (kT x r k : ℝ) (hkT : kT ≠ 0) (hr : r ≠ 0) (hk : k ≠ 0)
    (h : x / kT * k = k ^ 2 / r) : k = r * x / kT := by
  rw [div_mul_eq_mul_div, div_eq_div_iff hkT hr] at h
  rw [eq_div_iff hkT]
  have : k * (k * kT - r * x) = 0 := by linear_combination -h
  rcases mul_eq_zero.mp this with h0 | h0
  · exact absurd h0 hk
  · linarith

/-- JKR pull-off force for `W = 0.04 J/m²`, `R = 50 nm`. -/
theorem jkr_numeric : 9.42e-9 < 3 / 2 * π * 0.04 * 50e-9 ∧ 3 / 2 * π * 0.04 * 50e-9 < 9.43e-9 := by
  have h1 := Real.pi_gt_d4
  have h2 := Real.pi_lt_d4
  constructor <;> nlinarith

/-- Thermal rms force of a 0.06 N/m cantilever at 298.15 K. -/
theorem thermal_force_numeric :
    15.71e-12 < Real.sqrt (0.06 * (kB * 298.15)) ∧ Real.sqrt (0.06 * (kB * 298.15)) < 15.72e-12 := by
  unfold kB
  constructor
  · rw [Real.lt_sqrt (by norm_num)]; norm_num
  · rw [Real.sqrt_lt' (by norm_num)]; norm_num

end WikiPhysics.ChemicalForceMicroscopy
