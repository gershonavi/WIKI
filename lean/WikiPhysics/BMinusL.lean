import WikiPhysics.Basic

/-!
# B − L — charges of one generation, anomaly cancellation, and proton decay

Part 1 (exact arithmetic, no experiment). One Standard-Model generation as left-handed Weyl
fields, with multiplicity (colour × isospin), B − L, weak hypercharge Y_W (Q = T₃ + Y_W/2) and
the SO(10) charge X (X = 1 on the 10, −3 on the 5̄, 5 on the singlet of SU(5)).
* `relation_*`: X + 2Y_W = 5(B − L) for every field;
* `cubic_anomaly_with_nuR`, `grav_anomaly_with_nuR`: with a right-handed neutrino the
  [U(1)_{B−L}]³ and gravitational anomalies cancel;
* `cubic_anomaly_without_nuR`: without it they do not (sum −1), so a gauged B − L needs ν^c.

Part 2 (experiment, weak check). Experimental axiom: the Super-Kamiokande lower bound on the
proton lifetime in p → e⁺π⁰, τ > 2.4 × 10³⁴ yr (a one-sided bound, stated as such).
Theory: the dimensional estimate τ ≈ M_X⁴ / (α² m_p⁵), converted with ħ and the year.
This is an order-of-magnitude estimate, not a calculation of the rate.
* `light_X_excluded`: M_X = 3 × 10¹⁴ GeV, α = 1/40 gives τ below the bound;
* `heavy_X_allowed`: M_X = 10¹⁶ GeV, α = 1/40 gives τ above it.
-/

namespace WikiPhysics.BMinusL

/-- 5(B − L) − X − 2 Y_W, which should vanish. -/
def rel (bl yw x : ℚ) : ℚ := 5 * bl - x - 2 * yw

theorem relation_Q : rel (1/3) (1/3) 1 = 0 := by norm_num [rel]
theorem relation_uc : rel (-1/3) (-4/3) 1 = 0 := by norm_num [rel]
theorem relation_dc : rel (-1/3) (2/3) (-3) = 0 := by norm_num [rel]
theorem relation_L : rel (-1) (-1) (-3) = 0 := by norm_num [rel]
theorem relation_ec : rel 1 2 1 = 0 := by norm_num [rel]
theorem relation_nuc : rel 1 0 5 = 0 := by norm_num [rel]

/-- Σ multiplicity × (B − L)ᵏ over one generation; `nu` = 1 includes ν^c. -/
def anom (k : ℕ) (nu : ℚ) : ℚ :=
  6 * (1/3) ^ k + 3 * (-1/3) ^ k + 3 * (-1/3) ^ k + 2 * (-1) ^ k + 1 * 1 ^ k + nu * 1 ^ k

theorem cubic_anomaly_with_nuR : anom 3 1 = 0 := by norm_num [anom]
theorem grav_anomaly_with_nuR : anom 1 1 = 0 := by norm_num [anom]
theorem cubic_anomaly_without_nuR : anom 3 0 = -1 := by norm_num [anom]

/-! ### Proton decay -/

def tauBound : ℝ := 2.4e34
axiom tauP : ℝ
axiom tauP_bound : tauBound < tauP

def mp : ℝ := 0.93827208816
def hbarGeVs : ℝ := 6.582119569e-25
def year : ℝ := 3.15576e7

/-- τ in years from M_X (GeV) and α. -/
noncomputable def tauEst (M α : ℝ) : ℝ := M ^ 4 / (α ^ 2 * mp ^ 5) * hbarGeVs / year

theorem light_X_excluded : tauEst 3e14 (1/40) < tauBound := by
  unfold tauEst tauBound mp hbarGeVs year; norm_num

theorem heavy_X_allowed : tauBound < tauEst 1e16 (1/40) := by
  unfold tauEst tauBound mp hbarGeVs year; norm_num

end WikiPhysics.BMinusL
