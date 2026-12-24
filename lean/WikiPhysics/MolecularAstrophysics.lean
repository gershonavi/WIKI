import WikiPhysics.Basic

/-!
# Atomic and molecular astrophysics — the CO J = 1 → 0 line as a rigid rotor

* Exact SI: h = 6.62607015 × 10⁻³⁴ J s; u = 1.66053906660 × 10⁻²⁷ kg (taken as exact).
* Experimental axiom: rest frequency of ¹²C¹⁶O J = 1 → 0, 115.2712018 GHz; we use *our* bar
  ± 0.01 GHz, the precision allowed by a bond length quoted to four digits (Δν/ν = 2Δr/r).
* Theory: rigid rotor, E_J = B J(J+1), B = h²/(8π² μ r²), so ν(1→0) = 2B/h = h/(4π² μ r²),
  μ = 6.8562086 u (reduced mass of ¹²C¹⁶O, taken as given).
  - `co_within`: with the vibrationally averaged bond length r₀ = 1.1309 Å, ν lies in the bar;
  - `co_re_excluded`: with the equilibrium bond length r_e = 1.128323 Å, ν ≈ 115.80 GHz is
    excluded — zero-point vibration stretches the mean bond, a 0.46 % effect.
-/

namespace WikiPhysics.MolecularAstrophysics

def hP : ℝ := 6.62607015e-34
def muCO : ℝ := 6.8562086 * 1.66053906660e-27

/-- ν(1→0) in GHz for bond length r (m). -/
noncomputable def coGHz (r : ℝ) : ℝ := hP / (4 * Real.pi ^ 2 * muCO * r ^ 2) / 1e9

def coBar : Bar := ⟨115.2712018 - 0.01, 115.2712018 + 0.01⟩
axiom nuCO : ℝ
axiom nuCO_measured : coBar.mem nuCO

theorem co_within : coBar.mem (coGHz 1.1309e-10) := by
  have h1 := Real.pi_gt_d6
  have h2 := Real.pi_lt_d6
  have hp : 0 < Real.pi := Real.pi_pos
  have s1 : (3.141592 : ℝ) ^ 2 < Real.pi ^ 2 := by nlinarith
  have s2 : Real.pi ^ 2 < (3.141593 : ℝ) ^ 2 := by nlinarith
  have hq : 0 < 4 * Real.pi ^ 2 * muCO * (1.1309e-10 : ℝ) ^ 2 := by unfold muCO; positivity
  unfold coGHz coBar
  constructor
  · show (115.2712018 - 0.01 : ℝ) ≤ hP / (4 * Real.pi ^ 2 * muCO * (1.1309e-10) ^ 2) / 1e9
    rw [le_div_iff₀ (by norm_num), le_div_iff₀ hq]
    unfold hP muCO; nlinarith
  · show hP / (4 * Real.pi ^ 2 * muCO * (1.1309e-10) ^ 2) / 1e9 ≤ 115.2712018 + 0.01
    rw [div_le_iff₀ (by norm_num), div_le_iff₀ hq]
    unfold hP muCO; nlinarith

theorem co_re_excluded : ¬ coBar.mem (coGHz 1.128323e-10) := by
  have h2 := Real.pi_lt_d6
  have hp : 0 < Real.pi := Real.pi_pos
  have s2 : Real.pi ^ 2 < (3.141593 : ℝ) ^ 2 := by nlinarith
  have hq : 0 < 4 * Real.pi ^ 2 * muCO * (1.128323e-10 : ℝ) ^ 2 := by unfold muCO; positivity
  rintro ⟨-, h⟩
  have h' : hP / (4 * Real.pi ^ 2 * muCO * (1.128323e-10) ^ 2) / 1e9 ≤ 115.2712018 + 0.01 := h
  rw [div_le_iff₀ (by norm_num), div_le_iff₀ hq] at h'
  unfold hP muCO at h'
  nlinarith

end WikiPhysics.MolecularAstrophysics
