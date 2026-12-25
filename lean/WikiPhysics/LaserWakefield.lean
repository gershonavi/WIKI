import Mathlib

/-!
# Laser wakefield electron acceleration

No experimental axiom: cold-plasma wave-breaking field and 1D dephasing estimates
for n = 10^18 cm⁻³ and λ0 = 0.8 μm (illustrative parameters).
-/

namespace WikiPhysics.LaserWakefield

def qe : ℝ := 1.602176634e-19
def me : ℝ := 9.1093837015e-31
def eps0 : ℝ := 8.8541878128e-12
def cl : ℝ := 299792458

/-- The wave-breaking field `E0 = m c ω_p / e` with `ω_p = √(n e²/(ε0 m))`
equals `c √(n m / ε0)` (algebra). -/
theorem E0_form (n m e ε c : ℝ) (hn : 0 ≤ n) (hm : 0 < m) (he : 0 < e) (hε : 0 < ε) :
    m * c * Real.sqrt (n * e ^ 2 / (ε * m)) / e = c * Real.sqrt (n * m / ε) := by
  have h1 : n * e ^ 2 / (ε * m) = (n * m / ε) * (e / m) ^ 2 := by
    first | (field_simp; ring) | field_simp
  rw [h1, Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]
  first | (field_simp; ring) | field_simp

/-- Numerically, at n = 10^24 m⁻³: `E0 = c √(n m/ε0) ∈ (9.61, 9.62) × 10^10 V/m`. -/
theorem E0_value : (9.61e10:ℝ) < cl * Real.sqrt (1e24 * me / eps0) ∧
    cl * Real.sqrt (1e24 * me / eps0) < 9.62e10 := by
  have h1 : (320.75:ℝ) < Real.sqrt (1e24 * me / eps0) := by
    unfold me eps0; rw [Real.lt_sqrt (by norm_num)]; norm_num
  have h2 : Real.sqrt (1e24 * me / eps0) < 320.85 := by
    unfold me eps0; rw [Real.sqrt_lt' (by norm_num)]; norm_num
  unfold cl
  constructor <;> nlinarith

/-- 1D dephasing estimate `L_d = λ_p γ_p² / 2` with λ_p = 33.39 μm, γ_p² = 1742:
L_d ∈ (29.0, 29.1) mm. -/
theorem dephasing : (29.0e-3:ℝ) < 33.39e-6 * 1742 / 2 ∧ (33.39e-6:ℝ) * 1742 / 2 < 29.1e-3 := by
  constructor <;> norm_num

/-- Energy gain with the average field E0/2 over L_d: `96.16e9 · 0.0290 / 2 ∈ (1.39, 1.40) GeV`. -/
theorem energy_gain : (1.39e9:ℝ) < 96.16e9 * 0.0290 / 2 ∧ (96.16e9:ℝ) * 0.0290 / 2 < 1.40e9 := by
  constructor <;> norm_num

/-- Energy scales as `1/n`: the 1D estimate `E0 L_d ∝ √n · n^{-3/2} = 1/n`. -/
theorem inverse_density (k n : ℝ) (hn : 0 < n) :
    (k * Real.sqrt n) * (1 / (n * Real.sqrt n)) = k / n := by
  have hs : 0 < Real.sqrt n := Real.sqrt_pos.mpr hn
  first | (field_simp; ring) | field_simp

end WikiPhysics.LaserWakefield
