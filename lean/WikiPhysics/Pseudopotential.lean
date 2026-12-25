import WikiPhysics.Basic

/-!
# Pseudopotential method (שיטת הפסאודופוטנציאל)

Experimental input (axiom): Ashcroft's (1963) fit of the aluminium Fermi surface
(de Haas–van Alphen data) to a two-parameter nearly-free-electron model,
`V₂₀₀ = 0.76 eV`, with **our** ±15% bar (the fit itself has no quoted bar).

Theory: Ashcroft's empty-core pseudopotential with `Z = 3`, `r_c = 1.12 a₀`,
`a = 7.6534 a₀`, screened by the Lindhard function. For `q = G₂₀₀ = 4π/a`:
`V_bare = (Z/(π a)) sin(π c)` hartree with `c = 4r_c/a − 1/2`; the Lindhard
`ε(G₂₀₀)` is taken as an input in `[1.29, 1.30]` (it contains a logarithm).

Checks:
* `pk_shift`: the Phillips–Kleinman rearrangement
  `Hφ − Σ E_c P φ = E φ − E Σ P φ  ↔  (H + (E − E_c)P) φ = E φ` (one core state, scalars);
* `coulomb_prefactor`: `4πZ/(Ω q²) = Z/(π a)` for `Ω = a³/4`, `q = 4π/a`;
* `phase_shift`: `G₂₀₀ r_c = π/2 + π c`, so `cos(G₂₀₀ r_c) = −sin(π c)`;
* `v200_within_error_bar`: the screened value (between 0.69 and 0.70 eV, from
  `y − y³/4 < sin y < y` and π bounds) lies inside our bar around 0.76 eV.
-/

namespace WikiPhysics.Pseudopotential

open WikiPhysics

theorem pk_shift (H E Ec P φ : ℝ) :
    (H * φ - Ec * P * φ = E * φ - E * P * φ) ↔ ((H + (E - Ec) * P) * φ = E * φ) := by
  constructor <;> intro h <;> linarith

theorem coulomb_prefactor (Z a : ℝ) (ha : a ≠ 0) :
    4 * Real.pi * Z / (a ^ 3 / 4 * (4 * Real.pi / a) ^ 2) = Z / (Real.pi * a) := by
  have hp : Real.pi ≠ 0 := Real.pi_ne_zero
  field_simp

theorem phase_shift (a rc : ℝ) (ha : a ≠ 0) :
    Real.cos (4 * Real.pi / a * rc) = -Real.sin (Real.pi * (4 * rc / a - 1 / 2)) := by
  have : 4 * Real.pi / a * rc = Real.pi * (4 * rc / a - 1 / 2) + Real.pi / 2 := by
    field_simp; ring
  rw [this, Real.cos_add_pi_div_two]

def bar200 : Bar := pm 0.76 0.114
axiom V200_meas : ℝ
axiom V200_meas_in : bar200.mem V200_meas

/-- `c = 4 · 1.12 / 7.6534 − 1/2`; screened `V₂₀₀` in eV. -/
noncomputable def cAl : ℝ := 4 * 1.12 / 7.6534 - 1 / 2

theorem v200_within_error_bar (ε : ℝ) (he1 : 1.29 ≤ ε) (he2 : ε ≤ 1.30) :
    bar200.mem (27.2114 * (3 / (Real.pi * 7.6534)) * Real.sin (Real.pi * cAl) / ε) := by
  have p1 := Real.pi_gt_d4
  have p2 := Real.pi_lt_d4
  have hp : 0 < Real.pi := Real.pi_pos
  have hc1 : 0.08536 < cAl := by unfold cAl; norm_num
  have hc2 : cAl < 0.08537 := by unfold cAl; norm_num
  set y := Real.pi * cAl with hy
  have y1 : 0.26815 < y := by
    have := mul_lt_mul'' p1 hc1 (by norm_num) (by norm_num)
    rw [hy]; linarith
  have y2 : y < 0.26820 := by
    have := mul_lt_mul'' p2 hc2 (le_of_lt hp) (by linarith)
    rw [hy]; linarith
  have s1 : Real.sin y < y := Real.sin_lt (by linarith)
  have s2 : y - y ^ 3 / 4 < Real.sin y := Real.sin_gt_sub_cube (by linarith) (by linarith)
  have y3 : y ^ 3 < 0.26820 ^ 3 := pow_lt_pow_left₀ y2 (by linarith) (by norm_num)
  have hs1 : 0.2633 < Real.sin y := by linarith
  have hs2 : Real.sin y < 0.26820 := by linarith
  have k1 : 27.2114 * (3 / (Real.pi * 7.6534)) < 3.3954 := by
    rw [mul_div_assoc', div_lt_iff₀ (by positivity)]; nlinarith
  have k2 : 3.3951 < 27.2114 * (3 / (Real.pi * 7.6534)) := by
    rw [mul_div_assoc', lt_div_iff₀ (by positivity)]; nlinarith
  have hk : 0 < 27.2114 * (3 / (Real.pi * 7.6534)) := by positivity
  have hε : 0 < ε := by linarith
  simp only [bar200, pm]
  constructor
  · rw [le_div_iff₀ hε]; nlinarith
  · rw [div_le_iff₀ hε]; nlinarith

end WikiPhysics.Pseudopotential
