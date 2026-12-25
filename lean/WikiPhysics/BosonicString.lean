import WikiPhysics.Basic

/-!
# Bosonic string theory (תורת המיתרים הבוזונית)

Bosonic string theory is not a theory of nature (tachyon, no fermions), so there
is **no experimental axiom for the string theory itself**. The one measured
input is historical: the hadronic Regge slope, from the PDG masses
* ρ(770): `775.26 ± 0.23 MeV`, J = 1;
* ρ₃(1690): `1688.8 ± 2.1 MeV`, J = 3.
`regge_slope_bar` shows that every pair of masses inside these bars gives a slope
`α' = 2 / (M₃² − M₁²)` between 0.880 and 0.895 GeV⁻²: **propagation only** (it
checks the number in the article, not a prediction).

Exact checks:
* critical dimension: `(D − 2)/24 = 1 ↔ D = 26`;
* the regulated sum `Σ n e^{−εn} = e^ε/(e^ε − 1)² = 1/(4 sinh²(ε/2))`, in the
  algebraic form `x²/(x² − 1)² = 1/(x − x⁻¹)²` with `x = e^{ε/2}`;
* level counting with 24 transverse oscillators: N = 2 gives `24 + 300 = 324 =
  25·26/2 − 1` (a single SO(25) spin-2 multiplet), N = 3 gives
  `24 + 576 + C(26,3) = 3200`;
* closed string N = Ñ = 1: `24² = 576 = 299 + 276 + 1` (graviton, B-field, dilaton);
* the Hagedorn temperature `1/(4π√α')` for `α' = 0.89 GeV⁻²` lies between
  0.084 and 0.085 GeV.
-/

namespace WikiPhysics.BosonicString

open WikiPhysics

theorem critical_dimension (D : ℝ) : (D - 2) / 24 = 1 ↔ D = 26 := by
  constructor
  · intro h; field_simp at h; linarith
  · intro h; subst h; norm_num

theorem regulated_sum (x : ℝ) (hx : 0 < x) :
    x ^ 2 / (x ^ 2 - 1) ^ 2 = 1 / (x - x⁻¹) ^ 2 := by
  have hx0 : x ≠ 0 := ne_of_gt hx
  have e : x - x⁻¹ = (x ^ 2 - 1) / x := by
    rw [eq_div_iff hx0, sub_mul, inv_mul_cancel₀ hx0]; ring
  rw [e, div_pow, one_div_div]

theorem level2 : 24 + 24 * 25 / 2 = 324 ∧ 25 * 26 / 2 - 1 = 324 := by norm_num

theorem level3 : 24 + 24 * 24 + Nat.choose 26 3 = 3200 := by decide

theorem closed_massless : 24 * 24 = 576 ∧ 24 * 25 / 2 - 1 = 299 ∧ 24 * 23 / 2 = 276 ∧
    299 + 276 + 1 = 576 := by norm_num

/-- PDG masses (GeV). -/
def rho_bar : Bar := pm 0.77526 0.00023
def rho3_bar : Bar := pm 1.6888 0.0021
axiom M1 : ℝ
axiom M1_in : rho_bar.mem M1
axiom M3 : ℝ
axiom M3_in : rho3_bar.mem M3

theorem regge_slope_bar :
    0.880 < 2 / (M3 ^ 2 - M1 ^ 2) ∧ 2 / (M3 ^ 2 - M1 ^ 2) < 0.895 := by
  obtain ⟨a1, b1⟩ := M1_in
  obtain ⟨a3, b3⟩ := M3_in
  simp only [rho_bar, rho3_bar, pm] at *
  have u3 : M3 ^ 2 ≤ 1.6909 ^ 2 := by nlinarith
  have l3 : 1.6867 ^ 2 ≤ M3 ^ 2 := by nlinarith
  have u1 : M1 ^ 2 ≤ 0.77549 ^ 2 := by nlinarith
  have l1 : 0.77503 ^ 2 ≤ M1 ^ 2 := by nlinarith
  have hd : 0 < M3 ^ 2 - M1 ^ 2 := by nlinarith
  constructor
  · rw [lt_div_iff₀ hd]; nlinarith
  · rw [div_lt_iff₀ hd]; nlinarith

theorem hagedorn (s : ℝ) (hs : 0 < s) (h2 : s ^ 2 = 0.89) :
    0.084 < 1 / (4 * Real.pi * s) ∧ 1 / (4 * Real.pi * s) < 0.085 := by
  have p1 := Real.pi_gt_d2
  have p2 := Real.pi_lt_d4
  have slo : 0.943 < s := by nlinarith
  have shi : s < 0.944 := by nlinarith
  have hd : 0 < 4 * Real.pi * s := by positivity
  constructor
  · rw [lt_div_iff₀ hd]; nlinarith
  · rw [div_lt_iff₀ hd]; nlinarith

end WikiPhysics.BosonicString
