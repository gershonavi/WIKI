import WikiPhysics.Basic

/-!
# Higgs mechanism — מנגנון היגס

**Experimental axioms** (PDG 2024, published uncertainties): m_W = 80.3692(133) GeV, m_Z = 91.1880(20) GeV, and the MS-bar weak mixing angle
sin²θ = 0.23129(4) (the last value from memory).
* `rho_measured`: ρ = m_W²/(m_Z²(1 − s²)) lies between 1.009 and 1.012;
* `doublet_within_two_percent`: the tree-level value 1 of a doublet agrees to 1.2 % (the rest are radiative corrections, not derived here);
  `triplet_outside_error_bar`: the value 1/2 of a Y = 1 triplet is excluded.

Theory: `mass_term_breaks_gauge`, `potential_minimum`, `potential_expansion`, `kinetic_term` (|∂h + i(v+h)(∂θ − eA)|²/2), `mass_matrix`
(only gW³ − g'B appears; the photon combination drops out), `mass_ratio`. Numbers: `predicted_W`, `couplings`, `tau_to_mu`, `london`.

**Not checked:** quantum corrections, unitarity of WW scattering, the early-universe statements, the LHC signal strengths.
-/

namespace WikiPhysics.HiggsMechanismMain

noncomputable section

axiom mW : ℝ
axiom mW_bar : (pm 80.3692 0.0133).mem mW
axiom mZ : ℝ
axiom mZ_bar : (pm 91.1880 0.0020).mem mZ
axiom s2 : ℝ
axiom s2_bar : (pm 0.23129 0.00004).mem s2

def rho : ℝ := mW ^ 2 / (mZ ^ 2 * (1 - s2))

theorem rho_measured : (1.009 : ℝ) < rho ∧ rho < 1.012 := by
  have a1 : (80.3692 : ℝ) - 0.0133 ≤ mW := mW_bar.1
  have a2 : mW ≤ (80.3692 : ℝ) + 0.0133 := mW_bar.2
  have b1 : (91.1880 : ℝ) - 0.0020 ≤ mZ := mZ_bar.1
  have b2 : mZ ≤ (91.1880 : ℝ) + 0.0020 := mZ_bar.2
  have c1 : (0.23129 : ℝ) - 0.00004 ≤ s2 := s2_bar.1
  have c2 : s2 ≤ (0.23129 : ℝ) + 0.00004 := s2_bar.2
  have w1 : ((80.3692 : ℝ) - 0.0133) ^ 2 ≤ mW ^ 2 := pow_le_pow_left₀ (by norm_num) a1 2
  have w2 : mW ^ 2 ≤ ((80.3692 : ℝ) + 0.0133) ^ 2 := pow_le_pow_left₀ (by linarith) a2 2
  have z1 : ((91.1880 : ℝ) - 0.0020) ^ 2 ≤ mZ ^ 2 := pow_le_pow_left₀ (by norm_num) b1 2
  have z2 : mZ ^ 2 ≤ ((91.1880 : ℝ) + 0.0020) ^ 2 := pow_le_pow_left₀ (by linarith) b2 2
  have d1 : ((91.1880 : ℝ) - 0.0020) ^ 2 * (1 - (0.23129 + 0.00004)) ≤ mZ ^ 2 * (1 - s2) :=
    mul_le_mul z1 (by linarith) (by norm_num) (sq_nonneg _)
  have d2 : mZ ^ 2 * (1 - s2) ≤ ((91.1880 : ℝ) + 0.0020) ^ 2 * (1 - (0.23129 - 0.00004)) :=
    mul_le_mul z2 (by linarith) (by linarith) (by norm_num)
  have hp : 0 < mZ ^ 2 * (1 - s2) := lt_of_lt_of_le (by norm_num) d1
  unfold rho
  constructor
  · rw [lt_div_iff₀ hp]; norm_num at w1 d2; nlinarith
  · rw [div_lt_iff₀ hp]; norm_num at w2 d1; nlinarith

theorem doublet_within_two_percent : |rho - 1| < 0.012 := by
  obtain ⟨a, b⟩ := rho_measured
  rw [abs_lt]; constructor <;> linarith

theorem triplet_outside_error_bar : (1 / 2 : ℝ) < rho - 0.5 := by linarith [rho_measured.1]

/-- a mass term is not invariant: the change is 2Ad + d² with d = ∂α/e -/
theorem mass_term_breaks_gauge (A d : ℝ) : (A + d) ^ 2 - A ^ 2 = 2 * A * d + d ^ 2 := by ring

def V (mu2 lam r : ℝ) : ℝ := -mu2 * r ^ 2 + lam * r ^ 4

/-- the value at r² = μ²/(2λ) is the lowest one -/
theorem potential_minimum (mu2 lam r : ℝ) (hl : 0 < lam) : -(mu2 ^ 2 / (4 * lam)) ≤ V mu2 lam r := by
  have key : V mu2 lam r + mu2 ^ 2 / (4 * lam) = lam * (r ^ 2 - mu2 / (2 * lam)) ^ 2 := by
    unfold V; field_simp; ring
  have : 0 ≤ lam * (r ^ 2 - mu2 / (2 * lam)) ^ 2 := by positivity
  linarith

/-- with μ² = λv² and r² = (v+x)²/2 the quadratic term is λv²x² = ½ m² x², m² = 2λv² -/
theorem potential_expansion (lam v x : ℝ) :
    -(lam * v ^ 2) * ((v + x) ^ 2 / 2) + lam * ((v + x) ^ 2 / 2) ^ 2 =
      -(lam * v ^ 4 / 4) + lam * v ^ 2 * x ^ 2 + lam * v * x ^ 3 + lam / 4 * x ^ 4 := by ring

theorem kinetic_term (dh dth A e' v x : ℝ) (B : ℝ) (hB : e' * B = e' * A - dth) :
    Complex.normSq (⟨dh, (v + x) * (dth - e' * A)⟩ : ℂ) / 2 = dh ^ 2 / 2 + (e' * B) ^ 2 * (v + x) ^ 2 / 2 := by
  rw [Complex.normSq_mk, hB]; ring

/-- lower component of (g σ·W + g'B)(0, v)ᵀ squared; the combination g'W³ + gB does not occur -/
theorem mass_matrix (g g' W1 W2 W3 B v : ℝ) :
    (g * W1 * v) ^ 2 + (g * W2 * v) ^ 2 + ((-g * W3 + g' * B) * v) ^ 2 =
      v ^ 2 * (g ^ 2 * W1 ^ 2 + g ^ 2 * W2 ^ 2 + (g * W3 - g' * B) ^ 2) := by ring

theorem photon_massless (g g' A : ℝ) : g * (g' * A) - g' * (g * A) = 0 := by ring

theorem mass_ratio (g g' v : ℝ) (hv : v ≠ 0) (hg : g ^ 2 + g' ^ 2 ≠ 0) :
    (g * v / 2) ^ 2 / ((g ^ 2 + g' ^ 2) * v ^ 2 / 4) = g ^ 2 / (g ^ 2 + g' ^ 2) := by
  have h4 : (g * v / 2) ^ 2 = g ^ 2 * (v ^ 2 / 4) := by ring
  have h5 : (g ^ 2 + g' ^ 2) * v ^ 2 / 4 = (g ^ 2 + g' ^ 2) * (v ^ 2 / 4) := by ring
  rw [h4, h5, mul_div_mul_right _ _ (by positivity)]

theorem couplings : |2 * 80.3692 / 246.22 - (0.6528 : ℝ)| < 0.0001 ∧ |(125.20 : ℝ) ^ 2 / (2 * 246.22 ^ 2) - 0.1293| < 0.0001 := by
  constructor <;> (rw [abs_lt]; constructor <;> norm_num)

/-- m_W² = πα/(√2 G_F s²): the square of the prediction lies between 80.1² and 80.4² GeV² -/
theorem predicted_W (q : ℝ) (h1 : 1.41421 < q) (h2 : q < 1.41422) :
    (80.1 : ℝ) ^ 2 * (q * 1.16638e-5 * 0.23129) < Real.pi / 127.95 ∧ Real.pi / 127.95 < (80.4 : ℝ) ^ 2 * (q * 1.16638e-5 * 0.23129) := by
  have p1 := Real.pi_gt_d4
  have p2 := Real.pi_lt_d4
  constructor
  · rw [lt_div_iff₀ (by norm_num)]; norm_num at h2 ⊢; linarith
  · rw [div_lt_iff₀ (by norm_num)]; norm_num at h1 ⊢; linarith

theorem tau_to_mu : |(1776.9 / 105.66 : ℝ) ^ 2 - 282.8| < 0.1 := by rw [abs_lt]; constructor <;> norm_num

theorem london : (12.5e-9 : ℝ) ^ 2 < 9.109e-31 / (1.2566e-6 * 1.8e29 * (1.602e-19) ^ 2) ∧
    9.109e-31 / (1.2566e-6 * 1.8e29 * (1.602e-19) ^ 2) < (12.6e-9 : ℝ) ^ 2 := by constructor <;> norm_num

end

end WikiPhysics.HiggsMechanismMain
