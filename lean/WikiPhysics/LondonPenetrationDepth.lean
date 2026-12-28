import WikiPhysics.Basic

/-!
# London penetration depth (עומק החדירה של לונדון)

Exact statements:
* `decay`: `B₀ e^{-x/l}` satisfies `B'' = B/l²`; `pairs`: the depth is the same for electrons and for pairs;
* `pippard`: `l² = L² ξ / l` gives `l³ = L² ξ`; `two_fluid`: worked values at 0.5, 0.9 and 0.95 of `T_c`.

Experiment (axioms):
* `lam_a`, `lam_b`: YBa₂Cu₃O₆.₉₂, 126.1 ± 1.2 ± 3 nm and 105.5 ± 1.0 ± 3 nm (Kiefl et al., PRB 81, 180502, 2010).
  The bar used here is the **linear sum** of the statistical and the systematic error (our conservative choice).
* `isotropic_outside_error_bar`: the superfluid density along b exceeds that along a by at least 20 %.
* `lam_Nb`: 27 ± 3 nm for niobium (Suter et al., PRB 72, 024506, 2005).
* `free_electron_outside_error_bar`: one free electron per niobium atom (5.56e28 per m³, handbook value) gives
  22.5 nm, below the measured bar.

Not checked: the 0.65 prefactor of the Pippard limit, the dirty-limit formula, the BCS temperature dependence.
-/

namespace WikiPhysics.LondonPenetrationDepth

noncomputable section

open Real

theorem exp_scaled (k x : ℝ) : HasDerivAt (fun x => exp (-k * x)) (-k * exp (-k * x)) x := by
  have h0 : HasDerivAt (fun x : ℝ => -k * x) (-k) x := by
    simpa using (hasDerivAt_id x).const_mul (-k)
  convert h0.exp using 1; ring

/-- with `k = 1/l`: `B' = -kB` and `B'' = k² B` -/
theorem decay (B k x : ℝ) :
    HasDerivAt (fun x => B * exp (-k * x)) (-k * B * exp (-k * x)) x ∧
    HasDerivAt (fun x => -k * B * exp (-k * x)) (k ^ 2 * (B * exp (-k * x))) x := by
  constructor
  · convert (exp_scaled k x).const_mul B using 1; ring
  · convert (exp_scaled k x).const_mul (-k * B) using 1; ring

theorem pairs (m n e μ : ℝ) (hn : n ≠ 0) (he : e ≠ 0) (hμ : μ ≠ 0) :
    2 * m / (μ * (n / 2) * (2 * e) ^ 2) = m / (μ * n * e ^ 2) := by
  field_simp
  try ring

theorem pippard (l L ξ : ℝ) (hl : l ≠ 0) (h : l ^ 2 = L ^ 2 * (ξ / l)) : l ^ 3 = L ^ 2 * ξ := by
  have : l ^ 3 = l ^ 2 * l := by ring
  rw [this, h]
  field_simp

theorem two_fluid : (1 - 0.5 ^ 4 : ℝ) = 0.9375 ∧ (1 - 0.9 ^ 4 : ℝ) = 0.3439 ∧
    (1.70 : ℝ) ^ 2 * 0.3439 < 1 ∧ 1 < (1.71 : ℝ) ^ 2 * 0.3439 := by norm_num

/-! ## YBCO -/

axiom lam_a : ℝ
axiom lam_a_bar : (pm 126.1 4.2).mem lam_a
axiom lam_b : ℝ
axiom lam_b_bar : (pm 105.5 4.0).mem lam_b

theorem isotropic_outside_error_bar : (1.2 : ℝ) < (lam_a / lam_b) ^ 2 := by
  have a1 : (126.1 - 4.2 : ℝ) ≤ lam_a := lam_a_bar.1
  have b1 : (105.5 - 4.0 : ℝ) ≤ lam_b := lam_b_bar.1
  have b2 : lam_b ≤ (105.5 + 4.0 : ℝ) := lam_b_bar.2
  have hb : (0 : ℝ) < lam_b := by linarith [show (0 : ℝ) < 105.5 - 4.0 by norm_num]
  have h : (1.11 : ℝ) < lam_a / lam_b := by
    rw [lt_div_iff₀ hb]
    have : (1.11 : ℝ) * (105.5 + 4.0) < 126.1 - 4.2 := by norm_num
    linarith
  have h2 : (1.11 : ℝ) ^ 2 < (lam_a / lam_b) ^ 2 := by gcongr
  have h3 : (1.2 : ℝ) < 1.11 ^ 2 := by norm_num
  linarith

theorem ratio_central : (1.42 : ℝ) < (126.1 / 105.5) ^ 2 ∧ ((126.1 / 105.5) ^ 2 : ℝ) < (1.44 : ℝ) := by norm_num

/-! ## Niobium -/

/-- nm -/
axiom lam_Nb : ℝ
axiom lam_Nb_bar : (pm 27 3).mem lam_Nb

/-- `λ² = m/(μ₀ n e²)` in nm², with `μ₀ = 1.25663706e-6`, `n = 5.56e28` -/
def free_sq : ℝ := 9.1093837e-31 / (1.25663706e-6 * 5.56e28 * 1.602176634e-19 ^ 2) * 1e18

theorem free_value : (22.5 : ℝ) ^ 2 < free_sq ∧ free_sq < (22.6 : ℝ) ^ 2 := by
  unfold free_sq
  constructor <;> norm_num

theorem free_electron_outside_error_bar : √free_sq < lam_Nb := by
  have h1 : (27 - 3 : ℝ) ≤ lam_Nb := lam_Nb_bar.1
  have h2 : √free_sq < 22.6 := by
    rw [Real.sqrt_lt' (by norm_num)]; exact free_value.2
  linarith [show (22.6 : ℝ) < 27 - 3 by norm_num]

/-! ## Pearl length -/

theorem pearl : (2 * 90 ^ 2 / 5 : ℝ) = 3240 := by norm_num

/-- kinetic inductance per square, pH -/
theorem kinetic : (2.0 : ℝ) < 1.25663706e-6 * (90e-9) ^ 2 / 5e-9 * 1e12 ∧
    (1.25663706e-6 * (90e-9) ^ 2 / 5e-9 * 1e12 : ℝ) < (2.1 : ℝ) := by norm_num

end

end WikiPhysics.LondonPenetrationDepth
