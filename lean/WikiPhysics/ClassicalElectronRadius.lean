import WikiPhysics.Basic

/-!
# Classical electron radius (רדיוס האלקטרון הקלאסי)

Inputs (CODATA 2022, quoted from memory, used as exact): `α = 7.2973525643e-3`,
reduced Compton wavelength `ƛ_C = 3.8615926744e-13 m`, Bohr radius `a₀ = 5.29177210544e-11 m`.

Exact derivations:
* `scale_ladder`: with `α = e²/(4πε₀ħc)`, `a₀ = 4πε₀ħ²/(m e²)`, `ƛ_C = ħ/(m c)` and
  `r_e = e²/(4πε₀ m c²)`: `r_e = α ƛ_C` and `ƛ_C = α a₀`;
* `uniform_sphere_energy`: `∫₀^R (3kQ²/R⁶) r⁴ dr = (3/5) kQ²/R` — the work to assemble a uniformly
  charged ball shell by shell;
* `radius_from_energy`: setting `c₀ k e²/R = m c²` gives `R = c₀ r_e`
  (c₀ = 3/5 for a ball, 1/2 for a shell, 1 for the conventional definition);
* `spin_speed`: `ħ/(2 m r_e) = c/(2α)` when `r_e = α ħ/(m c)`.

Numbers:
* `re_value`: `α ƛ_C ∈ (2.81794, 2.81795)×10⁻¹⁵ m`; `re_from_a0`: `α² a₀` in the same interval;
* `spin_speed_value`: `1/(2α) ∈ (68.51, 68.52)`;
* `qed_log`: `(3α/2π) ln(Λ/m)` with `ln(Λ/m) < 52` (Planck scale) is below 0.19.

Experiment (one axiom):
* `rp`: the proton charge radius, CODATA 2018 `0.8409(4)` fm (published bar, from memory).
  `ratio_about_three`: `r_e/r_p ∈ (3.34, 3.36)`.
-/

namespace WikiPhysics.ClassicalElectronRadius

noncomputable section

theorem scale_ladder (e ε0 ħ c m : ℝ) (he : e ≠ 0) (hε : ε0 ≠ 0) (hħ : ħ ≠ 0) (hc : c ≠ 0)
    (hm : m ≠ 0) :
    e ^ 2 / (4 * Real.pi * ε0 * m * c ^ 2) = (e ^ 2 / (4 * Real.pi * ε0 * ħ * c)) * (ħ / (m * c)) ∧
    ħ / (m * c) = (e ^ 2 / (4 * Real.pi * ε0 * ħ * c)) * (4 * Real.pi * ε0 * ħ ^ 2 / (m * e ^ 2)) := by
  have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'
  constructor
  · first | (field_simp; ring) | field_simp
  · first | (field_simp; ring) | field_simp

theorem uniform_sphere_energy (k Q R : ℝ) (hR : R ≠ 0) :
    ∫ r in (0 : ℝ)..R, 3 * k * Q ^ 2 / R ^ 6 * r ^ 4 = (3 / 5) * k * Q ^ 2 / R := by
  rw [intervalIntegral.integral_const_mul, integral_pow]
  push_cast
  first | (field_simp; ring) | field_simp | ring

theorem radius_from_energy (c0 k e R m c : ℝ) (hR : R ≠ 0) (hm : m ≠ 0) (hc : c ≠ 0)
    (h : c0 * k * e ^ 2 / R = m * c ^ 2) : R = c0 * (k * e ^ 2 / (m * c ^ 2)) := by
  have h2 : c0 * k * e ^ 2 = m * c ^ 2 * R := by
    rw [div_eq_iff hR] at h; linarith
  have hmc : m * c ^ 2 ≠ 0 := mul_ne_zero hm (pow_ne_zero 2 hc)
  rw [mul_div_assoc', eq_div_iff hmc]
  linarith

theorem spin_speed (α ħ m c : ℝ) (hα : α ≠ 0) (hħ : ħ ≠ 0) (hm : m ≠ 0) (hc : c ≠ 0) :
    ħ / (2 * m * (α * ħ / (m * c))) = c / (2 * α) := by
  first | (field_simp; ring) | field_simp

def al : ℝ := 7.2973525643e-3
def lamC : ℝ := 3.8615926744e-13
def a0 : ℝ := 5.29177210544e-11

theorem re_value : (2.81794e-15 : ℝ) < al * lamC ∧ al * lamC < 2.81795e-15 := by
  unfold al lamC; norm_num

theorem re_from_a0 : (2.81794e-15 : ℝ) < al ^ 2 * a0 ∧ al ^ 2 * a0 < 2.81795e-15 := by
  unfold al a0; norm_num

theorem spin_speed_value : (68.51 : ℝ) < 1 / (2 * al) ∧ 1 / (2 * al) < 68.52 := by
  unfold al; norm_num

theorem qed_log (L : ℝ) (hL0 : 0 ≤ L) (hL : L < 52) : 3 * al / (2 * Real.pi) * L < 0.19 := by
  have p1 := Real.pi_gt_d4
  have hpos : 0 < 2 * Real.pi := by positivity
  have h1 : 3 * al / (2 * Real.pi) < 0.00349 := by
    rw [div_lt_iff₀ hpos]; unfold al; nlinarith
  have h2 : 0 ≤ 3 * al / (2 * Real.pi) := by unfold al; positivity
  nlinarith

/-- Proton charge radius, metres (CODATA 2018). -/
axiom rp : ℝ
axiom rp_bar : (0.8405e-15 : ℝ) ≤ rp ∧ rp ≤ 0.8413e-15

theorem ratio_about_three : 3.34 * rp < al * lamC ∧ al * lamC < 3.36 * rp := by
  have := rp_bar; have := re_value
  constructor <;> nlinarith

end

end WikiPhysics.ClassicalElectronRadius
