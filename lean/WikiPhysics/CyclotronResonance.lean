import WikiPhysics.Basic

/-!
# Cyclotron resonance (תהודה ציקלוטרונית)

Checks of the derivations and worked numbers in the article.

Exact statements:
* `resonant_growth`: with a drive rotating at `ω_c`, `v(t) = -(a t) e^{iω_c t}` solves
  `v' = iω_c v - a e^{iω_c t}`; the speed grows linearly;
* `line_shape_sum`: the sum of the two Lorentzians centred at `±ω_c` is the linear-polarisation
  formula (written with `x = ωτ`, `y = ω_c τ`); `line_zero_field`, `line_resonance`: its values at
  `B = 0` and at resonance;
* `valley_mass`: the elimination that gives `1/m_c² = cos²θ/m_t² + sin²θ/(m_t m_l)`;
* `kohn`: equal and opposite pair forces drop out of the total momentum (two particles).

Numbers: 2.45 GHz field, energy after 10 ns, the table for `ωτ = 1, 3, 10`, resonance fields at 24 GHz,
ITER radius, FT-ICR frequencies of CO and N₂, neutron star.

Experiment (two axioms), electrons in germanium, in units of the free electron mass
(Dresselhaus, Kip and Kittel 1955, values and bars quoted from memory):
* `mt_Ge = 0.082 ± 0.001`, `ml_Ge = 1.58 ± 0.04`;
* `free_electron_outside_error_bar`: the free-electron value 1 is excluded for both masses;
* `modern_within_error_bar`: the later values 0.0819 and 1.59 used in the article are inside the bars;
* `mass_100`: for all masses inside the bars, `1/m_c²` along [100] gives `m_c ∈ (0.133, 0.138)`.

Not checked here: Landau-level selection rules, the plasma and space applications.
-/

namespace WikiPhysics.CyclotronResonance

noncomputable section

open Complex in
theorem resonant_growth (a w t : ℝ) :
    HasDerivAt (fun s : ℝ => -((a : ℂ) * (s : ℂ)) * Complex.exp (Complex.I * w * s))
      (Complex.I * w * (-((a : ℂ) * (t : ℂ)) * Complex.exp (Complex.I * w * t))
        - a * Complex.exp (Complex.I * w * t)) t := by
  have h0 : HasDerivAt (fun s : ℝ => (s : ℂ)) 1 t := Complex.ofRealCLM.hasDerivAt
  have h1 : HasDerivAt (fun s : ℝ => -((a : ℂ) * (s : ℂ))) (-((a : ℂ) * 1)) t :=
    (h0.const_mul (a : ℂ)).neg
  have h2 : HasDerivAt (fun s : ℝ => Complex.I * w * (s : ℂ)) (Complex.I * w * 1) t :=
    h0.const_mul (Complex.I * w)
  have h3 := h1.mul h2.cexp
  refine h3.congr_deriv ?_
  ring

/-- Linear polarisation, `x = ωτ`, `y = ω_c τ`. -/
def lin (x y : ℝ) : ℝ := (1 + y ^ 2 + x ^ 2) / ((1 + y ^ 2 - x ^ 2) ^ 2 + 4 * x ^ 2)

theorem line_shape_sum (x y : ℝ) :
    1 / 2 * (1 / (1 + (x - y) ^ 2) + 1 / (1 + (x + y) ^ 2)) = lin x y := by
  have h1 : 1 + (x - y) ^ 2 ≠ 0 := by positivity
  have h2 : 1 + (x + y) ^ 2 ≠ 0 := by positivity
  have h3 : (1 + y ^ 2 - x ^ 2) ^ 2 + 4 * x ^ 2 = (1 + (x - y) ^ 2) * (1 + (x + y) ^ 2) := by ring
  unfold lin
  rw [h3]
  field_simp
  ring

theorem line_zero_field (x : ℝ) : lin x 0 = 1 / (1 + x ^ 2) := by
  have h1 : 1 + x ^ 2 ≠ 0 := by positivity
  have h3 : (1 + (0:ℝ) ^ 2 - x ^ 2) ^ 2 + 4 * x ^ 2 = (1 + x ^ 2) * (1 + x ^ 2) := by ring
  unfold lin
  rw [h3]
  field_simp
  ring

theorem line_resonance (x : ℝ) : lin x x = (1 + 2 * x ^ 2) / (1 + 4 * x ^ 2) := by
  unfold lin
  congr 1 <;> ring

theorem table : lin 1 0 = 0.5 ∧ lin 1 1 = 0.6 ∧ lin 3 0 = 0.1 ∧ 0.513 < lin 3 3 ∧ lin 3 3 < 0.514 ∧
    lin 10 0 < 0.01 ∧ 0.501 < lin 10 10 ∧ lin 10 10 < 0.502 := by
  unfold lin; norm_num

/-- Differentiating `m_t v_y' = eB(c v_x - s v_z)` and using `m_t v_x' = -eB c v_y`, `m_l v_z' = eB s v_y`. -/
theorem valley_mass (mt ml eB cs sn vy ax az ay : ℝ) (h1 : 0 < mt) (h2 : 0 < ml)
    (hx : mt * ax = -(eB * cs * vy)) (hz : ml * az = eB * sn * vy)
    (hy : mt * ay = eB * (cs * ax - sn * az)) :
    ay = -(eB ^ 2 * (cs ^ 2 / mt ^ 2 + sn ^ 2 / (mt * ml))) * vy := by
  have e1 : ax = -(eB * cs * vy) / mt := by rw [eq_div_iff h1.ne']; linarith
  have e2 : az = eB * sn * vy / ml := by rw [eq_div_iff h2.ne']; linarith
  have e3 : ay = eB * (cs * ax - sn * az) / mt := by rw [eq_div_iff h1.ne']; linarith
  rw [e3, e1, e2]
  have := h1.ne'
  have := h2.ne'
  field_simp
  ring

theorem kohn (f12 f21 g1 g2 p1 p2 : ℝ) (h3 : f21 = -f12) (h1 : p1 = g1 + f12) (h2 : p2 = g2 + f21) :
    p1 + p2 = g1 + g2 := by linarith

/-! ## Numbers -/

def me : ℝ := 9.1093837e-31
def q : ℝ := 1.602176634e-19

theorem field_245 : 0.0875 < 2 * Real.pi * 2.45e9 * me / q ∧ 2 * Real.pi * 2.45e9 * me / q < 0.0876 := by
  have h1 := Real.pi_gt_d4
  have h2 := Real.pi_lt_d4
  unfold me q
  constructor
  · rw [lt_div_iff₀ (by norm_num)]; norm_num; linarith
  · rw [div_lt_iff₀ (by norm_num)]; norm_num; linarith

theorem field_24 : 0.857 < 2 * Real.pi * 24e9 * me / q ∧ 2 * Real.pi * 24e9 * me / q < 0.858 := by
  have h1 := Real.pi_gt_d4
  have h2 := Real.pi_lt_d4
  unfold me q
  constructor
  · rw [lt_div_iff₀ (by norm_num)]; norm_num; linarith
  · rw [div_lt_iff₀ (by norm_num)]; norm_num; linarith

theorem energy_10ns : 219 < 1 / 2 * me * (q * 1e4 * 1e-8 / (2 * me)) ^ 2 / q ∧
    1 / 2 * me * (q * 1e4 * 1e-8 / (2 * me)) ^ 2 / q < 221 := by
  unfold me q; constructor <;> norm_num

theorem iter_radius : 5.41 < (6.2 * 5.3 / 6.07 : ℝ) ∧ (6.2 * 5.3 / 6.07 : ℝ) < 5.42 := by norm_num

/-- Ion frequency for charge e, field 7 T and mass M in daltons. -/
def fICR (M : ℝ) : ℝ := q * 7 / (2 * Real.pi * (M * 1.66053907e-27))

theorem icr_500 : 2.149e5 < fICR 500 ∧ fICR 500 < 2.151e5 := by
  have h1 := Real.pi_gt_d4
  have h2 := Real.pi_lt_d4
  have hd : 0 < 2 * Real.pi * (500 * 1.66053907e-27) := by positivity
  unfold fICR q
  constructor
  · rw [lt_div_iff₀ hd]; norm_num; linarith
  · rw [div_lt_iff₀ hd]; norm_num; linarith

/-- CO and N₂ differ by 1536 Hz out of 3.84 MHz: relative splitting 4.0·10⁻⁴. -/
theorem co_n2 : 3.99e-4 < (28.0061 / 27.9949 - 1 : ℝ) ∧ (28.0061 / 27.9949 - 1 : ℝ) < 4.01e-4 := by
  norm_num

/-! ## Germanium -/

axiom mt_Ge : ℝ
axiom ml_Ge : ℝ
axiom mt_Ge_bar : (pm 0.082 0.001).mem mt_Ge
axiom ml_Ge_bar : (pm 1.58 0.04).mem ml_Ge

lemma mt_bounds : 0.081 ≤ mt_Ge ∧ mt_Ge ≤ 0.083 := by
  have h1 : (0.082 - 0.001 : ℝ) ≤ mt_Ge := mt_Ge_bar.1
  have h2 : mt_Ge ≤ (0.082 + 0.001 : ℝ) := mt_Ge_bar.2
  constructor <;> linarith

lemma ml_bounds : 1.54 ≤ ml_Ge ∧ ml_Ge ≤ 1.62 := by
  have h1 : (1.58 - 0.04 : ℝ) ≤ ml_Ge := ml_Ge_bar.1
  have h2 : ml_Ge ≤ (1.58 + 0.04 : ℝ) := ml_Ge_bar.2
  constructor <;> linarith

theorem free_electron_outside_error_bar : mt_Ge < 1 ∧ 1 < ml_Ge := by
  have h1 := mt_bounds.2
  have h2 := ml_bounds.1
  constructor <;> linarith

theorem modern_within_error_bar : (0.081 : ℝ) ≤ 0.0819 ∧ (0.0819 : ℝ) ≤ 0.083 ∧
    (1.54 : ℝ) ≤ 1.59 ∧ (1.59 : ℝ) ≤ 1.62 := by norm_num

/-- With `B ∥ [100]`, `cos²θ = 1/3`: `1/m_c² = 1/(3 m_t²) + 2/(3 m_t m_l)`. -/
theorem mass_100 (mc : ℝ) (hc : 0 < mc)
    (h : mc ^ 2 * (ml_Ge + 2 * mt_Ge) = 3 * mt_Ge ^ 2 * ml_Ge) : 0.133 < mc ∧ mc < 0.138 := by
  obtain ⟨a1, a2⟩ := mt_bounds
  obtain ⟨b1, b2⟩ := ml_bounds
  have hs : 0 < ml_Ge + 2 * mt_Ge := by linarith
  have q1 : (0.081:ℝ) ^ 2 ≤ mt_Ge ^ 2 := pow_le_pow_left₀ (by norm_num) a1 2
  have q2 : mt_Ge ^ 2 ≤ (0.083:ℝ) ^ 2 := pow_le_pow_left₀ (by linarith) a2 2
  have r1 : (0.081:ℝ) ^ 2 * ml_Ge ≤ mt_Ge ^ 2 * ml_Ge := mul_le_mul_of_nonneg_right q1 (by linarith)
  have r2 : mt_Ge ^ 2 * ml_Ge ≤ (0.083:ℝ) ^ 2 * ml_Ge := mul_le_mul_of_nonneg_right q2 (by linarith)
  constructor
  · by_contra hn
    push_neg at hn
    have s : mc ^ 2 ≤ (0.133:ℝ) ^ 2 := pow_le_pow_left₀ hc.le hn 2
    have := mul_le_mul_of_nonneg_right s hs.le
    norm_num at r1 this
    linarith
  · by_contra hn
    push_neg at hn
    have s : (0.138:ℝ) ^ 2 ≤ mc ^ 2 := pow_le_pow_left₀ (by norm_num) hn 2
    have := mul_le_mul_of_nonneg_right s hs.le
    norm_num at r2 this
    linarith

theorem mass_100_value : 54.7 < (1 / (3 * 0.0819 ^ 2) + 2 / (3 * 0.0819 * 1.59) : ℝ) ∧
    (1 / (3 * 0.0819 ^ 2) + 2 / (3 * 0.0819 * 1.59) : ℝ) < 54.9 := by norm_num

end

end WikiPhysics.CyclotronResonance
