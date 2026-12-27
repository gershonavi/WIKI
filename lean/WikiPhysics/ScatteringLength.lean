import WikiPhysics.Basic

/-!
# Scattering length — אורך פיזור

Checks of the derivations and worked numbers in the article.

* `sigma_from_cot`: `4π/(k² cot²δ + k²) = 4π sin²δ/k²` (s-wave cross section, using cot² + 1 = 1/sin²);
* `sigma_zero_energy`: the effective-range cross section `4π/(k² + (−1/a + r₀k²/2)²)` equals `4πa²` at k = 0;
* `hard_sphere_cross_section`: 4π·(1 fm)² lies in (12.56, 12.57) fm² (0.126 b);
* `square_well_matching`: from `K cot(KR) = 1/(R − a)` (cleared of denominators) follows `a = R − tan(KR)/K`;
* `born_weak_well`: Born's `a = m/(2πħ²)·∫V` for the square well equals `−2mV₀R³/(3ħ²)`;
* `well_pi_div_four`, `well_three_pi_div_four`: the worked examples `a/R = 1 − 4/π ∈ (−0.274, −0.272)` and
  `a/R = 1 + 4/(3π) ∈ (1.4244, 1.4245)`, with tan(π/4) = 1 and tan(3π/4) = −1 proved;
* `pole_relation`: at the pole `k cot δ = −κ` the effective-range expansion gives `1/a = κ − r₀κ²/2`;
* deuteron: reduced mass, `κ² ∈ (0.05364, 0.053642)` fm⁻², `κ ∈ (0.23160, 0.23161)`, `1/κ ∈ (4.317, 4.319)` fm,
  and the predicted triplet scattering length `1/(κ − r_t κ²/2) ∈ (5.416, 5.419)` fm;
* `np_cross_section`: π(a_s² + 3a_t²) ∈ (20.48, 20.49) b; `b_hydrogen`: 2·(a_s + 3a_t)/4 = −3.7455 fm;
* `virtual_state`: (ħc)²/(2mc² a_s²) ∈ (0.0735, 0.0736) MeV;
* nickel neutron optics: N ∈ (9.13, 9.15)·10²⁸ m⁻³, `√(Nb/π) ∈ (1.73, 1.74)·10⁷ m⁻¹`, critical angle per Å
  in (0.0991°, 0.0993°), Fermi potential ∈ (245, 246) neV, critical velocity ∈ (6.84, 6.86) m/s.

**Experimental axiom (published bar, quoted from memory).** The n–p triplet scattering length
`a_t = 5.419 ± 0.007 fm`. Inputs of the prediction: the deuteron binding energy 2.224566 MeV, the proton and
neutron rest energies 938.272 and 939.565 MeV, and the triplet effective range r_t = 1.753 fm (all quoted from
memory, used as central values). `a_t_within_error_bar`: the effective-range prediction lies inside the bar.
The neutron-scattering lengths (−3.74 fm for H, 10.3 fm for Ni) and a_s = −23.748 fm are also quoted from memory
and used only as inputs.
-/

namespace WikiPhysics.ScatteringLength

open Real

noncomputable section

/-! ## s-wave cross section -/

theorem sigma_from_cot (k δ : ℝ) (hk : k ≠ 0) (hs : Real.sin δ ≠ 0) :
    4 * π / (k ^ 2 * (Real.cos δ / Real.sin δ) ^ 2 + k ^ 2) = 4 * π * Real.sin δ ^ 2 / k ^ 2 := by
  have e1 : k ^ 2 * (Real.cos δ / Real.sin δ) ^ 2 + k ^ 2
      = k ^ 2 * (Real.cos δ ^ 2 + Real.sin δ ^ 2) / Real.sin δ ^ 2 := by
    first | (field_simp; ring) | field_simp
  rw [e1, Real.cos_sq_add_sin_sq, mul_one, div_div_eq_mul_div]

theorem sigma_zero_energy (a r0 : ℝ) (ha : a ≠ 0) :
    4 * π / ((0 : ℝ) ^ 2 + (-1 / a + r0 * 0 ^ 2 / 2) ^ 2) = 4 * π * a ^ 2 := by
  first | (simp; done) | (simp; field_simp) | (field_simp; ring) | field_simp

theorem hard_sphere_cross_section : 12.56 < 4 * π * 1 ^ 2 ∧ 4 * π * 1 ^ 2 < 12.57 := by
  have h1 := Real.pi_gt_d4; have h2 := Real.pi_lt_d4
  constructor <;> nlinarith

/-! ## Square well -/

/-- The matching condition `K cot(KR) = 1/(R − a)`, cleared of denominators, gives `a = R − tan(KR)/K`. -/
theorem square_well_matching (K R a : ℝ) (hK : K ≠ 0) (hc : Real.cos (K * R) ≠ 0)
    (h : K * Real.cos (K * R) * (R - a) = Real.sin (K * R)) :
    a = R - Real.tan (K * R) / K := by
  rw [Real.tan_eq_sin_div_cos, ← h]
  have e : K * Real.cos (K * R) * (R - a) / Real.cos (K * R) / K = R - a := by
    rw [div_div, mul_comm (Real.cos (K * R)) K]
    exact mul_div_cancel_left₀ _ (mul_ne_zero hK hc)
  rw [e]
  ring

/-- Born approximation for the square well: (m/(2πħ²))·(−V₀·(4/3)πR³) = −2mV₀R³/(3ħ²). -/
theorem born_weak_well (m V0 R hb : ℝ) (hb0 : hb ≠ 0) :
    m / (2 * π * hb ^ 2) * (-V0 * (4 / 3 * π * R ^ 3)) = -(2 * m * V0 * R ^ 3) / (3 * hb ^ 2) := by
  have := Real.pi_pos.ne'
  first | (field_simp; ring) | field_simp

theorem tan_three_pi_div_four : Real.tan (3 * π / 4) = -1 := by
  have e : 3 * π / 4 = π - π / 4 := by ring
  rw [e, Real.tan_eq_sin_div_cos, Real.sin_pi_sub, Real.cos_pi_sub, Real.sin_pi_div_four,
    Real.cos_pi_div_four]
  have : Real.sqrt 2 / 2 ≠ 0 := by positivity
  rw [div_neg, div_self this]

theorem well_pi_div_four :
    1 - Real.tan (π / 4) / (π / 4) = 1 - 4 / π ∧ -0.274 < 1 - 4 / π ∧ 1 - 4 / π < -0.272 := by
  have hp := Real.pi_pos
  have h1 := Real.pi_gt_d4; have h2 := Real.pi_lt_d4
  refine ⟨?_, ?_, ?_⟩
  · rw [Real.tan_pi_div_four, one_div_div]
  · have : 4 / π < (1.274 : ℝ) := by rw [div_lt_iff₀ hp]; nlinarith
    linarith
  · have : (1.272 : ℝ) < 4 / π := by rw [lt_div_iff₀ hp]; nlinarith
    linarith

theorem well_three_pi_div_four :
    1 - Real.tan (3 * π / 4) / (3 * π / 4) = 1 + 4 / (3 * π) ∧
    1.4244 < 1 + 4 / (3 * π) ∧ 1 + 4 / (3 * π) < 1.4245 := by
  have hp := Real.pi_pos
  have h1 := Real.pi_gt_d4; have h2 := Real.pi_lt_d4
  refine ⟨?_, ?_, ?_⟩
  · rw [tan_three_pi_div_four]; first | (field_simp; ring) | field_simp | ring
  · have : (0.4244 : ℝ) < 4 / (3 * π) := by rw [lt_div_iff₀ (by positivity)]; nlinarith
    linarith
  · have : 4 / (3 * π) < (0.4245 : ℝ) := by rw [div_lt_iff₀ (by positivity)]; nlinarith
    linarith

/-! ## Shallow bound state and effective range -/

theorem pole_relation (a r0 κ : ℝ) (h : -κ = -1 / a - 1 / 2 * r0 * κ ^ 2) :
    1 / a = κ - 1 / 2 * r0 * κ ^ 2 := by linear_combination h

/-- Reduced mass of n–p, MeV. -/
def mred : ℝ := 938.272 * 939.565 / (938.272 + 939.565)

/-- ħc in MeV·fm (from the exact SI constants). -/
def hbarc : ℝ := 197.3269804

/-- Deuteron binding energy, MeV (quoted from memory). -/
def Bd : ℝ := 2.224566

/-- κ² = 2 m B/(ħc)², fm⁻². -/
def kappa2 : ℝ := 2 * mred * Bd / hbarc ^ 2

def kappa : ℝ := Real.sqrt kappa2

/-- Triplet effective range, fm (quoted from memory). -/
def rt : ℝ := 1.753

/-- Effective-range prediction of the triplet scattering length, fm. -/
def at_pred : ℝ := 1 / (kappa - 1 / 2 * rt * kappa2)

theorem mred_value : 469.45 < mred ∧ mred < 469.47 := by
  unfold mred; constructor <;> norm_num

theorem kappa2_value : 0.05364 < kappa2 ∧ kappa2 < 0.053642 := by
  unfold kappa2 mred Bd hbarc; constructor <;> norm_num

theorem kappa_value : 0.23160 < kappa ∧ kappa < 0.23161 := by
  obtain ⟨a, b⟩ := kappa2_value
  unfold kappa
  constructor
  · rw [Real.lt_sqrt (by norm_num)]; nlinarith
  · rw [Real.sqrt_lt' (by norm_num)]; nlinarith

theorem inv_kappa : 4.317 < 1 / kappa ∧ 1 / kappa < 4.319 := by
  obtain ⟨a, b⟩ := kappa_value
  have hk : 0 < kappa := by linarith
  constructor
  · rw [lt_div_iff₀ hk]; nlinarith
  · rw [div_lt_iff₀ hk]; nlinarith

theorem denom_value : 0.18458 < kappa - 1 / 2 * rt * kappa2 ∧ kappa - 1 / 2 * rt * kappa2 < 0.18460 := by
  obtain ⟨a, b⟩ := kappa_value
  obtain ⟨c, d⟩ := kappa2_value
  unfold rt
  constructor <;> nlinarith

theorem at_pred_value : 5.416 < at_pred ∧ at_pred < 5.419 := by
  obtain ⟨a, b⟩ := denom_value
  have hd : 0 < kappa - 1 / 2 * rt * kappa2 := by linarith
  unfold at_pred
  constructor
  · rw [lt_div_iff₀ hd]; nlinarith
  · rw [div_lt_iff₀ hd]; nlinarith

/-- Measured n–p triplet scattering length, fm. -/
axiom a_t_measured : ℝ
/-- Published bar 5.419 ± 0.007 fm (quoted from memory). -/
axiom a_t_bar : (pm 5.419 0.007).mem a_t_measured

theorem a_t_within_error_bar : (pm 5.419 0.007).mem at_pred := by
  obtain ⟨a, b⟩ := at_pred_value
  constructor
  · change (5.419 : ℝ) - 0.007 ≤ _; linarith
  · change _ ≤ (5.419 : ℝ) + 0.007; linarith

/-! ## n–p system -/

theorem np_cross_section :
    2048 < π * ((-23.748) ^ 2 + 3 * 5.419 ^ 2) ∧ π * ((-23.748) ^ 2 + 3 * 5.419 ^ 2) < 2049 := by
  have h1 := Real.pi_gt_d4; have h2 := Real.pi_lt_d4
  constructor <;> nlinarith

theorem b_hydrogen : 2 * ((-23.748 : ℝ) + 3 * 5.419) / 4 = -3.7455 := by norm_num

theorem triplet_only : 369 < 4 * π * (5.419 : ℝ) ^ 2 ∧ 4 * π * (5.419 : ℝ) ^ 2 < 370 := by
  have h1 := Real.pi_gt_d4; have h2 := Real.pi_lt_d4
  constructor <;> nlinarith

theorem virtual_state :
    0.0735 < hbarc ^ 2 / (2 * mred * (-23.748) ^ 2) ∧ hbarc ^ 2 / (2 * mred * (-23.748) ^ 2) < 0.0736 := by
  unfold hbarc mred
  constructor <;> norm_num

/-! ## Neutron optics of nickel -/

/-- Nickel atoms per m³: 8.908 g/cm³, 58.693 g/mol. -/
def NNi : ℝ := 8.908 / 58.693 * 6.02214076e23 * 1e6
/-- Coherent scattering length of natural nickel, m (quoted from memory). -/
def bNi : ℝ := 10.3e-15

theorem NNi_value : 9.13e28 < NNi ∧ NNi < 9.15e28 := by
  unfold NNi; constructor <;> norm_num

/-- √(Nb/π) ∈ (1.73, 1.74)·10⁷ m⁻¹, checked on squares. -/
theorem theta_c_per_wavelength :
    (1.73e7 : ℝ) ^ 2 < NNi * bNi / π ∧ NNi * bNi / π < (1.74e7 : ℝ) ^ 2 := by
  have hp := Real.pi_pos
  have h1 := Real.pi_gt_d4; have h2 := Real.pi_lt_d4
  unfold NNi bNi
  constructor
  · rw [lt_div_iff₀ hp]; nlinarith
  · rw [div_lt_iff₀ hp]; nlinarith

/-- 1.731e-3 rad per Å is between 0.0991° and 0.0993°: θ° = θ·180/π. -/
theorem theta_c_degrees :
    0.0991 < 1.7311e-3 * 180 / π ∧ 1.7311e-3 * 180 / π < 0.0993 := by
  have hp := Real.pi_pos
  have h1 := Real.pi_gt_d4; have h2 := Real.pi_lt_d4
  constructor
  · rw [lt_div_iff₀ hp]; nlinarith
  · rw [div_lt_iff₀ hp]; nlinarith

/-- Neutron mass, kg (quoted from memory). -/
def mn : ℝ := 1.67492750e-27

/-- Fermi potential 2πħ²Nb/m_n with ħ = h/(2π): equals h² N b/(2π m_n); between 245 and 246 neV. -/
theorem fermi_potential :
    245e-9 * e < h ^ 2 * NNi * bNi / (2 * π * mn) ∧ h ^ 2 * NNi * bNi / (2 * π * mn) < 246e-9 * e := by
  have hp := Real.pi_pos
  have h1 := Real.pi_gt_d4; have h2 := Real.pi_lt_d4
  have hm : 0 < 2 * π * mn := by unfold mn; positivity
  unfold NNi bNi
  constructor
  · rw [lt_div_iff₀ hm]; unfold mn; norm_num [h, e]; nlinarith
  · rw [div_lt_iff₀ hm]; unfold mn; norm_num [h, e]; nlinarith

/-- Critical velocity √(2V/m) with V = 3.9275e-26 J: between 6.84 and 6.86 m/s (on squares). -/
theorem critical_velocity :
    (6.84 : ℝ) ^ 2 * mn < 2 * 3.9275e-26 ∧ 2 * 3.9275e-26 < (6.86 : ℝ) ^ 2 * mn := by
  unfold mn; constructor <;> norm_num

end

end WikiPhysics.ScatteringLength
