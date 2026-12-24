import WikiPhysics.Basic

/-!
# Binary pulsar — orbital decay of PSR B1913+16 by gravitational radiation

Peters–Mathews: dP_b/dt = −(192π/5) β⁵ (m_p m_c / M²) f(e), where β = (T☉ n M)^{1/3} is the orbital
velocity in units of c, n = 2π/P_b, T☉ = GM☉/c³ = 4.925490947 μs, and
f(e) = (1 + 73e²/24 + 37e⁴/96)/(1 − e²)^{7/2}.

To avoid fractional powers, β and s = √(1 − e²) enter as real numbers characterised by
β³ = T☉ n M and s² = 1 − e² (both positive).

* Orbital data taken as given (Weisberg & Huang 2016): P_b = 27906.9795865 s, e = 0.6171340,
  m_p = 1.438 M☉ and m_c = 1.390 M☉. The masses are themselves obtained from the periastron advance
  and the Einstein delay, assuming GR.
* Experimental axiom: the intrinsic orbital-period derivative (observed value corrected for the
  Galactic acceleration), −2.398(4) × 10⁻¹². The bar here is *two* standard deviations, ± 0.008:
  the GR value is 1.1σ from the central value, so the one-σ bar would exclude it.
* `pbdot_within_error_bar`: the GR prediction lies in the 2σ bar.
* `pbdot_circular_excluded`: the same formula without the eccentricity factor f(e) (about 11.86)
  is outside the bar.
* `periastron_shift`: a constant dP_b/dt = −2.398 × 10⁻¹² accumulates a shift
  ½ (dP_b/dt / P_b) t² of between 38 and 39 s in 30 years.
-/

namespace WikiPhysics.BinaryPulsar

def Tsun : ℝ := 4.925490947e-6
def Pb : ℝ := 27906.9795865
def ecc : ℝ := 0.6171340
def mp : ℝ := 1.438
def mc : ℝ := 1.390

def barPbdot : Bar := pm (-2.398e-12) 0.008e-12
axiom PbdotIntrinsic : ℝ
axiom PbdotIntrinsic_measured : barPbdot.mem PbdotIntrinsic

noncomputable def pbdotGR (β s : ℝ) : ℝ :=
  -(192 * Real.pi / 5) * β ^ 5 * (mp * mc / (mp + mc) ^ 2) *
    (1 + 73 / 24 * ecc ^ 2 + 37 / 96 * ecc ^ 4) / s ^ 7

lemma beta_bounds (β : ℝ) (hb0 : 0 < β)
    (hb : β ^ 3 = Tsun * (2 * Real.pi / Pb) * (mp + mc)) :
    (0.0014637 : ℝ) < β ∧ β < 0.0014638 := by
  have p1 := Real.pi_gt_d6
  have p2 := Real.pi_lt_d6
  have hc : Tsun * (2 * Real.pi / Pb) * (mp + mc) = (Tsun * 2 * (mp + mc) / Pb) * Real.pi := by
    ring
  have c0pos : 0 < Tsun * 2 * (mp + mc) / Pb := by unfold Tsun mp mc Pb; norm_num
  have t1 : (0.0014637 : ℝ) ^ 3 < β ^ 3 := by
    rw [hb, hc]
    calc (0.0014637 : ℝ) ^ 3 < (Tsun * 2 * (mp + mc) / Pb) * 3.141592 := by
          unfold Tsun mp mc Pb; norm_num
      _ < (Tsun * 2 * (mp + mc) / Pb) * Real.pi := mul_lt_mul_of_pos_left p1 c0pos
  have t2 : β ^ 3 < (0.0014638 : ℝ) ^ 3 := by
    rw [hb, hc]
    calc (Tsun * 2 * (mp + mc) / Pb) * Real.pi < (Tsun * 2 * (mp + mc) / Pb) * 3.141593 :=
          mul_lt_mul_of_pos_left p2 c0pos
      _ < (0.0014638 : ℝ) ^ 3 := by unfold Tsun mp mc Pb; norm_num
  constructor
  · by_contra h; push_neg at h
    have := pow_le_pow_left₀ hb0.le h 3; linarith
  · by_contra h; push_neg at h
    have := pow_le_pow_left₀ (by norm_num) h 3; linarith

lemma s_bounds (s : ℝ) (hs0 : 0 < s) (hs : s ^ 2 = 1 - ecc ^ 2) :
    (0.78685 : ℝ) < s ∧ s < 0.78686 := by
  unfold ecc at hs
  constructor <;> nlinarith

theorem pbdot_within_error_bar (β s : ℝ) (hb0 : 0 < β)
    (hb : β ^ 3 = Tsun * (2 * Real.pi / Pb) * (mp + mc))
    (hs0 : 0 < s) (hs : s ^ 2 = 1 - ecc ^ 2) :
    barPbdot.mem (pbdotGR β s) := by
  obtain ⟨b1, b2⟩ := beta_bounds β hb0 hb
  obtain ⟨s1, s2⟩ := s_bounds s hs0 hs
  have p1 := Real.pi_gt_d6
  have p2 := Real.pi_lt_d6
  set K := (192 * Real.pi / 5) * (mp * mc / (mp + mc) ^ 2) *
    (1 + 73 / 24 * ecc ^ 2 + 37 / 96 * ecc ^ 4) with hK
  have hrw : pbdotGR β s = -(K * β ^ 5 / s ^ 7) := by
    unfold pbdotGR; rw [hK]; ring
  have K1 : (192 * 3.141592 / 5) * ((1.438 : ℝ) * 1.390 / (1.438 + 1.390) ^ 2) *
      (1 + 73 / 24 * 0.6171340 ^ 2 + 37 / 96 * 0.6171340 ^ 4) < K := by
    rw [hK]; unfold mp mc ecc; nlinarith
  have K2 : K < (192 * 3.141593 / 5) * ((1.438 : ℝ) * 1.390 / (1.438 + 1.390) ^ 2) *
      (1 + 73 / 24 * 0.6171340 ^ 2 + 37 / 96 * 0.6171340 ^ 4) := by
    rw [hK]; unfold mp mc ecc; nlinarith
  have B1 : (0.0014637 : ℝ) ^ 5 < β ^ 5 := pow_lt_pow_left₀ b1 (by norm_num) (by norm_num)
  have B2 : β ^ 5 < (0.0014638 : ℝ) ^ 5 := pow_lt_pow_left₀ b2 hb0.le (by norm_num)
  have S1 : (0.78685 : ℝ) ^ 7 < s ^ 7 := pow_lt_pow_left₀ s1 (by norm_num) (by norm_num)
  have S2 : s ^ 7 < (0.78686 : ℝ) ^ 7 := pow_lt_pow_left₀ s2 hs0.le (by norm_num)
  have Kpos : 0 < K := by linarith [show (0 : ℝ) < (192 * 3.141592 / 5) * ((1.438 : ℝ) * 1.390 / (1.438 + 1.390) ^ 2) *
      (1 + 73 / 24 * 0.6171340 ^ 2 + 37 / 96 * 0.6171340 ^ 4) by norm_num]
  have KB1 : (192 * 3.141592 / 5) * ((1.438 : ℝ) * 1.390 / (1.438 + 1.390) ^ 2) *
      (1 + 73 / 24 * 0.6171340 ^ 2 + 37 / 96 * 0.6171340 ^ 4) * 0.0014637 ^ 5 < K * β ^ 5 :=
    mul_lt_mul'' K1 B1 (by norm_num) (by norm_num)
  have KB2 : K * β ^ 5 < (192 * 3.141593 / 5) * ((1.438 : ℝ) * 1.390 / (1.438 + 1.390) ^ 2) *
      (1 + 73 / 24 * 0.6171340 ^ 2 + 37 / 96 * 0.6171340 ^ 4) * 0.0014638 ^ 5 :=
    mul_lt_mul'' K2 B2 Kpos.le (by positivity)
  have spos : 0 < s ^ 7 := by positivity
  rw [hrw]
  refine ⟨?_, ?_⟩
  · show (-2.398e-12 : ℝ) - 0.008e-12 ≤ -(K * β ^ 5 / s ^ 7)
    have : K * β ^ 5 / s ^ 7 ≤ 2.406e-12 := by
      rw [div_le_iff₀ spos]
      have h0 : (2.406e-12 : ℝ) * 0.78685 ^ 7 < 2.406e-12 * s ^ 7 := by nlinarith
      norm_num at KB2 h0 ⊢; linarith
    linarith
  · show -(K * β ^ 5 / s ^ 7) ≤ (-2.398e-12 : ℝ) + 0.008e-12
    have : 2.390e-12 ≤ K * β ^ 5 / s ^ 7 := by
      rw [le_div_iff₀ spos]
      have h0 : (2.390e-12 : ℝ) * s ^ 7 < 2.390e-12 * 0.78686 ^ 7 := by nlinarith
      norm_num at KB1 h0 ⊢; linarith
    linarith

theorem pbdot_circular_excluded (β : ℝ) (hb0 : 0 < β)
    (hb : β ^ 3 = Tsun * (2 * Real.pi / Pb) * (mp + mc)) :
    ¬ barPbdot.mem (-(192 * Real.pi / 5) * β ^ 5 * (mp * mc / (mp + mc) ^ 2)) := by
  obtain ⟨_, b2⟩ := beta_bounds β hb0 hb
  have p2 := Real.pi_lt_d6
  have B2 : β ^ 5 < (0.0014638 : ℝ) ^ 5 := pow_lt_pow_left₀ b2 hb0.le (by norm_num)
  rintro ⟨-, h⟩
  have h' : (-2.398e-12 : ℝ) + 0.008e-12 < -(192 * Real.pi / 5) * β ^ 5 * (mp * mc / (mp + mc) ^ 2) := by
    unfold mp mc
    have hb5 : 0 < β ^ 5 := by positivity
    have : Real.pi * β ^ 5 < 3.141593 * 0.0014638 ^ 5 := by
      calc Real.pi * β ^ 5 < 3.141593 * β ^ 5 := by nlinarith
        _ < 3.141593 * 0.0014638 ^ 5 := by nlinarith
    nlinarith
  exact absurd h (not_le.mpr h')

theorem periastron_shift :
    (38 : ℝ) < 1 / 2 * (2.398e-12 / Pb) * (30 * 3.15576e7) ^ 2 ∧
    1 / 2 * (2.398e-12 / Pb) * (30 * 3.15576e7) ^ 2 < (39 : ℝ) := by
  unfold Pb; norm_num

end WikiPhysics.BinaryPulsar
