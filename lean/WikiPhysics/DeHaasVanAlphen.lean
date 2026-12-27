import WikiPhysics.Basic

/-!
# De Haas–van Alphen effect — אפקט דה האס–ון אלפן

Checks of the derivations and worked numbers in the article.

* `tube_area`: with `ħ²k²/2m = ħ(eB/m)(n + ½)` the Landau-tube area is `πk² = (2πeB/ħ)(n + ½)`;
* `period_independent_of_n`: if `1/B_n = (2πe/(ħS))(n + ½)` then `1/B_n − 1/B_{n−1} = 2πe/(ħS)`;
* `period_free_electron`: `(2πe/ħ)·ħ²/(2πmE_F) = eħ/(mE_F)`;
* `frequency_sphere`: `ħ·πk²/(2πe) = ħk²/(2e)` (π cancels);
* `real_space_area`: an orbit of radius ħk/(eB) has area `(ħ/(eB))²·πk²`;
* `onsager`: `eB·(ħ/(eB))²·S = 2πħ(n + γ)` gives `S = (2πeB/ħ)(n + γ)`;
* copper, free electrons (n = 8.47e28 m⁻³, quoted from memory): `kF_bounds` (any k > 0 with k³ = 3π²n is in
  (1.358, 1.359)·10¹⁰ m⁻¹), `F_copper` (ħk²/2e ∈ (6.06, 6.08)·10⁴ T for k in that range),
  `field_spacing` (B²/F at 10 T ∈ (1.64, 1.66) mT), `EF_copper` (≈ 7.03 eV);
* `cyclotron_10T`: ħeB/m_e at 10 T ∈ (1.157, 1.159) meV and ∈ (13.4, 13.5) K;
* `LK_coefficient`: 2π²k_B m_e/(ħe) ∈ (14.68, 14.70) K⁻¹ T; `X_values`: 14.69·1/10 and 14.69·4.2/10;
* `RT_lt_one`: X/sinh X < 1 for X > 0 (thermal damping always reduces the amplitude);
* `dingle_1ps`: ħ/(2πk_Bτ) at τ = 1 ps ∈ (1.21, 1.22) K; `dingle_exponent`: 14.69·1.22/10 = 1.79218.

ħ is the SI value h/2π rounded to 1.054571817e-34 J·s and m_e = 9.1093837015e-31 kg (quoted from memory).

**No experimental axiom.** The article quotes no measured dHvA frequency or mass with a published uncertainty;
the numbers are free-electron estimates and unit conversions.
-/

namespace WikiPhysics.DeHaasVanAlphen

open Real

noncomputable section

def hbar : ℝ := 1.054571817e-34
def me : ℝ := 9.1093837015e-31

theorem tube_area (hb e B m k n : ℝ) (hb0 : hb ≠ 0) (hm : m ≠ 0)
    (h : hb ^ 2 * k ^ 2 / (2 * m) = hb * (e * B / m) * (n + 1 / 2)) :
    π * k ^ 2 = 2 * π * e * B / hb * (n + 1 / 2) := by
  have hk : k ^ 2 = hb ^ 2 * k ^ 2 / (2 * m) * (2 * m) / hb ^ 2 := by
    first | (field_simp; ring) | field_simp
  rw [hk, h]
  first | (field_simp; ring) | field_simp

theorem period_independent_of_n (e hb S n : ℝ) :
    2 * π * e / (hb * S) * (n + 1 / 2) - 2 * π * e / (hb * S) * ((n - 1) + 1 / 2) = 2 * π * e / (hb * S) := by
  ring

theorem period_free_electron (e hb m EF : ℝ) (hb0 : hb ≠ 0) (hm : m ≠ 0) (hE : EF ≠ 0) :
    2 * π * e / hb * (hb ^ 2 / (2 * π * m * EF)) = e * hb / (m * EF) := by
  have := Real.pi_pos.ne'
  first | (field_simp; ring) | field_simp

theorem frequency_sphere (hb k e : ℝ) (he : e ≠ 0) : hb * (π * k ^ 2) / (2 * π * e) = hb * k ^ 2 / (2 * e) := by
  have := Real.pi_pos.ne'
  first | (field_simp; ring) | field_simp

theorem real_space_area (hb k e B : ℝ) : π * (hb * k / (e * B)) ^ 2 = (hb / (e * B)) ^ 2 * (π * k ^ 2) := by
  ring

theorem onsager (e B hb S n γ : ℝ) (he : e ≠ 0) (hB : B ≠ 0) (hb0 : hb ≠ 0)
    (h : e * B * ((hb / (e * B)) ^ 2 * S) = 2 * π * hb * (n + γ)) :
    S = 2 * π * e * B / hb * (n + γ) := by
  have e1 : e * B * ((hb / (e * B)) ^ 2 * S) = hb ^ 2 * S / (e * B) := by
    first | (field_simp; ring) | field_simp
  rw [e1] at h
  have e2 : S = (hb ^ 2 * S / (e * B)) * (e * B) / hb ^ 2 := by
    first | (field_simp; ring) | field_simp
  rw [e2, h]
  first | (field_simp; ring) | field_simp

/-! ## Copper, free-electron model -/

def ncu : ℝ := 8.47e28

theorem kF_bounds (k : ℝ) (hk : 0 < k) (h : k ^ 3 = 3 * π ^ 2 * ncu) : 1.358e10 < k ∧ k < 1.359e10 := by
  have p1 := Real.pi_gt_d4; have p2 := Real.pi_lt_d4
  have q1 : 9.869 < π ^ 2 := by nlinarith
  have q2 : π ^ 2 < 9.8697 := by nlinarith
  unfold ncu at h
  constructor
  · by_contra hc
    push_neg at hc
    have := pow_le_pow_left₀ hk.le hc 3
    rw [h] at this
    nlinarith
  · by_contra hc
    push_neg at hc
    have := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1.359e10) hc 3
    rw [h] at this
    nlinarith

theorem F_copper (k : ℝ) (h1 : 1.358e10 < k) (h2 : k < 1.359e10) :
    6.06e4 < hbar * k ^ 2 / (2 * e) ∧ hbar * k ^ 2 / (2 * e) < 6.08e4 := by
  have he : (0 : ℝ) < 2 * e := by norm_num [WikiPhysics.e]
  have hk2a : (1.358e10 : ℝ) ^ 2 < k ^ 2 := by nlinarith
  have hk2b : k ^ 2 < (1.359e10 : ℝ) ^ 2 := by nlinarith
  constructor
  · rw [lt_div_iff₀ he]; unfold hbar WikiPhysics.e; nlinarith
  · rw [div_lt_iff₀ he]; unfold hbar WikiPhysics.e; nlinarith

theorem field_spacing : 1.64e-3 < (10 : ℝ) ^ 2 / 6.07e4 ∧ (10 : ℝ) ^ 2 / 6.07e4 < 1.66e-3 := by
  constructor <;> norm_num

/-- E_F = ħ²k²/(2m_e) at k = 1.3586e10 m⁻¹, in eV: between 7.02 and 7.04. -/
theorem EF_copper :
    7.02 * e * (2 * me) < hbar ^ 2 * (1.3586e10 : ℝ) ^ 2 ∧ hbar ^ 2 * (1.3586e10 : ℝ) ^ 2 < 7.04 * e * (2 * me) := by
  unfold hbar me; constructor <;> norm_num [WikiPhysics.e]

/-! ## Landau levels, Lifshitz–Kosevich factors -/

/-- ħω_c = ħeB/m_e at 10 T: in (1.157, 1.159) meV, and ħω_c/k_B in (13.4, 13.5) K. -/
theorem cyclotron_10T :
    1.157e-3 * e * me < hbar * e * 10 ∧ hbar * e * 10 < 1.159e-3 * e * me ∧
    13.4 * kB * me < hbar * e * 10 ∧ hbar * e * 10 < 13.5 * kB * me := by
  unfold hbar me; refine ⟨?_, ?_, ?_, ?_⟩ <;> norm_num [WikiPhysics.e, kB]

theorem LK_coefficient :
    14.68 * (hbar * e) < 2 * π ^ 2 * kB * me ∧ 2 * π ^ 2 * kB * me < 14.70 * (hbar * e) := by
  have p1 := Real.pi_gt_d4; have p2 := Real.pi_lt_d4
  have q1 : 9.869 < π ^ 2 := by nlinarith
  have q2 : π ^ 2 < 9.8697 := by nlinarith
  unfold hbar me
  constructor <;> norm_num [WikiPhysics.e, kB] <;> nlinarith

theorem X_values : (14.69 : ℝ) * 1 * 1 / 10 = 1.469 ∧ (14.69 : ℝ) * 1 * 4.2 / 10 = 6.1698 := by
  constructor <;> norm_num

theorem RT_lt_one (X : ℝ) (hX : 0 < X) : X / Real.sinh X < 1 := by
  have h : X < Real.sinh X := Real.self_lt_sinh_iff.mpr hX
  have hs : 0 < Real.sinh X := by linarith
  rw [div_lt_one hs]
  exact h

/-- Dingle temperature ħ/(2πk_Bτ) for τ = 1 ps lies in (1.21, 1.22) K. -/
theorem dingle_1ps :
    1.21 * (2 * π * kB * 1e-12) < hbar ∧ hbar < 1.22 * (2 * π * kB * 1e-12) := by
  have p1 := Real.pi_gt_d4; have p2 := Real.pi_lt_d4
  unfold hbar
  constructor <;> norm_num [kB] <;> nlinarith

theorem dingle_exponent : (14.69 : ℝ) * 1.22 / 10 = 1.79218 := by norm_num

end

end WikiPhysics.DeHaasVanAlphen
