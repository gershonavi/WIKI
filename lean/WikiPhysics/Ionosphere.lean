import WikiPhysics.Basic

/-!
# Ionosphere — יונוספירה

* `tau_max`: τ e^{−τ} ≤ e^{−1}, so ion production peaks at optical depth 1; `chapman_peak`: at sec χ·e^{−y} = 1 the Chapman function
  is cos χ.
* `equilibrium`, `night_decay`: N = √(q/α) and N₀/(1 + αN₀t) solves N' = −αN²; numbers of the E layer.
* `critical_coefficient`: (e²/(4π²ε₀m_e)) lies in (8.97², 8.99²), so f_c = 8.98 √N Hz. The electron mass is the CODATA axiom
  `m_e_bar` of `Basic`; ε₀ is entered as 8.8541878e-12.
* `secant_law`: n = sin i₀ at the turning point gives f cos i₀ = f_p.
* `gps_*`: delay per TEC unit at L1 and L2, and the two-frequency combination removes the ionospheric term.

No further experimental axiom: layer heights and densities in the article are typical values, not measurements with a bar.
**Not checked:** the assumptions of the Chapman model, absorption in the D layer, ray tracing on a curved Earth.
-/

namespace WikiPhysics.Ionosphere

noncomputable section

theorem tau_max (t : ℝ) : t * Real.exp (-t) ≤ Real.exp (-1) := by
  have h := Real.add_one_le_exp (t - 1)
  have h2 : t ≤ Real.exp (t - 1) := by linarith
  calc t * Real.exp (-t) ≤ Real.exp (t - 1) * Real.exp (-t) := mul_le_mul_of_nonneg_right h2 (Real.exp_pos _).le
    _ = Real.exp (-1) := by rw [← Real.exp_add]; congr 1; ring

theorem chapman_peak (s y : ℝ) (hs : 0 < s) (h : s * Real.exp (-y) = 1) :
    Real.exp (1 - y - s * Real.exp (-y)) = 1 / s := by
  rw [h, show (1 : ℝ) - y - 1 = -y by ring]
  rw [eq_div_iff hs.ne']; linarith

theorem equilibrium : Real.sqrt (2000 / 2e-7) = 1e5 := by
  rw [show (2000 / 2e-7 : ℝ) = (1e5) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]

theorem night_decay (N0 a t : ℝ) (h : 1 + a * N0 * t ≠ 0) :
    HasDerivAt (fun s => N0 / (1 + a * N0 * s)) (-a * (N0 / (1 + a * N0 * t)) ^ 2) t := by
  have h1 : HasDerivAt (fun s : ℝ => 1 + a * N0 * s) (a * N0) t := by
    simpa using ((hasDerivAt_id t).const_mul (a * N0)).const_add 1
  have h2 := (hasDerivAt_const t N0).div h1 h
  convert h2 using 1
  first | (field_simp; ring) | field_simp

theorem night_numbers : (2e-7 : ℝ) * 1e5 * 50 = 1 ∧ (1e5 : ℝ) / (1 + 0.02 * 3600) < 1371 ∧ 1369 < (1e5 : ℝ) / (1 + 0.02 * 3600) := by
  refine ⟨?_, ?_, ?_⟩ <;> norm_num

def eps0 : ℝ := 8.8541878e-12

theorem critical_coefficient :
    (8.97 : ℝ) ^ 2 < e ^ 2 / (4 * Real.pi ^ 2 * eps0 * m_e) ∧ e ^ 2 / (4 * Real.pi ^ 2 * eps0 * m_e) < 8.99 ^ 2 := by
  obtain ⟨m1, m2⟩ := m_e_bar
  have hm := m_e_pos
  have p1 := Real.pi_gt_d4
  have p2 := Real.pi_lt_d4
  have q1 : (9.8690 : ℝ) < Real.pi ^ 2 := by nlinarith
  have q2 : Real.pi ^ 2 < (9.8697 : ℝ) := by nlinarith
  have hd : 0 < 4 * Real.pi ^ 2 * eps0 * m_e := by unfold eps0; positivity
  have l1 : 9.8690 * 9.1093837111e-31 ≤ Real.pi ^ 2 * m_e := by
    apply mul_le_mul q1.le m1 (by norm_num) (by positivity)
  have l2 : Real.pi ^ 2 * m_e ≤ 9.8697 * 9.1093837167e-31 := by
    apply mul_le_mul q2.le m2 hm.le (by norm_num)
  have ee : 4 * Real.pi ^ 2 * eps0 * m_e = 4 * eps0 * (Real.pi ^ 2 * m_e) := by ring
  have b1 : 4 * eps0 * (Real.pi ^ 2 * m_e) ≤ 4 * eps0 * (9.8697 * 9.1093837167e-31) :=
    mul_le_mul_of_nonneg_left l2 (by unfold eps0; norm_num)
  have b2 : 4 * eps0 * (9.8690 * 9.1093837111e-31) ≤ 4 * eps0 * (Real.pi ^ 2 * m_e) :=
    mul_le_mul_of_nonneg_left l1 (by unfold eps0; norm_num)
  constructor
  · rw [lt_div_iff₀ hd, ee]
    refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left b1 (by norm_num)) ?_
    unfold eps0 e; norm_num
  · rw [div_lt_iff₀ hd, ee]
    refine lt_of_lt_of_le ?_ (mul_le_mul_of_nonneg_left b2 (by norm_num))
    unfold eps0 e; norm_num

theorem secant_law (f fp i : ℝ) (hf : 0 < f) (hp : 0 ≤ fp) (hc : 0 ≤ Real.cos i)
    (h : 1 - fp ^ 2 / f ^ 2 = Real.sin i ^ 2) : f * Real.cos i = fp := by
  have h2 := Real.sin_sq_add_cos_sq i
  have h3 : Real.cos i ^ 2 = fp ^ 2 / f ^ 2 := by linarith
  have h4 : (f * Real.cos i) ^ 2 = fp ^ 2 := by
    rw [mul_pow, h3]; field_simp
  exact (pow_left_inj₀ (by positivity) hp two_ne_zero).mp h4

theorem gps_L1 : |40.3e16 / (1.57542e9) ^ 2 - (0.1624 : ℝ)| < 0.0001 := by
  rw [abs_lt]; constructor <;> norm_num

theorem gps_L2 : |40.3e16 / (1.2276e9) ^ 2 - (0.2674 : ℝ)| < 0.0001 := by
  rw [abs_lt]; constructor <;> norm_num

theorem two_frequency (L K f1 f2 : ℝ) (h1 : f1 ≠ 0) (h2 : f2 ≠ 0) (h : f1 ^ 2 - f2 ^ 2 ≠ 0) :
    (f1 ^ 2 * (L + K / f1 ^ 2) - f2 ^ 2 * (L + K / f2 ^ 2)) / (f1 ^ 2 - f2 ^ 2) = L := by
  have e1 : f1 ^ 2 * (L + K / f1 ^ 2) = f1 ^ 2 * L + K := by
    first | (field_simp; ring) | field_simp
  have e2 : f2 ^ 2 * (L + K / f2 ^ 2) = f2 ^ 2 * L + K := by
    first | (field_simp; ring) | field_simp
  rw [e1, e2, div_eq_iff h]; ring

end

end WikiPhysics.Ionosphere
