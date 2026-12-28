import WikiPhysics.Basic

/-!
# The Kronig–Penney model (מודל קרוניג–פני)

* `well_det`, `barrier_det`: the transfer matrices of a well and of a barrier have determinant 1;
* `band_trace`: the trace of their product is `2 [cos ka cosh qb + ½ (q/k − k/q) sin ka sinh qb]`;
* `edge_factor`: at `cos Kd = 1` the band equation factors into a symmetric and an antisymmetric condition.

Data (axiom): `onset`, the energy at which electrons begin to pass a GaAs/AlGaAs superlattice (6.5 nm wells, 2.5 nm barriers),
about 45 meV (Gornik, Rauch, Strasser 1998). The source gives no error; the bar ± 5 meV is **ours**.
`band_edge_within_error_bar`: with the mass 0.067 mₑ and a barrier of 0.25 eV the edge condition
`k sin(ka/2) cosh(qb/2) = q cos(ka/2) sinh(qb/2)` has a root inside that bar.

Not checked: Bloch's theorem, the tables of bands, the weak and strong limits, the calculation with two masses.
Units: eV and nm, `ħ²/2mₑ = 0.0381`.
-/

namespace WikiPhysics.KronigPenneyModel

noncomputable section

open Real

theorem well_det (k s c : ℝ) (hk : k ≠ 0) (h : s ^ 2 + c ^ 2 = 1) : c * c - s / k * (-(k * s)) = 1 := by
  have e : c * c - s / k * (-(k * s)) = c ^ 2 + s ^ 2 * (k / k) := by ring
  rw [e, div_self hk]; linarith

theorem barrier_det (q S C : ℝ) (hq : q ≠ 0) (h : C ^ 2 - S ^ 2 = 1) : C * C - S / q * (q * S) = 1 := by
  have e : C * C - S / q * (q * S) = C ^ 2 - S ^ 2 * (q / q) := by ring
  rw [e, div_self hq]; linarith

theorem band_trace (k q s c S C : ℝ) :
    (C * c + S / q * (-(k * s))) + (q * S * (s / k) + C * c)
      = 2 * (c * C + 1 / 2 * (q / k - k / q) * (s * S)) := by ring

/-- `s, c` and `S, C` are the functions of the half angles; the identity is multiplied by `k q`. -/
theorem edge_factor (k q s c S C : ℝ) (hc : c ^ 2 = 1 - s ^ 2) (hC : C ^ 2 = 1 + S ^ 2) :
    k * q * ((1 - 2 * s ^ 2) * (1 + 2 * S ^ 2) - 1) + (q ^ 2 - k ^ 2) * (2 * s * c * S * C)
      = -2 * ((k * s * C - q * c * S) * (k * c * S + q * s * C)) := by
  linear_combination (2 * k * q * s ^ 2) * hC - (2 * k * q * S ^ 2) * hc

/-! ## The superlattice -/

def kw (E : ℝ) : ℝ := √(0.067 * E / 0.0381)
def qb (E : ℝ) : ℝ := √(0.067 * (0.25 - E) / 0.0381)

/-- the symmetric band-edge condition, `a/2 = 3.25 nm`, `b/2 = 1.25 nm` -/
def G (E : ℝ) : ℝ :=
  kw E * sin (3.25 * kw E) * cosh (1.25 * qb E) - qb E * cos (3.25 * kw E) * sinh (1.25 * qb E)

lemma G_cont : Continuous G := by
  unfold G kw qb
  fun_prop

lemma sinh_low (y : ℝ) (h : (4.41 : ℝ) ≤ exp y * exp y) : 0.63 * cosh y ≤ sinh y := by
  have u := exp_pos y
  have p : exp y * exp (-y) = 1 := by rw [← exp_add]; simp
  rw [cosh_eq, sinh_eq]
  by_contra hc
  push_neg at hc
  have h1 : 0.37 * exp y < 1.63 * exp (-y) := by linarith
  have h2 := mul_lt_mul_of_pos_right h1 u
  nlinarith

lemma sinh_high (y : ℝ) (h : exp y * exp y ≤ (4.5 : ℝ)) : sinh y ≤ 0.64 * cosh y := by
  have u := exp_pos y
  have p : exp y * exp (-y) = 1 := by rw [← exp_add]; simp
  rw [cosh_eq, sinh_eq]
  by_contra hc
  push_neg at hc
  have h1 : 1.64 * exp (-y) < 0.36 * exp y := by linarith
  have h2 := mul_lt_mul_of_pos_right h1 u
  nlinarith

lemma trig (x : ℝ) (h0 : 0 < x) (h1 : x ≤ 1) :
    1 - x ^ 2 / 2 - x ^ 4 * (5 / 96) ≤ cos x ∧ cos x ≤ 1 - x ^ 2 / 2 + x ^ 4 * (5 / 96) ∧
    x - x ^ 3 / 6 - x ^ 4 * (5 / 96) ≤ sin x ∧ sin x ≤ x - x ^ 3 / 6 + x ^ 4 * (5 / 96) := by
  have hx : |x| ≤ 1 := by rw [abs_of_pos h0]; exact h1
  have a := abs_le.mp (Real.cos_bound hx)
  have b := abs_le.mp (Real.sin_bound hx)
  rw [abs_of_pos h0] at a b
  refine ⟨?_, ?_, ?_, ?_⟩
  · linarith [a.1]
  · linarith [a.2]
  · linarith [b.1]
  · linarith [b.2]

lemma sqrt_between (v lo hi : ℝ) (h0 : 0 ≤ lo) (h1 : lo ^ 2 < v) (h2 : v < hi ^ 2) (h3 : 0 < hi) :
    lo < √v ∧ √v < hi :=
  ⟨(Real.lt_sqrt h0).mpr h1, (Real.sqrt_lt' h3).mpr h2⟩

lemma k40 : (0.2652 : ℝ) < kw 0.040 ∧ kw 0.040 < (0.2653 : ℝ) := by
  unfold kw; apply sqrt_between <;> norm_num
lemma q40 : (0.6076 : ℝ) < qb 0.040 ∧ qb 0.040 < (0.6078 : ℝ) := by
  unfold qb; apply sqrt_between <;> norm_num
lemma k50 : (0.2965 : ℝ) < kw 0.050 ∧ kw 0.050 < (0.2966 : ℝ) := by
  unfold kw; apply sqrt_between <;> norm_num
lemma q50 : (0.5930 : ℝ) < qb 0.050 ∧ qb 0.050 < (0.5931 : ℝ) := by
  unfold qb; apply sqrt_between <;> norm_num

set_option maxHeartbeats 1000000 in
lemma G40 : G 0.040 ≤ 0 := by
  obtain ⟨k1, k2⟩ := k40
  obtain ⟨q1, q2⟩ := q40
  unfold G
  set k := kw 0.040 with hk
  set q := qb 0.040 with hq
  have x1 : (0.8619 : ℝ) < 3.25 * k := by linarith
  have x2 : 3.25 * k < (0.8623 : ℝ) := by linarith
  have x0 : (0 : ℝ) < 3.25 * k := by linarith
  obtain ⟨c1, -, -, s2⟩ := trig (3.25 * k) x0 (by linarith)
  have p2 : (3.25 * k) ^ 2 ≤ (0.8623 : ℝ) ^ 2 := by gcongr
  have p4 : (3.25 * k) ^ 4 ≤ (0.8623 : ℝ) ^ 4 := by gcongr
  have p3 : (0.8619 : ℝ) ^ 3 ≤ (3.25 * k) ^ 3 := by gcongr
  have hc : (0.599 : ℝ) ≤ cos (3.25 * k) := by norm_num at p2 p4; linarith
  have hs : sin (3.25 * k) ≤ (0.785 : ℝ) := by norm_num at p3 p4; linarith
  have e1 : (4.41 : ℝ) ≤ exp (1.25 * q) * exp (1.25 * q) := by
    rw [← exp_add]
    have m : exp (1 + 0.519) ≤ exp (1.25 * q + 1.25 * q) := exp_le_exp.mpr (by linarith)
    have n : 1 + 0.519 + (0.519 : ℝ) ^ 2 / 2 ≤ exp 0.519 := Real.quadratic_le_exp_of_nonneg (by norm_num)
    have o := Real.exp_one_gt_d9
    rw [exp_add] at m
    norm_num at n
    nlinarith
  have hS := sinh_low _ e1
  have hC := Real.cosh_pos (1.25 * q)
  have L : k * sin (3.25 * k) ≤ 0.2653 * 0.785 := by
    apply mul_le_mul k2.le hs _ (by norm_num)
    exact (Real.sin_pos_of_pos_of_lt_pi x0 (by linarith [Real.pi_gt_three])).le
  have M : 0.6076 * 0.599 ≤ q * cos (3.25 * k) := by
    apply mul_le_mul q1.le hc (by norm_num) (by linarith)
  have L2 := mul_le_mul_of_nonneg_right L hC.le
  have M1 : (0 : ℝ) ≤ q * cos (3.25 * k) := le_trans (by norm_num) M
  have M2 := mul_le_mul_of_nonneg_left hS M1
  have M3 := mul_le_mul_of_nonneg_right M hC.le
  norm_num at L2 M3
  nlinarith

lemma exp_hi (y : ℝ) (hy : y ≤ 0.75) : exp y * exp y ≤ (4.5 : ℝ) := by
  rw [← exp_add]
  have m : exp (y + y) ≤ exp 1.5 := exp_le_exp.mpr (by linarith)
  have sq : exp (1.5 : ℝ) * exp 1.5 = exp 1 * exp 1 * exp 1 := by
    rw [← exp_add, ← exp_add, ← exp_add]; norm_num
  have o := Real.exp_one_lt_d9
  have o0 := Real.exp_pos 1
  have b1 : exp 1 * exp 1 ≤ (7.3891 : ℝ) := by nlinarith
  have b2 : exp 1 * exp 1 * exp 1 ≤ 7.3891 * (2.7182818286 : ℝ) :=
    mul_le_mul b1 o.le o0.le (by norm_num)
  have r : exp (1.5 : ℝ) ≤ 4.5 := by
    by_contra hc
    push_neg at hc
    nlinarith
  linarith

set_option maxHeartbeats 1000000 in
lemma G50 : 0 ≤ G 0.050 := by
  obtain ⟨k1, k2⟩ := k50
  obtain ⟨q1, q2⟩ := q50
  unfold G
  set k := kw 0.050 with hk
  set q := qb 0.050 with hq
  have x1 : (0.9636 : ℝ) < 3.25 * k := by linarith
  have x2 : 3.25 * k < (0.964 : ℝ) := by linarith
  have x0 : (0 : ℝ) < 3.25 * k := by linarith
  obtain ⟨c1, c2, s1, -⟩ := trig (3.25 * k) x0 (by linarith)
  have p2 : (0.9636 : ℝ) ^ 2 ≤ (3.25 * k) ^ 2 := by gcongr
  have p4 : (3.25 * k) ^ 4 ≤ (0.964 : ℝ) ^ 4 := by gcongr
  have p3 : (3.25 * k) ^ 3 ≤ (0.964 : ℝ) ^ 3 := by gcongr
  have p5 : (3.25 * k) ^ 2 ≤ (0.964 : ℝ) ^ 2 := by gcongr
  have hc : cos (3.25 * k) ≤ (0.582 : ℝ) := by norm_num at p2 p4; linarith
  have hc0 : (0 : ℝ) ≤ cos (3.25 * k) := by norm_num at p5 p4; linarith
  have hs : (0.769 : ℝ) ≤ sin (3.25 * k) := by norm_num at p3 p4; linarith
  have e1 : exp (1.25 * q) * exp (1.25 * q) ≤ (4.5 : ℝ) := exp_hi _ (by linarith)
  have hS := sinh_high _ e1
  have hC := Real.cosh_pos (1.25 * q)
  have L : 0.2965 * 0.769 ≤ k * sin (3.25 * k) := mul_le_mul k1.le hs (by norm_num) (by linarith)
  have M : q * cos (3.25 * k) ≤ 0.5931 * 0.582 := mul_le_mul q2.le hc hc0 (by norm_num)
  have M1 : (0 : ℝ) ≤ q * cos (3.25 * k) := mul_nonneg (by linarith) hc0
  have L2 := mul_le_mul_of_nonneg_right L hC.le
  have M2 := mul_le_mul_of_nonneg_left hS M1
  have M3 := mul_le_mul_of_nonneg_right M hC.le
  norm_num at L2 M3
  nlinarith

axiom onset : ℝ
axiom onset_bar : (pm 0.045 0.005).mem onset

theorem band_edge_within_error_bar : ∃ E : ℝ, (pm 0.045 0.005).mem E ∧ G E = 0 := by
  have m : (0 : ℝ) ∈ Set.Icc (G 0.040) (G 0.050) := ⟨G40, G50⟩
  obtain ⟨E, hE, e⟩ := intermediate_value_Icc (by norm_num : (0.040 : ℝ) ≤ 0.050) G_cont.continuousOn m
  refine ⟨E, ⟨?_, ?_⟩, e⟩
  · show (0.045 : ℝ) - 0.005 ≤ E
    have := hE.1
    norm_num at this ⊢
    linarith
  · show E ≤ (0.045 : ℝ) + 0.005
    have := hE.2
    norm_num at this ⊢
    linarith

end

end WikiPhysics.KronigPenneyModel
