import WikiPhysics.Basic

/-!
# The Bragg peak (שיא בראג)

* `kick`: momentum `2K/(b v)` gives the energy `2K²/(m b² v²)` (K = k e²); `half_speed`: four times more at half the speed;
* `slowing`: `T(s) = √(2 C s)`, s the distance left, satisfies `dT/ds = C/T`;
* `last_tenth`: `T/T₀ = √0.1` lies between 0.316 and 0.317;
* `abel_substitution`: with `R = x + L sin²u` the product `(x + L − R)(R − x)` equals `(L sin u cos u)²` and `dR/du = 2 L sin u cos u`,
  so the integrand of the spread-out peak is the constant 2.

Data (axiom): `R100`, the range of a 100 MeV proton in water, 7.718 cm (NISTIR 5226, a calculated table); the bar of 2 % is **ours**
(the fit error quoted for the Bragg–Kleeman rule). The power 100^1.77 is handled through the bound on its 100th power.
`bragg_kleeman_within_error_bar`: `0.0022·100^1.77` lies in the bar;
`square_law_outside_error_bar`: the pure square law scaled from 200 MeV (25.96 cm) gives 6.49 cm, below the bar.

Not checked: Bethe's logarithm, straggling, nuclear reactions.
-/

namespace WikiPhysics.BraggPeak

noncomputable section

open Real

theorem kick (K b v m : ℝ) (hb : b ≠ 0) (hv : v ≠ 0) (hm : m ≠ 0) :
    (2 * K / (b * v)) ^ 2 / (2 * m) = 2 * K ^ 2 / (m * b ^ 2 * v ^ 2) := by
  field_simp
  try ring

theorem half_speed (A v : ℝ) (hv : v ≠ 0) : A / (v / 2) ^ 2 = 4 * (A / v ^ 2) := by
  field_simp
  try ring

theorem slowing (C s : ℝ) (hC : 0 < C) (hs : 0 < s) :
    HasDerivAt (fun s => √(2 * C * s)) (C / √(2 * C * s)) s := by
  have p : 2 * C * s ≠ 0 := by positivity
  have h1 : HasDerivAt (fun s : ℝ => 2 * C * s) (2 * C) s := by
    simpa using (hasDerivAt_id s).const_mul (2 * C)
  have h2 := h1.sqrt p
  convert h2 using 1
  rw [mul_div_mul_left _ _ (by norm_num : (2 : ℝ) ≠ 0)]

theorem last_tenth : (0.316 : ℝ) < √0.1 ∧ √0.1 < (0.317 : ℝ) := by
  constructor
  · rw [Real.lt_sqrt (by norm_num)]; norm_num
  · rw [Real.sqrt_lt' (by norm_num)]; norm_num

theorem last_quarter : √(0.25 : ℝ) = 0.5 := by
  rw [show (0.25 : ℝ) = 0.5 ^ 2 by norm_num]
  exact Real.sqrt_sq (by norm_num)

theorem abel_substitution (x L u : ℝ) :
    ((x + L) - (x + L * sin u ^ 2)) * ((x + L * sin u ^ 2) - x) = (L * (sin u * cos u)) ^ 2 := by
  have h : cos u ^ 2 = 1 - sin u ^ 2 := by
    have := sin_sq_add_cos_sq u
    linarith
  calc ((x + L) - (x + L * sin u ^ 2)) * ((x + L * sin u ^ 2) - x) = L ^ 2 * sin u ^ 2 * (1 - sin u ^ 2) := by ring
    _ = L ^ 2 * sin u ^ 2 * cos u ^ 2 := by rw [h]
    _ = (L * (sin u * cos u)) ^ 2 := by ring

axiom R100 : ℝ
axiom R100_bar : (pm 7.718 0.154).mem R100

/-- 100^1.77 = 10^3.54 -/
lemma power_bounds : (3440 : ℝ) < (10 : ℝ) ^ (3.54 : ℝ) ∧ (10 : ℝ) ^ (3.54 : ℝ) < 3480 := by
  have p : (0 : ℝ) < (10 : ℝ) ^ (3.54 : ℝ) := Real.rpow_pos_of_pos (by norm_num) _
  have e : ((10 : ℝ) ^ (3.54 : ℝ)) ^ 50 = 10 ^ 177 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num), ← Real.rpow_natCast]
    norm_num
  constructor
  · by_contra hc
    push_neg at hc
    have : ((10 : ℝ) ^ (3.54 : ℝ)) ^ 50 ≤ 3440 ^ 50 := by gcongr
    rw [e] at this
    norm_num at this
  · by_contra hc
    push_neg at hc
    have : (3480 : ℝ) ^ 50 ≤ ((10 : ℝ) ^ (3.54 : ℝ)) ^ 50 := by gcongr
    rw [e] at this
    norm_num at this

theorem bragg_kleeman_within_error_bar : (pm 7.718 0.154).mem (0.0022 * (10 : ℝ) ^ (3.54 : ℝ)) := by
  obtain ⟨a, b⟩ := power_bounds
  constructor
  · show (7.718 : ℝ) - 0.154 ≤ _
    linarith
  · show _ ≤ (7.718 : ℝ) + 0.154
    linarith

theorem square_law_outside_error_bar : 25.96 * (100 / 200) ^ 2 < R100 := by
  have h : (7.718 : ℝ) - 0.154 ≤ R100 := R100_bar.1
  norm_num at h ⊢
  linarith

end

end WikiPhysics.BraggPeak
