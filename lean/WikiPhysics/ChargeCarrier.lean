import WikiPhysics.Basic

/-!
# Charge carrier — נושא מטען

* `hall_voltage`: from q E = q v B, I = n q v w t and V = E w follows V = I B/(n q t).
* `einstein_relation`: if drift and diffusion balance in a Boltzmann profile, D = μ kT/q.
* `copper_drift`, `faraday_copper`, `diffusion_length`: worked numbers.

**Experimental axioms**: the Hall coefficients (absolute values) of sodium, 2.35 ± 0.05, and of aluminium, 1.02 ± 0.03, in units of 1e−10 m³/C, from
low-temperature helicon-wave measurements quoted in textbooks (C. Kittel); the bars are OURS.
`sodium_within_error_bar`: one electron per atom (bcc, a = 4.225 Å) falls in the bar.
`aluminium_within_error_bar`: one HOLE per atom (fcc, a = 4.032 Å) falls in the bar; `aluminium_three_electrons_excluded`: three free electrons per atom do not.

**Not checked:** the sign of the aluminium coefficient (it is stated in the text), mobilities, plasma densities.
-/

namespace WikiPhysics.ChargeCarrier

noncomputable section

theorem hall_voltage (q n v B w t E I V : ℝ) (hq : q ≠ 0) (hn : n ≠ 0) (ht : t ≠ 0) (force : q * E = q * v * B)
    (hI : I = n * q * v * w * t) (hV : V = E * w) : V = I * B / (n * q * t) := by
  have hE : E = v * B := by
    have : q * (E - v * B) = 0 := by linear_combination force
    rcases mul_eq_zero.mp this with h | h
    · exact absurd h hq
    · linarith
  rw [eq_div_iff (mul_ne_zero (mul_ne_zero hn hq) ht), hV, hE, hI]; ring

/-- n μ E = D n′ with n′ = (qE/kT) n -/
theorem einstein_relation (n μ E D q kT : ℝ) (hn : n ≠ 0) (hE : E ≠ 0) (hq : q ≠ 0) (hk : kT ≠ 0)
    (h : n * μ * E = D * (q * E / kT * n)) : D = μ * kT / q := by
  rw [eq_div_iff hq]
  have h2 : D * (q * E / kT * n) * kT = D * q * (E * n) := by
    first | (field_simp; done) | (field_simp; ring1)
  have h3 : E * n * (D * q - μ * kT) = 0 := by linear_combination -h2 - kT * h
  rcases mul_eq_zero.mp h3 with h4 | h4
  · exact absurd h4 (mul_ne_zero hE hn)
  · linarith

theorem copper_drift : |1 / (8.491e28 * e * 1e-6) * 1000 - (0.0735 : ℝ)| < 0.0001 := by
  unfold e; rw [abs_lt]; constructor <;> norm_num

theorem faraday_copper : |3600 / (2 * (e * NA)) * 63.546 - (1.1855 : ℝ)| < 0.0001 := by
  unfold e NA; rw [abs_lt]; constructor <;> norm_num

theorem diffusion_length : (0.0175 : ℝ) ^ 2 < 1200 * 0.02585 * 1e-5 ∧ (1200 * 0.02585 * 1e-5 : ℝ) < 0.0177 ^ 2 := by
  constructor <;> norm_num

axiom RH_Na : ℝ
/-- units of 1e−10 m³/C, absolute value; our bar -/
axiom RH_Na_bar : (pm 2.35 0.05).mem RH_Na
axiom RH_Al : ℝ
/-- units of 1e−10 m³/C, absolute value; our bar -/
axiom RH_Al_bar : (pm 1.02 0.03).mem RH_Al

/-- 1/(n e) for `k` carriers per cubic cell of side `a` ångström, in units of 1e−10 m³/C -/
def hallCoeff (k a : ℝ) : ℝ := (a * 1e-10) ^ 3 / (k * e) * 1e10

theorem sodium_within_error_bar : (pm 2.35 0.05).mem (hallCoeff 2 4.225) := by
  unfold hallCoeff e; constructor <;> norm_num [pm]

theorem aluminium_within_error_bar : (pm 1.02 0.03).mem (hallCoeff 4 4.032) := by
  unfold hallCoeff e; constructor <;> norm_num [pm]

theorem aluminium_three_electrons_excluded : hallCoeff 12 4.032 < RH_Al := by
  obtain ⟨a, _⟩ := RH_Al_bar
  have h1 : hallCoeff 12 4.032 < (1.02 - 0.03 : ℝ) := by unfold hallCoeff e; norm_num
  exact lt_of_lt_of_le h1 a

end

end WikiPhysics.ChargeCarrier
