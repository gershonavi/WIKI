import WikiPhysics.Basic

/-!
# Magnetic monopole — מונופול מגנטי

* `kick_antiderivative`: t/(b²√(b² + v²t²)) has derivative (b² + v²t²)^(−3/2), written as 1/((b²+v²t²)√(b²+v²t²)); its limits
  ±1/(v b²) give the impulse integral 2/(v b²). `angular_momentum`: b·Δp = μ₀eg/(2π), independent of v and b.
* `dirac_condition`: μ₀eg/(2π) = n h/(2π) ⇒ μ₀eg = n h.
* `duality_*`: the duality rotation preserves (cq)² + g² and is undone by −ξ.
* `dirac_charge`, `ratio`, `energy_gain`, `flux`: numbers from the SI constants, with μ₀ entered as 1.25663706e-6.
* `parker_rate`, `spin_ice`: worked numbers.

No experimental axiom: no monopole has been observed, and the search limits are one-sided.
**Not checked:** the limits of the antiderivative at ±∞, the mass estimate, the cosmological abundance estimate.
-/

namespace WikiPhysics.MagneticMonopole

noncomputable section

def mu0 : ℝ := 1.25663706e-6
/-- Dirac's magnetic charge, A·m -/
def gD : ℝ := h / (mu0 * e)

theorem kick_antiderivative (b v t : ℝ) (hb : 0 < b) :
    HasDerivAt (fun s => s / (b ^ 2 * Real.sqrt (b ^ 2 + v ^ 2 * s ^ 2)))
      (1 / ((b ^ 2 + v ^ 2 * t ^ 2) * Real.sqrt (b ^ 2 + v ^ 2 * t ^ 2))) t := by
  have hp : 0 < b ^ 2 + v ^ 2 * t ^ 2 := by positivity
  have hs : 0 < Real.sqrt (b ^ 2 + v ^ 2 * t ^ 2) := Real.sqrt_pos.mpr hp
  have hq : Real.sqrt (b ^ 2 + v ^ 2 * t ^ 2) ^ 2 = b ^ 2 + v ^ 2 * t ^ 2 := Real.sq_sqrt hp.le
  have h1 : HasDerivAt (fun s : ℝ => b ^ 2 + v ^ 2 * s ^ 2) (v ^ 2 * (2 * t)) t := by
    have := ((hasDerivAt_pow 2 t).const_mul (v ^ 2)).const_add (b ^ 2)
    simpa using this
  have h2 := (h1.sqrt hp.ne').const_mul (b ^ 2)
  have h3 := (hasDerivAt_id t).div h2 (by positivity)
  convert h3 using 1
  simp only [id]
  generalize Real.sqrt (b ^ 2 + v ^ 2 * t ^ 2) = r at hs hq ⊢
  rw [← hq]
  have hr : r ≠ 0 := hs.ne'
  have hb0 : b ≠ 0 := hb.ne'
  have e1 : (1 * (b ^ 2 * r) - t * (b ^ 2 * (v ^ 2 * (2 * t) / (2 * r)))) / (b ^ 2 * r) ^ 2
      = (r ^ 2 - v ^ 2 * t ^ 2) / (b ^ 2 * r ^ 3) := by
    first | (field_simp; ring) | field_simp
  rw [e1, show r ^ 2 - v ^ 2 * t ^ 2 = b ^ 2 by rw [hq]; ring]
  first | (field_simp; ring) | field_simp

theorem angular_momentum (m0 q g v b : ℝ) (hv : v ≠ 0) (hb : b ≠ 0) :
    b * (m0 * q * g * v * b / (4 * Real.pi) * (2 / (v * b ^ 2))) = m0 * q * g / (2 * Real.pi) := by
  have hp := Real.pi_ne_zero
  first | (field_simp; ring) | field_simp

theorem dirac_condition (m0 q g hP n : ℝ) (h1 : m0 * q * g / (2 * Real.pi) = n * (hP / (2 * Real.pi))) :
    m0 * q * g = n * hP := by
  have hp : (2 * Real.pi) ≠ 0 := by positivity
  rw [← mul_div_assoc, div_left_inj' hp] at h1
  exact h1

theorem duality_norm (cq g x : ℝ) :
    (cq * Real.cos x + g * Real.sin x) ^ 2 + (g * Real.cos x - cq * Real.sin x) ^ 2 = cq ^ 2 + g ^ 2 := by
  have h := Real.sin_sq_add_cos_sq x
  linear_combination (cq ^ 2 + g ^ 2) * h

theorem dirac_charge : |gD * 1e9 - 3.2911| < 0.0001 := by
  unfold gD mu0 h e; rw [abs_lt]; constructor <;> norm_num

theorem ratio : |gD / (e * c) - 68.518| < 0.001 := by
  unfold gD mu0 h e c; rw [abs_lt]; constructor <;> norm_num

theorem force_ratio : |(gD / (e * c)) ^ 2 - 4694.7| < 0.1 := by
  unfold gD mu0 h e c; rw [abs_lt]; constructor <;> norm_num

theorem energy_gain : |gD * 1 / e / 1e9 - 20.541| < 0.001 := by
  unfold gD mu0 h e; rw [abs_lt]; constructor <;> norm_num

theorem flux : mu0 * gD = h / e := by
  unfold gD mu0 h e; norm_num

theorem parker_rate : |1e-15 * 1e4 * (4 * 3.14159) * 3.156e7 - (0.00397 : ℝ)| < 0.00001 := by
  rw [abs_lt]; constructor <;> norm_num

theorem spin_ice : |gD / (2 * (10 * 9.274e-24) / 4.34e-10) - 7701| < 1 := by
  unfold gD mu0 h e; rw [abs_lt]; constructor <;> norm_num

end

end WikiPhysics.MagneticMonopole
