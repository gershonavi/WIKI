import WikiPhysics.Basic

/-!
# Big Bounce — the effective Friedmann equation of loop quantum cosmology

H² = (8πG/3) ρ (1 − ρ/ρ_c). For a massless scalar field (ρ ∝ a⁻⁶) the exact solution is
a(t) = a_B (1 + 24πGρ_c t²)^{1/6}.

* Experimental axiom: Newton's constant G = 6.67430(15) × 10⁻¹¹ m³ kg⁻¹ s⁻² (CODATA 2018 bar);
  h and c are exact. There is no measurement of a bounce: everything below is either algebra of the
  model or propagation of G into the Planck density.
* `density_bounded`: if H² = k ρ (1 − ρ/ρ_c) ≥ 0 with k, ρ, ρ_c > 0, then ρ ≤ ρ_c. The density can
  never exceed ρ_c, and H = 0 exactly at ρ = ρ_c: the bounce.
* `hubble_max`: ρ(1 − ρ/ρ_c) ≤ ρ_c/4, with the maximum at ρ = ρ_c/2.
* `exact_solution`: with x = a⁶ = x_B(1 + K t²), K = 24πGρ_c, the equation
  ẋ² = 96πGρ_c x_B (x − x_B) holds (ẋ = 2x_B K t).
* `critical_fraction`: with the Barbero–Immirzi parameter γ = 0.2375, ρ_c/ρ_Pl = √3/(32π²γ³) lies
  between 0.409 and 0.410.
* `planck_density`: ρ_Pl = c⁵/(ħG²) = 2πc⁵/(hG²) lies between 5.154 × 10⁹⁶ and 5.156 × 10⁹⁶ kg/m³ for
  every G in the bar.
-/

namespace WikiPhysics.BigBounce

def barG : Bar := pm 6.67430e-11 0.00015e-11
axiom G : ℝ
axiom G_measured : barG.mem G

theorem density_bounded (k ρ ρc : ℝ) (hk : 0 < k) (hρ : 0 < ρ) (hc : 0 < ρc)
    (hH : 0 ≤ k * ρ * (1 - ρ / ρc)) : ρ ≤ ρc := by
  have h1 : 0 ≤ 1 - ρ / ρc := by
    by_contra hneg
    push_neg at hneg
    have : k * ρ * (1 - ρ / ρc) < 0 := mul_neg_of_pos_of_neg (mul_pos hk hρ) hneg
    linarith
  have h2 : ρ / ρc ≤ 1 := by linarith
  rwa [div_le_one hc] at h2

theorem hubble_max (ρ ρc : ℝ) (hc : 0 < ρc) : ρ * (1 - ρ / ρc) ≤ ρc / 4 := by
  have key : ρc / 4 - ρ * (1 - ρ / ρc) = (ρ - ρc / 2) ^ 2 / ρc := by
    field_simp; ring
  have : 0 ≤ (ρ - ρc / 2) ^ 2 / ρc := by positivity
  linarith

theorem exact_solution (xB K t : ℝ) :
    (2 * xB * K * t) ^ 2 = 4 * K * xB * (xB * (1 + K * t ^ 2) - xB) := by ring

theorem critical_fraction :
    0.409 < Real.sqrt 3 / (32 * Real.pi ^ 2 * 0.2375 ^ 3) ∧
    Real.sqrt 3 / (32 * Real.pi ^ 2 * 0.2375 ^ 3) < 0.410 := by
  have s1 : (1.73205 : ℝ) < Real.sqrt 3 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
  have s2 : Real.sqrt 3 < (1.73206 : ℝ) := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have p1 := Real.pi_gt_d6
  have p2 := Real.pi_lt_d6
  have hpos : 0 < 32 * Real.pi ^ 2 * 0.2375 ^ 3 := by positivity
  have q1 : (32 : ℝ) * 3.141592 ^ 2 * 0.2375 ^ 3 < 32 * Real.pi ^ 2 * 0.2375 ^ 3 := by
    have : (3.141592 : ℝ) ^ 2 < Real.pi ^ 2 := by nlinarith
    nlinarith
  have q2 : 32 * Real.pi ^ 2 * 0.2375 ^ 3 < (32 : ℝ) * 3.141593 ^ 2 * 0.2375 ^ 3 := by
    have : Real.pi ^ 2 < (3.141593 : ℝ) ^ 2 := by nlinarith
    nlinarith
  constructor
  · rw [lt_div_iff₀ hpos]; norm_num at q2 ⊢; nlinarith
  · rw [div_lt_iff₀ hpos]; norm_num at q1 ⊢; nlinarith

theorem planck_density (g : ℝ) (hg : barG.mem g) :
    5.154e96 < 2 * Real.pi * c ^ 5 / (h * g ^ 2) ∧
    2 * Real.pi * c ^ 5 / (h * g ^ 2) < 5.156e96 := by
  obtain ⟨h1, h2⟩ := hg
  norm_num [barG, pm] at h1 h2
  have p1 := Real.pi_gt_d6
  have p2 := Real.pi_lt_d6
  have gpos : 0 < g := by linarith
  have g2a : (6.67415e-11 : ℝ) ^ 2 ≤ g ^ 2 := by nlinarith
  have g2b : g ^ 2 ≤ (6.67445e-11 : ℝ) ^ 2 := by nlinarith
  have hpos : 0 < h * g ^ 2 := by unfold h; positivity
  unfold c h at *
  constructor
  · rw [lt_div_iff₀ hpos]; norm_num at g2b ⊢; nlinarith
  · rw [div_lt_iff₀ hpos]; norm_num at g2a ⊢; nlinarith

end WikiPhysics.BigBounce
