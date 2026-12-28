import WikiPhysics.Basic

/-!
# Vacuum tube — שפופרת ריק

* No experimental axiom: the tube parameters are data-sheet or illustrative numbers, and the emission table uses
  typical coefficients that vary between real cathodes.
* `van_der_bijl`: at constant current, −dVa/dVg = gm·ra. `gain`: the stage gain is −μR/(ra + R);
  `gain_below_mu`: its size is below μ.
* `operating_point`: the point Va = 150.6 V, I = 3.31 mA satisfies the load line, and I² = K²(Vg+Va/μ)³ to 1%.
* `miller`: the charge drawn through Cga is C(1+G)v.
* `electron_speed`: ½mv² = eV gives v² = 2eV/m; at 100 V the speed is between 5.92 and 5.94 × 10⁶ m/s.
* `space_charge`: 4^{3/2} = 8, written as x² = 4³ with x = 8. `eniac`, `eniac_short`: the reliability arithmetic.
* Not proved: Richardson's law, the 3/2 power law of the triode, the mean free path formula.
-/

namespace WikiPhysics.VacuumTubeArticle

noncomputable section

theorem van_der_bijl (gm ra dVg dVa : ℝ) (hr : ra ≠ 0) (hg : dVg ≠ 0) (h : gm * dVg + dVa / ra = 0) :
    -(dVa / dVg) = gm * ra := by
  have h1 : dVa / ra = -(gm * dVg) := by linarith
  have h2 : dVa = -(gm * dVg) * ra := by rwa [div_eq_iff hr] at h1
  rw [← neg_div, div_eq_iff hg, h2]; ring

theorem gain (gm ra R dVg dVa dI : ℝ) (hr : ra ≠ 0) (hs : ra + R ≠ 0)
    (h1 : dVa = -R * dI) (h2 : dI = gm * dVg + dVa / ra) :
    dVa = -(gm * ra * R / (ra + R)) * dVg := by
  have h3 : dVa / ra * ra = dVa := div_mul_cancel₀ dVa hr
  have h4 : dI * (ra + R) = gm * ra * dVg := by
    have : dI * ra = gm * dVg * ra + dVa := by
      calc dI * ra = (gm * dVg + dVa / ra) * ra := by rw [← h2]
        _ = gm * dVg * ra + dVa / ra * ra := by ring
        _ = gm * dVg * ra + dVa := by rw [h3]
    rw [h1] at this
    linarith
  have h5 : dI = gm * ra * dVg / (ra + R) := by rw [eq_div_iff hs]; exact h4
  rw [h1, h5]; ring

theorem gain_below_mu (mu ra R : ℝ) (hm : 0 < mu) (hr : 0 < ra) (hR : 0 < R) :
    mu * (R / (ra + R)) < mu := by
  have h : R / (ra + R) < 1 := by rw [div_lt_one (by linarith)]; linarith
  nlinarith

theorem tube_12AX7 : (1.6e-3 : ℝ) * 62.5e3 = 100 := by norm_num

theorem operating_point : (3.31 : ℝ) < (250 - 150.6) / 30 ∧ (250 - 150.6) / 30 < (3.32 : ℝ) ∧
    (3.31 : ℝ) ^ 2 < 0.5 ^ 2 * (-4 + 150.6 / 20) ^ 3 ∧ 0.5 ^ 2 * (-4 + 150.6 / 20) ^ 3 < (3.32 : ℝ) ^ 2 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> norm_num

theorem stage_gain : (13.5 : ℝ) < 20 * (30 / (14.2 + 30)) ∧ 20 * (30 / (14.2 + 30)) < (13.6 : ℝ) := by
  constructor <;> norm_num

theorem miller (C G v : ℝ) : C * (v - -(G * v)) = C * (1 + G) * v := by ring

theorem electron_speed (m v V q : ℝ) (hm : m ≠ 0) (hE : 1 / 2 * m * v ^ 2 = q * V) :
    v ^ 2 = 2 * q * V / m := by
  rw [eq_div_iff hm]; linarith

theorem speed_100 : (5.92e6 : ℝ) ^ 2 < 2 * e * 100 / 9.109e-31 ∧
    2 * e * 100 / 9.11e-31 < (5.94e6 : ℝ) ^ 2 := by
  unfold e; constructor <;> norm_num

theorem space_charge : (8 : ℝ) ^ 2 = 4 ^ 3 := by norm_num

theorem eniac : (17468 : ℕ) * 48 = 838464 := by norm_num

theorem eniac_short : (6.8 : ℝ) < 2000 * 60 / 17468 ∧ 2000 * 60 / 17468 < (6.9 : ℝ) := by
  constructor <;> norm_num

end

end WikiPhysics.VacuumTubeArticle
