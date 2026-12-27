import WikiPhysics.Basic

/-!
# Mott transition — מעבר מוט

Checks of the derivations and worked numbers in the article.

* `cube_root_3_over_pi`: the constant c = (3/π)^{1/3} of the Thomas–Fermi wave number
  k_TF² = (4/a*) c n^{1/3} lies between 0.9847 and 0.9848 (any positive c with c³ = 3/π).
  `mott_constant`: setting λ_TF = a* gives n^{1/3} a* = 1/(4c), between 0.2538 and 0.2540.
  `yukawa_constant`: using the Yukawa threshold λ = a*/1.19061 gives 1.19061²/(4c), between 0.359
  and 0.361. The Yukawa threshold 1.19061 itself is a numerical input, not proved here.
* `bohr_si`: the hydrogenic effective Bohr radius a* = a₀ ε/m* with a₀ = 0.0529177 nm, ε = 11.7,
  m* = 0.3 is 2.063–2.064 nm. `nc_estimate`: with n_c^{1/3} a* = 0.26 this gives
  n_c = (0.26/a*)³ between 1.99e18 and 2.01e18 cm⁻³ (for a* = 2.0638e-7 cm).
* **Experimental axiom** `si_p_nc`: the critical donor density of Si:P, ≈ 3.7e18 cm⁻³; the value is
  quoted from memory and the bar [3.5e18, 4.0e18] is **ours**. `mott_product_bracket`: for every n in
  that bar, the product n^{1/3} a* (with the hydrogenic a*) lies between the two theoretical
  constants 0.25 and 0.36 (stated through cubes: 0.25³ < n a*³ < 0.36³). This is a consistency check
  of an order-of-magnitude criterion, not a precise prediction.
* `two_site_ground`: E₀ = (U − √(U² + 16t²))/2 solves E² − U E − 4t² = 0, the secular equation of the
  two-site Hubbard model in the singlet sector. `two_site_U4`: for U = 4, t = 1, E₀ is −0.829 to
  −0.828; `two_site_U20`: for U = 20, t = 1, E₀ is −0.199 to −0.198, close to −4t²/U = −0.2.
  `two_site_free`: for U = 0, E₀ = −2t (t ≥ 0).
* `brinkman_rice_half`: Z = 1 − (U/U_c)² at U = U_c/2 is 3/4 and m*/m = 1/Z = 4/3.
* `mott_gap_example`: U − 2zt with U = 5 eV, z = 6, t = 0.3 eV is 1.4 eV.
-/

namespace WikiPhysics.MottTransition

noncomputable section

open WikiPhysics

theorem cube_root_3_over_pi (c : ℝ) (hc : 0 < c) (h3 : c ^ 3 = 3 / Real.pi) :
    (0.9847 : ℝ) < c ∧ c < 0.9848 := by
  have p1 := Real.pi_gt_d4
  have p2 := Real.pi_lt_d4
  have hp := Real.pi_pos
  have lo : (0.9847 : ℝ) ^ 3 < c ^ 3 := by
    rw [h3, lt_div_iff₀ hp]; nlinarith
  have hi : c ^ 3 < (0.9848 : ℝ) ^ 3 := by
    rw [h3, div_lt_iff₀ hp]; nlinarith
  exact ⟨lt_of_pow_lt_pow_left₀ 3 hc.le lo, lt_of_pow_lt_pow_left₀ 3 (by norm_num) hi⟩

theorem mott_constant (c : ℝ) (hc : 0 < c) (h3 : c ^ 3 = 3 / Real.pi) :
    (0.2538 : ℝ) < 1 / (4 * c) ∧ 1 / (4 * c) < 0.2540 := by
  have h := cube_root_3_over_pi c hc h3
  have h4 : 0 < 4 * c := by linarith
  constructor
  · rw [lt_div_iff₀ h4]; nlinarith [h.2]
  · rw [div_lt_iff₀ h4]; nlinarith [h.1]

theorem yukawa_constant (c : ℝ) (hc : 0 < c) (h3 : c ^ 3 = 3 / Real.pi) :
    (0.359 : ℝ) < 1.19061 ^ 2 / (4 * c) ∧ (1.19061 : ℝ) ^ 2 / (4 * c) < 0.361 := by
  have h := cube_root_3_over_pi c hc h3
  have h4 : 0 < 4 * c := by linarith
  constructor
  · rw [lt_div_iff₀ h4]; nlinarith [h.2]
  · rw [div_lt_iff₀ h4]; nlinarith [h.1]

/-- Hydrogenic effective Bohr radius in nm. -/
def aStar : ℝ := 0.0529177 * 11.7 / 0.3

theorem bohr_si : (2.063 : ℝ) < aStar ∧ aStar < 2.064 := by
  unfold aStar; constructor <;> norm_num

theorem nc_estimate :
    (1.99e18 : ℝ) < (0.26 / 2.0638e-7) ^ 3 ∧ (0.26 / 2.0638e-7 : ℝ) ^ 3 < 2.01e18 := by
  constructor <;> norm_num

/-- Si:P critical density, cm⁻³ (value from memory; bar ours). -/
axiom si_p_nc : ℝ
axiom si_p_nc_bar : (3.5e18 : ℝ) ≤ si_p_nc ∧ si_p_nc ≤ 4.0e18

/-- (n^{1/3} a*)³ = n a*³ lies between 0.25³ and 0.36³ for every n in the bar (a* in cm). -/
theorem mott_product_bracket :
    (0.25 : ℝ) ^ 3 < si_p_nc * (aStar * 1e-7) ^ 3 ∧ si_p_nc * (aStar * 1e-7) ^ 3 < (0.36 : ℝ) ^ 3 := by
  have hb := si_p_nc_bar
  have ha := bohr_si
  have h1 : (2.063e-7 : ℝ) ^ 3 < (aStar * 1e-7) ^ 3 := by
    exact pow_lt_pow_left₀ (by linarith [ha.1]) (by norm_num) (by norm_num)
  have h2 : (aStar * 1e-7) ^ 3 < (2.064e-7 : ℝ) ^ 3 := by
    exact pow_lt_pow_left₀ (by linarith [ha.2]) (by nlinarith [ha.1]) (by norm_num)
  have hpos : 0 < (aStar * 1e-7) ^ 3 := by
    have : 0 < aStar * 1e-7 := by nlinarith [ha.1]
    positivity
  constructor
  · nlinarith [hb.1, h1]
  · nlinarith [hb.2, h2]

def E0 (U t : ℝ) : ℝ := (U - Real.sqrt (U ^ 2 + 16 * t ^ 2)) / 2

theorem two_site_ground (U t : ℝ) : E0 U t ^ 2 - U * E0 U t - 4 * t ^ 2 = 0 := by
  unfold E0
  have hs : Real.sqrt (U ^ 2 + 16 * t ^ 2) ^ 2 = U ^ 2 + 16 * t ^ 2 :=
    Real.sq_sqrt (by positivity)
  nlinarith [hs]

theorem two_site_U4 : (-0.829 : ℝ) < E0 4 1 ∧ E0 4 1 < -0.828 := by
  unfold E0
  have s1 : (5.656 : ℝ) < Real.sqrt (4 ^ 2 + 16 * 1 ^ 2) := by
    rw [Real.lt_sqrt (by norm_num)]; norm_num
  have s2 : Real.sqrt (4 ^ 2 + 16 * 1 ^ 2) < (5.658 : ℝ) := by
    rw [Real.sqrt_lt' (by norm_num)]; norm_num
  constructor <;> linarith

theorem two_site_U20 : (-0.199 : ℝ) < E0 20 1 ∧ E0 20 1 < -0.198 := by
  unfold E0
  have s1 : (20.396 : ℝ) < Real.sqrt (20 ^ 2 + 16 * 1 ^ 2) := by
    rw [Real.lt_sqrt (by norm_num)]; norm_num
  have s2 : Real.sqrt (20 ^ 2 + 16 * 1 ^ 2) < (20.398 : ℝ) := by
    rw [Real.sqrt_lt' (by norm_num)]; norm_num
  constructor <;> linarith

theorem two_site_free (t : ℝ) (ht : 0 ≤ t) : E0 0 t = -2 * t := by
  unfold E0
  have : Real.sqrt ((0 : ℝ) ^ 2 + 16 * t ^ 2) = 4 * t := by
    rw [show (0 : ℝ) ^ 2 + 16 * t ^ 2 = (4 * t) ^ 2 by ring]
    exact Real.sqrt_sq (by linarith)
  rw [this]; ring

theorem brinkman_rice_half : (1 : ℝ) - (1 / 2) ^ 2 = 3 / 4 ∧ (1 : ℝ) / (3 / 4) = 4 / 3 := by
  constructor <;> norm_num

theorem mott_gap_example : (5 : ℝ) - 2 * 6 * 0.3 = 1.4 := by norm_num

end

end WikiPhysics.MottTransition
