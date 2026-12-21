import WikiPhysics.Basic

/-!
# Johns Manville — chrysotile, dust, perlite, and the trust bond

* Experimental axiom: the standard atomic weight of magnesium, given by IUPAC/CIAAW as the
  interval [24.304, 24.307]. Magnesium makes up about a quarter of chrysotile, Mg₃Si₂O₅(OH)₄,
  the asbestos mineral the company mined in Quebec and Arizona.
* Within: the isotopic mean for representative abundances (²⁴Mg 78.99 %, ²⁵Mg 10.00 %,
  ²⁶Mg 11.01 %), 24.3051. Honest note: a consistency check between two IUPAC tables.
* Excluded: pure ²⁴Mg, the mass number 24 and aluminium (26.98).
* Calculations: formula mass of chrysotile and its Mg fraction; Stokes settling time of a 1 μm
  mineral particle; the volume of steam that expands perlite; heat flow through glass-wool
  insulation; the stock-split factor 8·3·3·2 = 144; the present value ($427 million at 13 %)
  of the trust's $37.5 million semi-annual zero-interest bond, with the powers of 1.13 checked
  separately; the growth of asbestos suits 1978–1981.
-/

namespace WikiPhysics.JohnsManville

def mgBar : Bar := ⟨24.304, 24.307⟩

axiom arMg : ℝ
axiom ciaaw_magnesium : mgBar.mem arMg

theorem isotopic_mean_within_error_bar :
    mgBar.mem ((23.985041697 : ℝ) * 0.7899 + 24.985836976 * 0.1000 + 25.982592968 * 0.1101) := by
  unfold mgBar Bar.mem; constructor <;> norm_num

theorem pure_mg24_excluded : ¬ mgBar.mem (23.985041697 : ℝ) := by
  unfold mgBar Bar.mem; rintro ⟨h, _⟩; norm_num at h

theorem mass_number_excluded : ¬ mgBar.mem (24 : ℝ) := by
  unfold mgBar Bar.mem; rintro ⟨h, _⟩; norm_num at h

theorem aluminium_excluded : ¬ mgBar.mem (26.9815385 : ℝ) := by
  unfold mgBar Bar.mem; rintro ⟨_, h⟩; norm_num at h

theorem chrysotile_mass :
    (3 : ℝ) * 24.305 + 2 * 28.085 + 9 * 15.999 + 4 * 1.008 = 277.108 ∧
      (0.263 : ℝ) < 3 * 24.305 / 277.108 ∧ (3 : ℝ) * 24.305 / 277.108 < 0.264 := by
  refine ⟨by norm_num, by norm_num, by norm_num⟩

/-- Stokes speed ρ g d² / (18 μ) for d = 1 μm, ρ = 2550, μ = 1.81e-5; hours to fall 2 m. -/
theorem dust_settling :
    (7.2 : ℝ) < 2 / (2550 * 9.81 * 1e-12 / (18 * 1.81e-5)) / 3600 ∧
      (2 : ℝ) / (2550 * 9.81 * 1e-12 / (18 * 1.81e-5)) / 3600 < 7.3 := by
  constructor <;> norm_num

/-- 30 g of water (per kg of perlite) as steam at 1173 K and 1 atm, in m³. -/
theorem perlite_steam :
    (0.160 : ℝ) < 30 / 18.015 * 8.314 * 1173 / 101325 ∧
      (30 : ℝ) / 18.015 * 8.314 * 1173 / 101325 < 0.161 := by
  constructor <;> norm_num

/-- q = k A ΔT / L, k = 0.04, A = 100 m², ΔT = 20 K, L = 0.15 m (W). -/
theorem insulation_heat_flow : (0.04 : ℝ) * 100 * 20 / 0.15 > 533 ∧ (0.04 : ℝ) * 100 * 20 / 0.15 < 534 := by
  constructor <;> norm_num

theorem split_factor : (8 : ℕ) * 3 * 3 * 2 = 144 := by norm_num

/-- 1.13²⁴ and the semi-annual rate: 1.06301² ≈ 1.13, 1.03103⁴ ≈ 1.13. -/
theorem power_factors :
    (18.78 : ℝ) < 1.13 ^ 24 ∧ (1.13 : ℝ) ^ 24 < 18.80 ∧
      (1.1299 : ℝ) < 1.06301 ^ 2 ∧ (1.06301 : ℝ) ^ 2 < 1.1301 ∧
      (1.1299 : ℝ) < 1.03103 ^ 4 ∧ (1.03103 : ℝ) ^ 4 < 1.1301 := by
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

/-- PV = 37.5 · (1 − 1.13⁻²⁴)/r · 1.13^(−2.25), r = 0.06301, 1.13^2.25 = 1.13² · 1.03103. -/
theorem trust_bond_npv :
    (427 : ℝ) < 37.5 * (1 - 1 / 18.7881) / 0.06301 / (1.13 ^ 2 * 1.03103) ∧
      (37.5 : ℝ) * (1 - 1 / 18.7881) / 0.06301 / (1.13 ^ 2 * 1.03103) < 429 := by
  constructor <;> norm_num

theorem suits_growth : (9300 : ℝ) / 1181 > 7.8 ∧ (9300 : ℝ) / 1181 < 7.9 := by
  constructor <;> norm_num

end WikiPhysics.JohnsManville
