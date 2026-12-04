import WikiPhysics.Basic

/-!
# קוורץ מותך, זכוכית סודה-סיד (Fused quartz, soda–lime glass)
-/

namespace WikiPhysics.Glass

/-! ## Fused quartz: elastic constants

Lamé constants λ = 15.87 GPa, μ = 31.26 GPa. Isotropic elasticity gives
ν = λ / (2(λ + μ)), K = λ + 2μ/3, E = μ (3λ + 2μ) / (λ + μ). -/

def lam : ℝ := 15.87
def mu : ℝ := 31.26

/-- Poisson's ratio ≈ 0.168, matching the tabulated 0.17. -/
theorem poisson : 0.168 < lam / (2 * (lam + mu)) ∧ lam / (2 * (lam + mu)) < 0.169 := by
  unfold lam mu; constructor <;> norm_num

/-- Bulk modulus ≈ 36.7 GPa, matching the tabulated "about 37". -/
theorem bulk : 36.7 < lam + 2 * mu / 3 ∧ lam + 2 * mu / 3 < 36.8 := by
  unfold lam mu; constructor <;> norm_num

/-- Young's modulus from the Lamé constants is ≈ 73.0 GPa, about 2 % above the tabulated
71.7 GPa: the two rows of the table come from slightly different samples. -/
theorem young : 73.0 < mu * (3 * lam + 2 * mu) / (lam + mu) ∧
    mu * (3 * lam + 2 * mu) / (lam + mu) < 73.1 := by
  unfold lam mu; constructor <;> norm_num

/-- Thermal expansion: soda–lime (9 × 10⁻⁶/K) expands about 16 times as much as fused
quartz (5.5 × 10⁻⁷/K). -/
theorem expansion_ratio : 16 < (9e-6 : ℝ) / 5.5e-7 ∧ (9e-6 : ℝ) / 5.5e-7 < 17 := by
  constructor <;> norm_num

/-! ## Soda–lime glass: Vogel–Fulcher–Tammann viscosity

log₁₀ η = A + B / (T − T₀), η in poise, T in °C; flat glass A = −2.585, B = 4215, T₀ = 263. -/

def A : ℝ := -2.585
def B : ℝ := 4215
def T0 : ℝ := 263

noncomputable def logEta (T : ℝ) : ℝ := A + B / (T - T0)

/-- Working range: η ≈ 10⁴ poise near 900 °C. -/
theorem working_point : 4 < logEta 900 ∧ logEta 900 < 4.1 := by
  unfold logEta A B T0; constructor <;> norm_num

/-- The softening point (η = 10^7.6 poise) is at T₀ + B/(7.6 − A) ≈ 677 °C. -/
theorem softening_point : logEta (T0 + B / (7.6 - A)) = 7.6 := by
  unfold logEta A B T0; norm_num

/-- The annealing point (η = 10¹³ poise) is at ≈ 533 °C. -/
theorem annealing_point : 533 < T0 + B / (13 - A) ∧ T0 + B / (13 - A) < 534 := by
  unfold A B T0; constructor <;> norm_num

/-- Apparent activation energy E(T) = ln 10 · R · B · T_K² / (T − T₀)². Its
temperature-dependent factor T_K² / (T − T₀)² is larger at 600 °C than at 1400 °C, so the
activation energy *decreases* with temperature (correction no. 14). -/
theorem activation_energy_decreases :
    (1673.15 : ℝ) ^ 2 / (1400 - 263) ^ 2 < (873.15 : ℝ) ^ 2 / (600 - 263) ^ 2 := by
  norm_num

/-- Container-glass composition sums to about 100 %. -/
theorem container_sum :
    (74 : ℝ) + 13 + 10.5 + 0.2 + 1.3 + 0.3 + 0.04 + 0.01 = 99.35 := by norm_num

/-- Chemical strengthening bath: 450 °C = 842 °F. -/
theorem bath_F : 1.8 * (450 : ℝ) + 32 = 842 := by norm_num

/-! ## Thermal shock

Quenching a surface by ΔT creates a stress σ = E α ΔT / (1 − ν). Per kelvin:
soda–lime (E = 72 GPa, α = 9 × 10⁻⁶/K, ν = 0.22) vs fused quartz
(E = 71.7 GPa, α = 5.5 × 10⁻⁷/K, ν = 0.17). -/

noncomputable def stressPerK (E α ν : ℝ) : ℝ := E * α / (1 - ν)

/-- Soda–lime builds up about 0.83 MPa per kelvin of sudden temperature change. -/
theorem sodalime_stress : 0.82e6 < stressPerK 72e9 9e-6 0.22 ∧ stressPerK 72e9 9e-6 0.22 < 0.84e6 := by
  unfold stressPerK; constructor <;> norm_num

/-- Fused quartz builds up only about 0.048 MPa per kelvin. -/
theorem quartz_stress : 0.047e6 < stressPerK 71.7e9 5.5e-7 0.17 ∧
    stressPerK 71.7e9 5.5e-7 0.17 < 0.048e6 := by
  unfold stressPerK; constructor <;> norm_num

/-! ## Tempered glass: parabolic residual stress

σ(z) = a − b z² on −1 ≤ z ≤ 1 with zero net force (∫σ = 2a − 2b/3 = 0) forces b = 3a, so the
surface stress σ(±1) = −2a: surface compression is twice the central tension. -/

theorem tempered_balance (a b : ℝ) (h : 2 * a - 2 * b / 3 = 0) : a - b = -2 * a := by
  have hb : b = 3 * a := by linarith
  rw [hb]; ring

/-! ## Roman glass: raw-glass shipwrecks -/

/-- 8 of about 470 Roman wrecks carried raw glass: about 1.7 %. -/
theorem raw_glass_wrecks : 0.017 < (8 : ℝ) / 470 ∧ (8 : ℝ) / 470 < 0.018 := by
  constructor <;> norm_num

/-! ## Crown glass: about 4 kg spun into a disc 1.5 m across

Volume 4000 g / 2.5 g cm⁻³ = 1600 cm³, area π · 75² cm², mean thickness 1600 / (π · 75²) cm. -/

/-- The mean thickness is between 0.7 and 0.91 mm: less than a millimetre. -/
theorem crown_thickness :
    0.07 < 1600 / (Real.pi * 75 ^ 2) ∧ 1600 / (Real.pi * 75 ^ 2) < 0.091 := by
  have h1 : (3.14 : ℝ) < Real.pi := Real.pi_gt_d2
  have h2 := Real.pi_le_four
  have hp := Real.pi_pos
  constructor
  · rw [lt_div_iff₀ (by positivity)]; nlinarith
  · rw [div_lt_iff₀ (by positivity)]; nlinarith

/-! ## Glassware volumes in imperial fluid ounces (1 imp fl oz = 28.4130625 ml exactly) -/

def impFlOz : ℝ := 28.4130625

/-- Australian "pot"/"middy": 285 ml ≈ 10 imperial fl oz. -/
theorem pot_10oz : 10 < 285 / impFlOz ∧ 285 / impFlOz < 10.1 := by
  unfold impFlOz; constructor <;> norm_num
/-- "Schooner": 425 ml ≈ 15 imperial fl oz. -/
theorem schooner_15oz : 14.9 < 425 / impFlOz ∧ 425 / impFlOz < 15 := by
  unfold impFlOz; constructor <;> norm_num
/-- "Glass": 200 ml ≈ 7 imperial fl oz. -/
theorem glass_7oz : 7 < 200 / impFlOz ∧ 200 / impFlOz < 7.1 := by
  unfold impFlOz; constructor <;> norm_num
/-- Imperial pint = 20 imperial fl oz = 568.26125 ml. -/
theorem imperial_pint : 20 * impFlOz = 568.26125 := by unfold impFlOz; norm_num

/-- Flute vs coupe: the same 150 ml with an open surface of radius 2.5 cm (flute) or 5.5 cm
(coupe). Gas escapes through the surface, and the coupe's surface is (5.5/2.5)² = 4.84 times
larger. -/
theorem coupe_vs_flute : (5.5 : ℝ) ^ 2 / 2.5 ^ 2 = 4.84 := by norm_num

end WikiPhysics.Glass
