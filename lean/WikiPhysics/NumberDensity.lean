import WikiPhysics.Basic

/-!
# Number density (צפיפות מספרית)

Checks of the derivations and worked numbers in the article. Exact SI constants
(`k_B`, `N_A`, `h`, `c`) come from `WikiPhysics.Basic`; `p₀ = 101325` Pa is exact by definition.

Exact:
* `mass_density`: `n = ρ N_A / M` is equivalent to `ρ = n (M / N_A)`.
* `kinetic_pressure`: `(1/3) n m ⟨v²⟩` with `⟨E⟩ = (3/2) k T = (1/2) m ⟨v²⟩` equals `n k T`.
* `column_density`: `(p₀/(kT)) · (kT/(mg)) = p₀/(mg)` (the temperature cancels).
* `fermi_count`: `2 · (4/3)π k³ / (2π)³ = k³/(3π²)`.
* `photon_prefactor`: `2ζ/π² · (2π)³ = 16πζ`.

Worked numbers:
* `loschmidt`: `p₀/(k_B·273.15) ∈ (2.6867, 2.6868)×10²⁵` m⁻³ (exact constants).
* `air_20C`: `p₀/(k_B·293.15) ∈ (2.5034, 2.5036)×10²⁵` m⁻³; `air_amagat`: ratio `∈ (0.931, 0.933)`.
* `water_n`, `water_c`: `998.2 N_A/0.01801524 ∈ (3.336, 3.338)×10²⁸` m⁻³ and `55.40 < c < 55.42` mol/L.
* `diamond_n`: `3513 N_A/0.01201 ∈ (1.761, 1.763)×10²⁹` m⁻³.
* `copper_n`: `8960 N_A/0.063546 ∈ (8.48, 8.50)×10²⁸` m⁻³; `copper_kF`: `k_F = 1.36×10¹⁰` m⁻¹ satisfies
  `|k_F³ − 3π²n| / (3π²n) < 0.2 %` for `n = 8.49×10²⁸`; `copper_EF`: `(ħ k_F)²/(2mₑ)/e ∈ (7.0, 7.1)` eV
  (`ħ = h/2π`; `mₑ` rounded to `9.109e-31` kg).
* `mfp_air`: `1/(√2 n π d²) ∈ (65, 67)` nm for `n = 2.5035×10²⁵`, `d = 0.37` nm.
* `column_air`: `p₀/(28.9644·1.66054×10⁻²⁷·9.80665) ∈ (2.147, 2.149)×10²⁹` m⁻².
* `cmb_coeff`: `16πζ(3)(k_B/(hc))³ ∈ (2.0285, 2.0289)×10⁷` m⁻³ K⁻³ with `ζ(3) = 1.2020569` (input).

Experiment (one axiom):
* `T_cmb`: CMB temperature, published bar `2.7255 ± 0.0006` K (Fixsen 2009, quoted from memory).
  `cmb_photon_density_within`: for every temperature in the bar the photon density lies in
  `(4.10, 4.12)×10⁸` m⁻³, i.e. about 411 per cm³. This is a consequence of the measured
  temperature, not an independent measurement of the photon density.
-/

namespace WikiPhysics.NumberDensity

noncomputable section

open WikiPhysics

theorem mass_density (ρ M n : ℝ) (hM : M ≠ 0) (hN : NA ≠ 0) :
    n = ρ * NA / M ↔ ρ = n * (M / NA) := by
  constructor
  · intro h0; rw [h0]; first | (field_simp; ring) | field_simp
  · intro h0; rw [h0]; first | (field_simp; ring) | field_simp

theorem kinetic_pressure (n m v2 k T : ℝ) (hE : (1 / 2) * m * v2 = (3 / 2) * k * T) :
    (1 / 3) * n * m * v2 = n * k * T := by
  have : m * v2 = 3 * k * T := by linarith
  calc (1 / 3) * n * m * v2 = (1 / 3) * n * (m * v2) := by ring
    _ = n * k * T := by rw [this]; ring

theorem column_density (p0 k T m g : ℝ) (hk : k ≠ 0) (hT : T ≠ 0) (hm : m ≠ 0) (hg : g ≠ 0) :
    (p0 / (k * T)) * (k * T / (m * g)) = p0 / (m * g) := by
  first | (field_simp; ring) | field_simp

theorem fermi_count (kF : ℝ) : 2 * (4 / 3 * Real.pi * kF ^ 3) / (2 * Real.pi) ^ 3 = kF ^ 3 / (3 * Real.pi ^ 2) := by
  have hp : Real.pi ≠ 0 := Real.pi_ne_zero
  first | (field_simp; ring) | field_simp

theorem photon_prefactor (z : ℝ) : 2 * z / Real.pi ^ 2 * (2 * Real.pi) ^ 3 = 16 * Real.pi * z := by
  have hp : Real.pi ≠ 0 := Real.pi_ne_zero
  first | (field_simp; ring) | field_simp

theorem loschmidt : 2.6867e25 < (101325 : ℝ) / (kB * 273.15) ∧ (101325 : ℝ) / (kB * 273.15) < 2.6868e25 := by
  constructor <;> norm_num [kB]

theorem air_20C : 2.5034e25 < (101325 : ℝ) / (kB * 293.15) ∧ (101325 : ℝ) / (kB * 293.15) < 2.5036e25 := by
  constructor <;> norm_num [kB]

theorem air_amagat : (0.931 : ℝ) < 273.15 / 293.15 ∧ (273.15 : ℝ) / 293.15 < 0.933 := by
  constructor <;> norm_num

theorem water_n : 3.336e28 < 998.2 * NA / 0.01801524 ∧ 998.2 * NA / 0.01801524 < 3.338e28 := by
  constructor <;> norm_num [NA]

theorem water_c : (55.40 : ℝ) < 998.2 / 0.01801524 / 1000 ∧ (998.2 : ℝ) / 0.01801524 / 1000 < 55.42 := by
  constructor <;> norm_num

theorem diamond_n : 1.761e29 < 3513 * NA / 0.01201 ∧ 3513 * NA / 0.01201 < 1.763e29 := by
  constructor <;> norm_num [NA]

theorem copper_n : 8.48e28 < 8960 * NA / 0.063546 ∧ 8960 * NA / 0.063546 < 8.50e28 := by
  constructor <;> norm_num [NA]

theorem copper_kF :
    |(1.36e10 : ℝ) ^ 3 - 3 * Real.pi ^ 2 * 8.49e28| < 0.002 * (3 * Real.pi ^ 2 * 8.49e28) := by
  have p1 := Real.pi_gt_d4
  have p2 := Real.pi_lt_d4
  have l2 : (3.1415 : ℝ) ^ 2 < Real.pi ^ 2 := by nlinarith
  have u2 : Real.pi ^ 2 < (3.1416 : ℝ) ^ 2 := by nlinarith
  rw [abs_lt]; constructor <;> nlinarith

def me : ℝ := 9.109e-31

theorem copper_EF :
    (7.0 : ℝ) < (h / (2 * Real.pi) * 1.36e10) ^ 2 / (2 * me) / e ∧
      (h / (2 * Real.pi) * 1.36e10) ^ 2 / (2 * me) / e < 7.1 := by
  have p1 := Real.pi_gt_d4
  have p2 := Real.pi_lt_d4
  have hp : 0 < Real.pi := Real.pi_pos
  have key : (h / (2 * Real.pi) * 1.36e10) ^ 2 / (2 * me) / e
      = (h * 1.36e10) ^ 2 / (2 * me) / e / (4 * Real.pi ^ 2) := by
    first | (field_simp; ring) | field_simp
  rw [key]
  have l2 : (3.1415 : ℝ) ^ 2 < Real.pi ^ 2 := by nlinarith
  have u2 : Real.pi ^ 2 < (3.1416 : ℝ) ^ 2 := by nlinarith
  have hq : 0 < 4 * Real.pi ^ 2 := by positivity
  constructor
  · rw [lt_div_iff₀ hq]; norm_num [h, me, e]; nlinarith
  · rw [div_lt_iff₀ hq]; norm_num [h, me, e]; nlinarith

theorem sqrt2_bounds : (1.4142 : ℝ) < Real.sqrt 2 ∧ Real.sqrt 2 < 1.4143 := by
  constructor
  · have h' : Real.sqrt ((1.4142 : ℝ) ^ 2) < Real.sqrt 2 := Real.sqrt_lt_sqrt (by positivity) (by norm_num)
    rwa [Real.sqrt_sq (by norm_num)] at h'
  · have h' : Real.sqrt 2 < Real.sqrt ((1.4143 : ℝ) ^ 2) := Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    rwa [Real.sqrt_sq (by norm_num)] at h'

theorem mfp_air :
    (65e-9 : ℝ) < 1 / (Real.sqrt 2 * 2.5035e25 * Real.pi * (0.37e-9) ^ 2) ∧
      1 / (Real.sqrt 2 * 2.5035e25 * Real.pi * (0.37e-9) ^ 2) < 67e-9 := by
  obtain ⟨s1, s2⟩ := sqrt2_bounds
  have p1 := Real.pi_gt_d4
  have p2 := Real.pi_lt_d4
  have hpos : 0 < Real.sqrt 2 * 2.5035e25 * Real.pi * (0.37e-9 : ℝ) ^ 2 := by positivity
  have hprod1 : (1.4142 : ℝ) * 3.1415 < Real.sqrt 2 * Real.pi := by nlinarith
  have hprod2 : Real.sqrt 2 * Real.pi < (1.4143 : ℝ) * 3.1416 := by nlinarith
  have e1 : Real.sqrt 2 * 2.5035e25 * Real.pi * (0.37e-9 : ℝ) ^ 2
      = (Real.sqrt 2 * Real.pi) * (2.5035e25 * (0.37e-9) ^ 2) := by ring
  rw [e1] at hpos ⊢
  constructor
  · rw [lt_div_iff₀ hpos]; nlinarith
  · rw [div_lt_iff₀ hpos]; nlinarith

theorem column_air :
    2.147e29 < (101325 : ℝ) / (28.9644 * 1.66054e-27 * 9.80665) ∧
      (101325 : ℝ) / (28.9644 * 1.66054e-27 * 9.80665) < 2.149e29 := by
  constructor <;> norm_num

def zeta3 : ℝ := 1.2020569

def cmbCoeff : ℝ := 16 * Real.pi * zeta3 * (kB / (h * c)) ^ 3

theorem cmb_coeff : 2.0285e7 < cmbCoeff ∧ cmbCoeff < 2.0289e7 := by
  have p1 := Real.pi_gt_d4
  have p2 := Real.pi_lt_d4
  unfold cmbCoeff zeta3
  have e1 : 16 * Real.pi * 1.2020569 * (kB / (h * c)) ^ 3 = Real.pi * (16 * 1.2020569 * (kB / (h * c)) ^ 3) := by ring
  rw [e1]
  have hK : 6.4574e6 < 16 * 1.2020569 * (kB / (h * c)) ^ 3 ∧ 16 * 1.2020569 * (kB / (h * c)) ^ 3 < 6.4576e6 := by
    constructor <;> norm_num [kB, h, c]
  obtain ⟨k1, k2⟩ := hK
  constructor <;> nlinarith

/-! ## Experiment -/

/-- CMB temperature in kelvin (unknown real number). -/
axiom T_cmb : ℝ
/-- Published bar 2.7255 ± 0.0006 K (Fixsen 2009). -/
axiom T_cmb_bar : (2.7249 : ℝ) ≤ T_cmb ∧ T_cmb ≤ 2.7261

theorem cmb_photon_density_within :
    4.10e8 < cmbCoeff * T_cmb ^ 3 ∧ cmbCoeff * T_cmb ^ 3 < 4.12e8 := by
  obtain ⟨c1, c2⟩ := cmb_coeff
  obtain ⟨t1, t2⟩ := T_cmb_bar
  have l3 : (2.7249 : ℝ) ^ 3 ≤ T_cmb ^ 3 := by
    have h0 : 0 ≤ T_cmb - 2.7249 := by linarith
    nlinarith [mul_nonneg h0 (by positivity : (0 : ℝ) ≤ T_cmb ^ 2 + T_cmb * 2.7249 + 2.7249 ^ 2)]
  have u3 : T_cmb ^ 3 ≤ (2.7261 : ℝ) ^ 3 := by
    have h0 : 0 ≤ 2.7261 - T_cmb := by linarith
    have hT : 0 ≤ T_cmb := by linarith
    nlinarith [mul_nonneg h0 (by positivity : (0 : ℝ) ≤ T_cmb ^ 2 + T_cmb * 2.7261 + 2.7261 ^ 2)]
  have hpos : 0 < T_cmb ^ 3 := by
    have : 0 < T_cmb := by linarith
    positivity
  have m1 := mul_lt_mul_of_pos_right c1 hpos
  have m2 := mul_lt_mul_of_pos_right c2 hpos
  constructor <;> linarith

end

end WikiPhysics.NumberDensity
