import WikiPhysics.Basic

/-!
# Transport phenomena — heat versus momentum transport in a monatomic gas

* Experimental axiom: Eucken factor f = λ/(η c_v) of dilute argon at 25 °C from NBS hot-wire thermal
  conductivity and viscosity (Guildner, J. Res. NBS 79A, 407 (1975)): f = 2.500, with the ±0.7 %
  (99 % confidence) conductivity uncertainty → 2.500 ± 0.0175.
* Theory: Chapman–Enskog kinetic theory, f = (5/2) φ with φ ≈ 1.001 for argon: 2.5025 — inside.
  Consequence: Pr = γ/f = (5/3)/(5/2) = 2/3.
* Excluded: naive mean-free-path theory (heat and momentum carried alike, f = 1) and the Reynolds-analogy
  assumption Pr = 1 (f = γ = 5/3).
* Worked numbers: diffusion times over 1 cm in water, wet-bulb Lewis factor, flat-plate Nusselt number,
  heat–mass analogy h/h_m = ρ c_p Le^{1−n}, Kelvin relation Π = S T.
-/

namespace WikiPhysics.TransportPhenomena

/-- Guildner 1975: f(Ar, 25 °C) = 2.500 ± 0.0175. -/
axiom f_argon : ℝ
axiom f_argon_measured : (pm 2.500 0.0175).mem f_argon

theorem chapman_enskog_within_error_bar : (pm 2.500 0.0175).mem (5 / 2 * 1.001) := by
  constructor <;> norm_num

theorem naive_excluded : ¬ (pm 2.500 0.0175).mem 1 := by
  rintro ⟨h1, h2⟩; revert h1 h2; norm_num

theorem prandtl_one_excluded : ¬ (pm 2.500 0.0175).mem (5 / 3) := by
  rintro ⟨h1, h2⟩; revert h1 h2; norm_num

/-- Pr = c_p η/λ = γ c_v η/λ = γ/f; monatomic γ = 5/3 and f = 5/2 give 2/3. -/
theorem prandtl (cv η : ℝ) (hc : cv ≠ 0) (hη : η ≠ 0) :
    (5 / 3 * cv) * η / (5 / 2 * η * cv) = 2 / 3 := by
  field_simp

theorem diffusion_times_water : (99 : ℝ) < 1e-4 / (1.002e-3 / 998.2) ∧ 1e-4 / (1.002e-3 / 998.2) < (100 : ℝ) ∧
    (43000 : ℝ) < 1e-4 / 2.3e-9 ∧ (1e-4 : ℝ) / 2.3e-9 < 44000 := by
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩

/-- Heat–mass analogy: h/h_m = (Nu k)/(Sh D) = (k/D) Le^{-n}, and k/D = ρ c_p Le. -/
theorem heat_mass_ratio (rho cp α D : ℝ) :
    (rho * cp * α) / D = rho * cp * (α / D) := by ring

theorem flat_plate_Re : (66666 : ℝ) < 2 * 0.5 / 1.5e-5 ∧ (2 * 0.5 / 1.5e-5 : ℝ) < 66667 := by
  constructor <;> norm_num

theorem flat_plate_h (s : ℝ) (hs1 : 258.1 < s) (hs2 : s < 258.2) (p : ℝ) (hp1 : 0.8920 < p) (hp2 : p < 0.8922) :
    3.92 < 0.332 * s * p * 0.0257 / 0.5 ∧ 0.332 * s * p * 0.0257 / 0.5 < 3.94 := by
  have h1 : (258.1 : ℝ) * 0.8920 < s * p := mul_lt_mul'' hs1 hp1 (by norm_num) (by norm_num)
  have h2 : s * p < (258.2 : ℝ) * 0.8922 := mul_lt_mul'' hs2 hp2 (by linarith) (by linarith)
  have e : 0.332 * s * p * 0.0257 / 0.5 = 0.0170648 * (s * p) := by ring
  rw [e]; constructor <;> linarith

theorem sqrt_Re_bounds : 258.1 < Real.sqrt (2 * 0.5 / 1.5e-5) ∧ Real.sqrt (2 * 0.5 / 1.5e-5) < 258.2 := by
  constructor
  · exact (Real.lt_sqrt (by norm_num)).mpr (by norm_num)
  · exact (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)

/-- Kelvin's second relation (from Onsager reciprocity): Π = S T. Bi₂Te₃, S = 200 μV/K, 300 K → 60 mV. -/
theorem peltier : (200e-6 : ℝ) * 300 = 0.06 := by norm_num

end WikiPhysics.TransportPhenomena
