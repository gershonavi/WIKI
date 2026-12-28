import WikiPhysics.Basic

/-!
# Stefan–Boltzmann law — חוק סטפן-בולצמן

* `sigma_value`: σ = 2π⁵k⁴/(15h³c²) from the exact SI constants, 5.6703e-8 < σ < 5.6705e-8; `sigma_from_density`: c/4 times the density.
* `boltzmann_step`: from the equality of mixed derivatives, T u' = 4u; `fourth_power_solves`.
* `angle_average`: ∫ cos θ · ½ sin θ = ¼ through the primitive sin²θ/4; `zeta_four`.
* `person`, `filament`, `sun_fourth_power`, `sirius`, `bare_earth`, `one_layer`, `tyndall`, `sensitivity`.

**Experimental axiom, published bar:** σ = (5.66967 ± 0.00076)·10⁻⁸ (Quinn and Martin 1985). `sigma_within_error_bar`.

**From memory:** the solar constant 1361 W/m², the solar radius, the data of Sirius, emissivities. Planck's law is not proved here.
-/

namespace WikiPhysics.StefanBoltzmannBasics

noncomputable section

/-- in units of 10⁻⁸ W m⁻² K⁻⁴ -/
axiom sigmaExp : ℝ
axiom sigmaExp_bar : (pm 5.66967 0.00076).mem sigmaExp

def sigma : ℝ := 2 * Real.pi ^ 5 * kB ^ 4 / (15 * WikiPhysics.h ^ 3 * c ^ 2)

theorem sigma_value : (5.6703e-8 : ℝ) < sigma ∧ sigma < 5.6704e-8 := by
  have p1 := Real.pi_gt_d6
  have p2 := Real.pi_lt_d6
  have c1 : (3.141592 : ℝ) ^ 5 < Real.pi ^ 5 := by gcongr
  have c2 : Real.pi ^ 5 < (3.141593 : ℝ) ^ 5 := by gcongr
  have e : sigma = Real.pi ^ 5 * (2 * 1.380649e-23 ^ 4 / (15 * 6.62607015e-34 ^ 3 * 299792458 ^ 2)) := by
    unfold sigma kB WikiPhysics.h c; ring
  have k : (0 : ℝ) < 2 * 1.380649e-23 ^ 4 / (15 * 6.62607015e-34 ^ 3 * 299792458 ^ 2) := by norm_num
  rw [e]
  constructor
  · calc (5.6703e-8 : ℝ) < 3.141592 ^ 5 * (2 * 1.380649e-23 ^ 4 / (15 * 6.62607015e-34 ^ 3 * 299792458 ^ 2)) := by norm_num
      _ < _ := mul_lt_mul_of_pos_right c1 k
  · calc Real.pi ^ 5 * (2 * 1.380649e-23 ^ 4 / (15 * 6.62607015e-34 ^ 3 * 299792458 ^ 2))
        < 3.141593 ^ 5 * (2 * 1.380649e-23 ^ 4 / (15 * 6.62607015e-34 ^ 3 * 299792458 ^ 2)) := mul_lt_mul_of_pos_right c2 k
      _ < 5.6704e-8 := by norm_num

theorem sigma_within_error_bar : (pm 5.66967 0.00076).mem (sigma * 1e8) := by
  obtain ⟨a, b⟩ := sigma_value
  constructor
  · show (5.66967 : ℝ) - 0.00076 ≤ _; linarith
  · show _ ≤ (5.66967 : ℝ) + 0.00076; linarith

theorem sigma_from_density (k h' c' p : ℝ) (hh : h' ≠ 0) (hc : c' ≠ 0) :
    c' / 4 * (8 * p * k ^ 4 / (h' ^ 3 * c' ^ 3)) * (p ^ 4 / 15) = 2 * p ^ 5 * k ^ 4 / (15 * h' ^ 3 * c' ^ 2) := by
  first | (field_simp; done) | (field_simp; ring1)

/-- (1/T) u' = (4/3)(u'/T − u/T²) gives T u' = 4 u -/
theorem boltzmann_step (T u du : ℝ) (hT : T ≠ 0) (h : du / T = 4 / 3 * (du / T - u / T ^ 2)) : T * du = 4 * u := by
  have h1 : du / T * T ^ 2 = T * du := by field_simp
  have h2 : u / T ^ 2 * T ^ 2 = u := by field_simp
  have h3 : du / T * T ^ 2 = 4 / 3 * (du / T * T ^ 2 - u / T ^ 2 * T ^ 2) := by
    calc du / T * T ^ 2 = 4 / 3 * (du / T - u / T ^ 2) * T ^ 2 := by rw [← h]
      _ = _ := by ring
  rw [h1, h2] at h3
  linarith

theorem fourth_power_solves (a T : ℝ) : HasDerivAt (fun x : ℝ => a * x ^ 4) (a * (4 * T ^ 3)) T ∧ T * (a * (4 * T ^ 3)) = 4 * (a * T ^ 4) := by
  constructor
  · have h := (hasDerivAt_pow 4 T).const_mul a
    convert h using 1
  · ring

theorem angle_average (t : ℝ) : HasDerivAt (fun x => Real.sin x * Real.sin x / 4) (Real.cos t * (1 / 2 * Real.sin t)) t := by
  have h := ((Real.hasDerivAt_sin t).mul (Real.hasDerivAt_sin t)).div_const 4
  convert h using 1
  ring

theorem zeta_four : riemannZeta 4 = (Real.pi : ℂ) ^ 4 / 90 := riemannZeta_four

theorem person : (139 : ℝ) < 0.98 * 5.670e-8 * 1.8 * (306 ^ 4 - 293 ^ 4) ∧ (0.98 : ℝ) * 5.670e-8 * 1.8 * (306 ^ 4 - 293 ^ 4) < 141 := by
  constructor <;> norm_num

/-- square metres -/
theorem filament : (0.48e-4 : ℝ) < 60 / (0.35 * 5.670e-8 * 2800 ^ 4) ∧ (60 : ℝ) / (0.35 * 5.670e-8 * 2800 ^ 4) < 0.50e-4 := by
  constructor <;> norm_num

/-- T⁴ of the Sun lies between 5771⁴ and 5773⁴ -/
theorem sun_fourth_power : (5771 : ℝ) ^ 4 < 1361 * (1.495978707e11 / 6.957e8) ^ 2 / 5.670374e-8 ∧
    (1361 : ℝ) * (1.495978707e11 / 6.957e8) ^ 2 / 5.670374e-8 < 5773 ^ 4 := by constructor <;> norm_num

theorem sirius : (1.69 : ℝ) ^ 2 < 25.4 * (5772 / 9940) ^ 4 ∧ (25.4 : ℝ) * (5772 / 9940) ^ 4 < 1.71 ^ 2 := by constructor <;> norm_num

theorem bare_earth : (254 : ℝ) ^ 4 < 1361 * 0.7 / 4 / 5.670374e-8 ∧ (1361 : ℝ) * 0.7 / 4 / 5.670374e-8 < 255 ^ 4 := by constructor <;> norm_num

theorem one_layer : (302 : ℝ) ^ 4 < 2 * (1361 * 0.7 / 4) / 5.670374e-8 ∧ (2 : ℝ) * (1361 * 0.7 / 4) / 5.670374e-8 < 303 ^ 4 := by constructor <;> norm_num

theorem tyndall : (11.5 : ℝ) < (1473 / 798) ^ 4 ∧ (1473 / 798 : ℝ) ^ 4 < 11.7 := by constructor <;> norm_num

theorem sensitivity : (3.7 : ℝ) < 4 * 5.670374e-8 * 255 ^ 3 ∧ (4 : ℝ) * 5.670374e-8 * 255 ^ 3 < 3.8 := by constructor <;> norm_num

end

end WikiPhysics.StefanBoltzmannBasics
