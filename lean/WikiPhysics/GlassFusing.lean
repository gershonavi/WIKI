import WikiPhysics.Basic

/-!
# Glass fusing — viscosity fixpoints, compatibility stress and annealing

* Experimental axiom: the strain point of NIST SRM 717a (borosilicate viscosity standard),
  470 ± 9 °C. Honest note: on the certificate this is an *information* value (95 % interval),
  not a certified one; the certified values are the high-temperature viscosities
  log₁₀η = 1, 2, 3, 4 (poise) at 1555, 1256, 1065, 932 °C.
* Within: a Vogel–Fulcher–Tammann curve log₁₀η = A + B/(T − T₀) with A = −2.586,
  B = 4893.3 °C, T₀ = 189.0 °C, fitted to the certified points at 1256, 1065 and 932 °C,
  extrapolated to 10^14.5 poise, gives 475.4 °C — an independent extrapolation over ten
  decades of viscosity that lands inside the bar.
* Excluded: an Arrhenius (log η linear in 1/T) fit through the same certified points
  (≈ 297 °C), the annealing point 513 °C, and the strain point of SRM 709 lead glass (311 °C).
* Calculations: the VFT fit reproduces the certified points; residual stress in a fused
  bilayer with Δα = 0.6 × 10⁻⁶ /K (12.1 MPa); its optical retardation in a polariscope
  (≈ 196 nm through 6 mm); the Maxwell relaxation time at the annealing point (≈ 35 s);
  the centre-to-surface temperature difference during an anneal cool of 6 mm and 19 mm pieces.
-/

namespace WikiPhysics.GlassFusing

axiom strainPoint717a : ℝ
axiom nist_strain_point : (pm 470 9).mem strainPoint717a

/-- VFT temperature for log₁₀η = 14.5 poise. -/
theorem vft_strain_point_within_error_bar :
    (pm 470 9).mem ((189.0 : ℝ) + 4893.3 / (14.5 + 2.586)) := by
  unfold pm Bar.mem; constructor <;> norm_num

theorem vft_reproduces_certified :
    |(-2.586 : ℝ) + 4893.3 / (1256 - 189) - 2| < 0.01 ∧
      |(-2.586 : ℝ) + 4893.3 / (1065 - 189) - 3| < 0.01 ∧
      |(-2.586 : ℝ) + 4893.3 / (932 - 189) - 4| < 0.01 := by
  refine ⟨?_, ?_, ?_⟩ <;> rw [abs_lt] <;> constructor <;> norm_num

/-- Arrhenius fit through (1256 °C, 2) and (932 °C, 4): log η = −5.4394 + 11376/T[K]. -/
theorem arrhenius_excluded : ¬ (pm 470 9).mem ((11376 : ℝ) / (14.5 + 5.4394) - 273.15) := by
  unfold pm Bar.mem; rintro ⟨h, _⟩; norm_num at h

theorem annealing_point_excluded : ¬ (pm 470 9).mem (513 : ℝ) := by
  unfold pm Bar.mem; rintro ⟨_, h⟩; norm_num at h

theorem lead_glass_strain_excluded : ¬ (pm 470 9).mem (311 : ℝ) := by
  unfold pm Bar.mem; rintro ⟨h, _⟩; norm_num at h

/-- σ = E Δα ΔT / (2(1−ν)), E = 70 GPa, Δα = 0.6e-6 /K, ΔT = 450 K, ν = 0.22 (Pa). -/
theorem mismatch_stress :
    (12.1e6 : ℝ) < 70e9 * 0.6e-6 * 450 / (2 * (1 - 0.22)) ∧
      (70e9 : ℝ) * 0.6e-6 * 450 / (2 * (1 - 0.22)) < 12.2e6 := by
  constructor <;> norm_num

/-- Retardation δ = C σ t, C = 2.7 brewster, σ = 12.1 MPa, t = 6 mm (metres). -/
theorem polariscope_retardation :
    (1.9e-7 : ℝ) < 2.7e-12 * 12.1e6 * 6e-3 ∧ (2.7e-12 : ℝ) * 12.1e6 * 6e-3 < 2.0e-7 := by
  constructor <;> norm_num

/-- Maxwell time η/G at the annealing point, η = 10¹² Pa·s, G = E/(2(1+ν)). -/
theorem maxwell_time_annealing :
    (34 : ℝ) < 1e12 / (70e9 / (2 * 1.22)) ∧ (1e12 : ℝ) / (70e9 / (2 * 1.22)) < 35 := by
  constructor <;> norm_num

/-- ΔT = q L² / (2 κ), κ = k/(ρ c) = 1/(2500·840). 6 mm at 83 °C/h, 19 mm at 18 °C/h. -/
theorem anneal_gradient :
    (0.87 : ℝ) < (83 / 3600) * (6e-3) ^ 2 / (2 * (1 / (2500 * 840))) ∧
      (83 / 3600 : ℝ) * (6e-3) ^ 2 / (2 * (1 / (2500 * 840))) < 0.88 ∧
      (1.89 : ℝ) < (18 / 3600) * (19e-3) ^ 2 / (2 * (1 / (2500 * 840))) ∧
      (18 / 3600 : ℝ) * (19e-3) ^ 2 / (2 * (1 / (2500 * 840))) < 1.90 := by
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩

end WikiPhysics.GlassFusing
