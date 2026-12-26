import WikiPhysics.Basic

/-!
# Wave propagation (התפשטות גלים)

Exact derivations:
* `dalembert_first`, `dalembert_second`: for `u(x,t) = F(x − vt)` with `F' = F₁`, `F₁' = F₂`,
  `∂u/∂t = −vF₁`, `∂²u/∂t² = v²F₂`, while `∂²u/∂x² = F₂` (`dalembert_space`), so
  `u_tt = v² u_xx`;
* `deep_water_group`: for `ω(k) = √(gk)`, `dω/dk = √g/(2√k)`, i.e. `v_g = v_p/2`
  (`group_half_phase`);
* `impedance_energy`: `R + T = 1` for `R = ((Z₂−Z₁)/(Z₂+Z₁))²`, `T = 4Z₁Z₂/(Z₁+Z₂)²`.

Numbers:
* `string_speed`: `√(70/4·10⁻⁴) ∈ (418.3, 418.4)` m/s; `string_fundamental`: `v/(2·0.65) ∈ (321.7, 321.9)` Hz;
* `sound_speed_th`: `√(γRT/M)` for γ = 1.4, T = 293.15 K, M = 0.02897 kg/mol lies in (343.1, 343.3) m/s;
* `point_source`: `1/(4π·10²) ∈ (7.95, 7.97)×10⁻⁴` W/m²;
* `fiber_loss`: 20 dB is a factor `10⁻²`;
* `air_water`: `T = 4·413·1.48e6/(413+1.48e6)² ∈ (1.11, 1.12)×10⁻³`;
* `radio_horizon`: `√(2Rh)` for R = 6371 km, h = 100 m lies in (35.6, 35.8) km.

Experiment (one axiom):
* `c_air`: the speed of sound in dry air at 20 °C, 343.2 m/s (handbook value, from memory);
  the bar `[342.5, 344.0]` m/s is **ours**. `sound_within_error_bar`: the ideal-gas value lies
  inside it.
-/

namespace WikiPhysics.WavePropagation

noncomputable section

theorem dalembert_first (F F1 : ℝ → ℝ) (hF : ∀ s, HasDerivAt F (F1 s) s) (x v t : ℝ) :
    HasDerivAt (fun τ => F (x - v * τ)) (F1 (x - v * t) * (-v)) t := by
  have hlin : HasDerivAt (fun τ : ℝ => x - v * τ) (-v) t := by
    simpa using ((hasDerivAt_id' t).const_mul v).const_sub x
  exact (hF (x - v * t)).comp t hlin

theorem dalembert_second (F1 F2 : ℝ → ℝ) (hF1 : ∀ s, HasDerivAt F1 (F2 s) s) (x v t : ℝ) :
    HasDerivAt (fun τ => F1 (x - v * τ) * (-v)) (v ^ 2 * F2 (x - v * t)) t := by
  have hlin : HasDerivAt (fun τ : ℝ => x - v * τ) (-v) t := by
    simpa using ((hasDerivAt_id' t).const_mul v).const_sub x
  have h := ((hF1 (x - v * t)).comp t hlin).mul_const (-v)
  convert h using 1
  ring

theorem dalembert_space (F F1 F2 : ℝ → ℝ) (hF : ∀ s, HasDerivAt F (F1 s) s)
    (hF1 : ∀ s, HasDerivAt F1 (F2 s) s) (x v t : ℝ) :
    HasDerivAt (fun y => F (y - v * t)) (F1 (x - v * t)) x ∧
    HasDerivAt (fun y => F1 (y - v * t)) (F2 (x - v * t)) x := by
  have hlin : HasDerivAt (fun y : ℝ => y - v * t) 1 x := by
    simpa using (hasDerivAt_id' x).sub_const (v * t)
  constructor
  · simpa using (hF (x - v * t)).comp x hlin
  · simpa using (hF1 (x - v * t)).comp x hlin

theorem deep_water_group (g k : ℝ) (hg : 0 < g) (hk : 0 < k) :
    HasDerivAt (fun q => Real.sqrt (g * q)) (g / (2 * Real.sqrt (g * k))) k := by
  have h1 : HasDerivAt (fun q => g * q) g k := by simpa using (hasDerivAt_id' k).const_mul g
  have hpos : g * k ≠ 0 := (mul_pos hg hk).ne'
  have h2 := h1.sqrt hpos
  convert h2 using 1

theorem group_half_phase (g k : ℝ) (hg : 0 < g) (hk : 0 < k) :
    g / (2 * Real.sqrt (g * k)) = (Real.sqrt (g * k) / k) / 2 := by
  have hs : Real.sqrt (g * k) ^ 2 = g * k := Real.sq_sqrt (by positivity)
  have hs0 : 0 < Real.sqrt (g * k) := Real.sqrt_pos.mpr (by positivity)
  have hk0 : k ≠ 0 := hk.ne'
  have hs1 : Real.sqrt (g * k) ≠ 0 := hs0.ne'
  field_simp
  nlinarith [hs]

theorem impedance_energy (Z1 Z2 : ℝ) (h1 : 0 < Z1) (h2 : 0 < Z2) :
    ((Z2 - Z1) / (Z2 + Z1)) ^ 2 + 4 * Z1 * Z2 / (Z1 + Z2) ^ 2 = 1 := by
  have h : Z1 + Z2 ≠ 0 := by positivity
  have h' : Z2 + Z1 ≠ 0 := by positivity
  first | (field_simp; ring) | field_simp

theorem string_speed : (418.3 : ℝ) < Real.sqrt (70 / 4e-4) ∧ Real.sqrt (70 / 4e-4) < 418.4 := by
  constructor
  · exact (Real.lt_sqrt (by norm_num)).mpr (by norm_num)
  · exact (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)

theorem string_fundamental : (321.7 : ℝ) < Real.sqrt (70 / 4e-4) / (2 * 0.65) ∧
    Real.sqrt (70 / 4e-4) / (2 * 0.65) < 321.9 := by
  have h := string_speed
  constructor
  · rw [lt_div_iff₀ (by norm_num)]; linarith [h.1]
  · rw [div_lt_iff₀ (by norm_num)]; linarith [h.2]

/-- Ideal-gas speed of sound in dry air at 20 °C. -/
def c_th : ℝ := Real.sqrt (1.4 * (6.02214076e23 * 1.380649e-23) * 293.15 / 0.02897)

theorem sound_speed_th : (343.1 : ℝ) < c_th ∧ c_th < 343.3 := by
  unfold c_th
  constructor
  · exact (Real.lt_sqrt (by norm_num)).mpr (by norm_num)
  · exact (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)

theorem point_source : (7.95e-4 : ℝ) < 1 / (4 * Real.pi * 10 ^ 2) ∧ 1 / (4 * Real.pi * 10 ^ 2) < 7.97e-4 := by
  have p1 := Real.pi_gt_d4
  have p2 := Real.pi_lt_d4
  have hpos : (0 : ℝ) < 4 * Real.pi * 10 ^ 2 := by positivity
  constructor
  · rw [lt_div_iff₀ hpos]; nlinarith
  · rw [div_lt_iff₀ hpos]; nlinarith

theorem fiber_loss : (10 : ℝ) ^ (-2 : ℤ) = 1 / 100 := by norm_num

theorem air_water : (1.11e-3 : ℝ) < 4 * 413 * 1.48e6 / (413 + 1.48e6) ^ 2 ∧
    (4 : ℝ) * 413 * 1.48e6 / (413 + 1.48e6) ^ 2 < 1.12e-3 := by norm_num

theorem radio_horizon : (35.6e3 : ℝ) < Real.sqrt (2 * 6.371e6 * 100) ∧ Real.sqrt (2 * 6.371e6 * 100) < 35.8e3 := by
  constructor
  · exact (Real.lt_sqrt (by norm_num)).mpr (by norm_num)
  · exact (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)

/-- Measured speed of sound in dry air at 20 °C, m/s. -/
axiom c_air : ℝ
axiom c_air_bar : (342.5 : ℝ) ≤ c_air ∧ c_air ≤ 344.0

theorem sound_within_error_bar : 342.5 ≤ c_th ∧ c_th ≤ 344.0 := by
  have := sound_speed_th
  constructor <;> linarith

end

end WikiPhysics.WavePropagation
