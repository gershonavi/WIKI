import WikiPhysics.Basic

/-!
# Hot charge carriers (נושאי מטען חמים)

No experimental axiom. The GaAs mobility 0.85 m²/(V s), energy relaxation time 1 ps and the
Gunn-diode length 10 µm are input numbers.

Exact checks:
* energy balance `e μ E² = (3/2) k_B (T_e − T)/τ_E` gives `T_e − T = (2/3) e μ τ_E E²/k_B`;
  for GaAs at 1 kV/cm this is between 65.7 and 65.8 K (e, k_B exact);
* Shockley's acoustic-phonon result: `x = T_e/T = ½(1 + √(1 + (3π/8) s²))` solves
  `x(x − 1) = (3π/32) s²`, with `s = μ₀E/u`;
* impact-ionization threshold for parabolic bands, `E_th = E_g (1 + 2r)/(1 + r)` with `r = m_e/m_h`,
  equals `(3/2) E_g` for equal masses; for Si (E_g = 1.12 eV) that is 1.68 eV;
* Gunn oscillation frequency `v/L` for 10⁵ m/s and 10 µm: 10 GHz.
-/

namespace WikiPhysics.HotCarriers

open WikiPhysics Real

theorem energy_balance (e' μ E kB Te T τ : ℝ) (hk : kB ≠ 0) (hτ : τ ≠ 0)
    (h : e' * μ * E ^ 2 = 3 / 2 * kB * (Te - T) / τ) :
    Te - T = 2 / 3 * e' * μ * τ * E ^ 2 / kB := by
  have h2 : 3 / 2 * kB * (Te - T) = e' * μ * E ^ 2 * τ := by
    rw [h]; field_simp
  rw [eq_div_iff hk]
  linear_combination (2 / 3 : ℝ) * h2

theorem gaas_heating :
    65.7 < 2 / 3 * e * 0.85 * 1e-12 * (1e5) ^ 2 / kB ∧
      2 / 3 * e * 0.85 * 1e-12 * (1e5) ^ 2 / kB < 65.8 := by
  unfold e kB
  constructor
  · rw [lt_div_iff₀ (by norm_num)]; norm_num
  · rw [div_lt_iff₀ (by norm_num)]; norm_num

theorem shockley (s : ℝ) :
    (1 + Real.sqrt (1 + 3 * π / 8 * s ^ 2)) / 2 * ((1 + Real.sqrt (1 + 3 * π / 8 * s ^ 2)) / 2 - 1) =
      3 * π / 32 * s ^ 2 := by
  have hpos : 0 ≤ 1 + 3 * π / 8 * s ^ 2 := by positivity
  have hsq := Real.sq_sqrt hpos
  linear_combination hsq / 4

theorem impact_threshold_equal_masses (Eg : ℝ) : Eg * (1 + 2 * 1) / (1 + 1) = 3 / 2 * Eg := by ring

theorem silicon_threshold : (3 : ℝ) / 2 * 1.12 = 1.68 := by norm_num

theorem gunn_frequency : (1e5 : ℝ) / 10e-6 = 1e10 := by norm_num

end WikiPhysics.HotCarriers
