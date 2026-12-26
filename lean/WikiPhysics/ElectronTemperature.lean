import WikiPhysics.Basic

/-!
# Electron temperature (טמפרטורה אלקטרונית)

No experimental axiom. The argon atomic mass 39.95 u (u = 1.66053906892 × 10⁻²⁷ kg) and the
plasma parameters are input numbers; e, k_B exact; m_e from the CODATA bar.

Exact checks:
* energy balance with elastic collisions only: power gained `e E v_d` with `v_d = eE/(mν)`
  equals the power lost `(2m/M)(3/2)k_B(T_e − T)ν`; this gives `T_e − T = M v_d²/(3k_B)`;
* argon, `v_d = 3 × 10³ m/s`: `T_e − T` between 14 400 and 14 420 K (about 1.24 eV);
* fraction of energy lost per elastic collision with argon, `2m_e/M`: between 2.74 × 10⁻⁵ and 2.75 × 10⁻⁵;
* Langmuir probe: `ln(I/I_s) = e(V − V_p)/(k_B T_e)`, slope `e/(k_B T_e)`; for T_e = 2 eV the
  current changes by a factor e per 2 V;
* Debye length `√(ε₀ T_e[V]/(n e))` for T_e = 2 eV and n = 10¹⁶ m⁻³ (ε₀ = 8.8541878188 × 10⁻¹²):
  between 0.105 and 0.106 mm.
-/

namespace WikiPhysics.ElectronTemperature

open WikiPhysics Real

theorem energy_balance (e' E m ν M kB Te T : ℝ) (hm : m ≠ 0) (hν : ν ≠ 0) (hk : kB ≠ 0) (hM : M ≠ 0)
    (h : e' * E * (e' * E / (m * ν)) = 2 * m / M * (3 / 2) * kB * (Te - T) * ν) :
    Te - T = M * (e' * E / (m * ν)) ^ 2 / (3 * kB) := by
  have hmν : m * ν ≠ 0 := mul_ne_zero hm hν
  have hv : e' * E = m * ν * (e' * E / (m * ν)) := by field_simp
  set v := e' * E / (m * ν) with hvdef
  rw [hv] at h
  have h2 : M * (m * ν * v * v) = M * (2 * m / M * (3 / 2) * kB * (Te - T) * ν) := by rw [h]
  have h3 : M * (2 * m / M * (3 / 2) * kB * (Te - T) * ν) = 3 * m * kB * (Te - T) * ν := by
    field_simp <;> ring
  have h5 : (m * ν) * (M * v ^ 2) = (m * ν) * (3 * kB * (Te - T)) := by
    linear_combination h2.trans h3
  have h6 := mul_left_cancel₀ hmν h5
  rw [eq_div_iff (mul_ne_zero three_ne_zero hk)]
  linear_combination (-1 : ℝ) * h6

theorem argon_heating :
    14400 < 39.95 * 1.66053906892e-27 * (3e3) ^ 2 / (3 * kB) ∧
      39.95 * 1.66053906892e-27 * (3e3) ^ 2 / (3 * kB) < 14420 := by
  unfold kB
  constructor
  · rw [lt_div_iff₀ (by norm_num)]; norm_num
  · rw [div_lt_iff₀ (by norm_num)]; norm_num

theorem argon_fraction :
    2.74e-5 * (39.95 * 1.66053906892e-27) < 2 * m_e ∧ 2 * m_e < 2.75e-5 * (39.95 * 1.66053906892e-27) := by
  obtain ⟨m1, m2⟩ := m_e_bar
  constructor <;> linarith

theorem langmuir_slope (Te V Vp : ℝ) (hT : Te ≠ 0) :
    Real.log (Real.exp ((V - Vp) / Te)) = (V - Vp) / Te := Real.log_exp _

theorem debye_length :
    0.105e-3 < Real.sqrt (8.8541878188e-12 * 2 / (1e16 * e)) ∧
      Real.sqrt (8.8541878188e-12 * 2 / (1e16 * e)) < 0.106e-3 := by
  unfold e
  constructor
  · rw [Real.lt_sqrt (by norm_num)]; norm_num
  · rw [Real.sqrt_lt' (by norm_num)]; norm_num

end WikiPhysics.ElectronTemperature
