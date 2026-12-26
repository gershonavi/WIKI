import WikiPhysics.Basic

/-!
# Electroacoustic analogies (אנלוגיות אלקטרו-אקוסטיות)

**No experimental axiom.** The analogies are an exact mathematical correspondence between
equations; the article's numbers are design examples, not measurements. Proved here:
* the mechanical and electrical oscillators have the same natural frequency and Q when
  m ↔ L, C_m ↔ C, r_m ↔ R (`same_omega_sq`, `same_Q_sq`);
* the input impedance of an electrodynamic transducer, `Z_in = Z_e + (Bl)²/Z_m`, follows from
  `V = Z_e i + Bl v` and `Bl i = Z_m v` (`motional_impedance`, with real impedances for brevity);
* the gyrator: the electrical images L' = (Bl)² C_m and C' = m/(Bl)² have L'C' = m C_m;
* the Helmholtz product M_A C_A = V l/(S c²), and the 1-litre bottle resonates between
  119 and 121 Hz (using `Real.pi_gt_d4`, `Real.pi_lt_d4`);
* the loudspeaker peak 6 + 7²/1 = 55 Ω.
-/

namespace WikiPhysics.ElectroacousticAnalogies

theorem same_omega_sq (m Cm : ℝ) (hm : m ≠ 0) (hC : Cm ≠ 0) :
    (1 / Cm) / m = 1 / (m * Cm) := by
  first
  | (field_simp; ring)
  | field_simp

theorem same_Q_sq (m Cm rm L C R : ℝ) (hL : L = m) (hC : C = Cm) (hR : R = rm) :
    (L / C) / R ^ 2 = (m / Cm) / rm ^ 2 := by
  subst hL hC hR; rfl

theorem motional_impedance (V i v Ze Zm Bl : ℝ) (hi : i ≠ 0) (hZ : Zm ≠ 0)
    (helec : V = Ze * i + Bl * v) (hmech : Bl * i = Zm * v) :
    V / i = Ze + Bl ^ 2 / Zm := by
  have hv : v = Bl * i / Zm := by
    rw [eq_div_iff hZ, hmech]; ring
  rw [helec, hv]
  first
  | (field_simp; ring)
  | field_simp

theorem gyrator_product (Bl m Cm : ℝ) (hB : Bl ≠ 0) :
    (Bl ^ 2 * Cm) * (m / Bl ^ 2) = m * Cm := by
  first
  | (field_simp; ring)
  | field_simp

theorem helmholtz_product (ρ l S V c : ℝ) (hρ : ρ ≠ 0) (hS : S ≠ 0) (hc : c ≠ 0) :
    (ρ * l / S) * (V / (ρ * c ^ 2)) = V * l / (S * c ^ 2) := by
  first
  | (field_simp; ring)
  | field_simp

/-- f₀² = S c²/(4π² V l') with S = π a², a = 0.01 m: f₀² = a² c²/(4π V l'). -/
theorem bottle_frequency :
    (119:ℝ) ^ 2 < 1e-4 * 343 ^ 2 / (4 * Real.pi * 1e-3 * 0.065) ∧
    1e-4 * 343 ^ 2 / (4 * Real.pi * 1e-3 * 0.065) < (121:ℝ) ^ 2 := by
  have h1 := Real.pi_gt_d4
  have h2 := Real.pi_lt_d4
  have hpos : (0:ℝ) < 4 * Real.pi * 1e-3 * 0.065 := by positivity
  constructor
  · rw [lt_div_iff₀ hpos]; nlinarith
  · rw [div_lt_iff₀ hpos]; nlinarith

theorem speaker_peak : (6:ℝ) + 7 ^ 2 / 1 = 55 := by norm_num

end WikiPhysics.ElectroacousticAnalogies
