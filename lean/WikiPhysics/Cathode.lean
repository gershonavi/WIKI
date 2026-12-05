import WikiPhysics.Basic

/-!
# קתודה — electrochemistry and thermionic emission numbers

* Daniell cell: `E = E°(Cu²⁺/Cu) − E°(Zn²⁺/Zn) ≈ 1.10 V` (standard potentials as measured axioms);
* Faraday's law at the cathode: copper deposited by 1 A for 1 h, `m = M I t/(zF)` with
  `F = e N_A` exact: about 1.185 g;
* Richardson–Dushman: raising a tungsten cathode (φ = 4.54 eV) from 1673 K (1400 °C) to 2500 K
  multiplies the Boltzmann factor by more than 20 000 — so 1400 °C is far too cold for a bright emitter.
-/

namespace WikiPhysics.Cathode
open WikiPhysics

/-- Standard reduction potentials (V), measured. -/
axiom E_Cu : ℝ
axiom E_Cu_bar : (pm 0.340 0.002).mem E_Cu
axiom E_Zn : ℝ
axiom E_Zn_bar : (pm (-0.762) 0.002).mem E_Zn

/-- The Daniell cell voltage (copper is the cathode, zinc the anode): between 1.098 and 1.106 V. -/
theorem daniell : 1.098 ≤ E_Cu - E_Zn ∧ E_Cu - E_Zn ≤ 1.106 := by
  obtain ⟨a, b⟩ := E_Cu_bar
  obtain ⟨c, d⟩ := E_Zn_bar
  simp only [pm] at a b c d
  constructor <;> linarith

/-- The Faraday constant `F = e N_A` (exact): 96 485.332 12… C/mol. -/
theorem faraday : 96485.33 < e * NA ∧ e * NA < 96485.34 := by
  unfold e NA; constructor <;> norm_num

/-- Copper (63.546 g/mol, z = 2) plated by 1 A for 3600 s: between 1.185 and 1.186 g. -/
theorem copper_plating : 1.185 < 63.546 * (1 * 3600) / (2 * (e * NA)) ∧
    63.546 * (1 * 3600) / (2 * (e * NA)) < 1.186 := by
  unfold e NA; constructor <;> norm_num

/-- Exponent of the Boltzmann-factor ratio for tungsten between 1673 K and 2500 K:
`(φ e / k_B)(1/1673 − 1/2500) > 10`. -/
theorem tungsten_exponent : 10 < 4.54 * (e / kB) * (1 / 1673 - 1 / 2500) := by
  unfold e kB; norm_num

/-- Hence the emission increases by a factor `> e¹⁰ > 20 000` (before the `T²` factor). -/
theorem tungsten_gain : 20000 < Real.exp (4.54 * (e / kB) * (1 / 1673 - 1 / 2500)) := by
  have h2 : Real.exp 10 < Real.exp (4.54 * (e / kB) * (1 / 1673 - 1 / 2500)) :=
    Real.exp_lt_exp.mpr tungsten_exponent
  have h3 : Real.exp 10 = Real.exp 1 ^ 10 := by
    rw [← Real.exp_nat_mul]; norm_num
  have h4 := Real.exp_one_gt_d9
  have h5 : (2.7182818283 : ℝ) ^ 10 < Real.exp 1 ^ 10 :=
    pow_lt_pow_left₀ h4 (by norm_num) (by norm_num)
  have h6 : (20000 : ℝ) < 2.7182818283 ^ 10 := by norm_num
  linarith

/-- `φ/kT` itself: about 31.5 at 1673 K and 21.1 at 2500 K. -/
theorem tungsten_phi_over_kT : 31.4 < 4.54 * (e / kB) / 1673 ∧ 4.54 * (e / kB) / 1673 < 31.6 ∧
    21.0 < 4.54 * (e / kB) / 2500 ∧ 4.54 * (e / kB) / 2500 < 21.1 := by
  unfold e kB; refine ⟨?_, ?_, ?_, ?_⟩ <;> norm_num

end WikiPhysics.Cathode
