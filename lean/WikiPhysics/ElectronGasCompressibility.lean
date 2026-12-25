import WikiPhysics.Basic

/-!
# Compressibility of the electron gas (דחיסות גז האלקטרונים)

Experimental axiom: the bulk modulus of sodium, `B = 6.42 GPa` (tabulated,
low temperature), with **our** bar `± 5%` (`[6.10, 6.74]`).

Honest outcome: the free-electron value `B = (2/3) n E_F = 9.17 GPa`
(`free_excluded`) and the Hartree–Fock value `0.348 · 9.17 = 3.19 GPa`
(`hf_excluded`) are **both outside** the bar, on opposite sides
(`bracketed`): exchange over-corrects, correlation and ion cores are missing.

Theory checks:
* `pressure_from_energy`: for `E = c V^{-2/3}`, `−dE/dV = (2/3) E / V`
  (as a derivative identity at `V > 0`);
* `bulk_from_pressure`: `p ∝ V^{-5/3}` gives `B = (5/3) p`, so with `p = (2/5) n E_F`,
  `B = (2/3) n E_F`;
* `hf_ratio_na`: `1 − 0.166·3.93 ∈ (0.347, 0.349)`;
* `hf_instability`: `1 − 0.166 r_s < 0` for `r_s > 6.03`.
-/

namespace WikiPhysics.ElectronGasCompressibility

axiom BNa : ℝ
axiom BNa_bounds : 6.10 ≤ BNa ∧ BNa ≤ 6.74

/-- Free-electron bulk modulus of Na in GPa: (2/3)·n·E_F with n = 2.65e28 m⁻³,
E_F = 3.24 eV. -/
noncomputable def Bfree : ℝ := 2 / 3 * 2.65e28 * (3.24 * 1.602176634e-19) / 1e9

theorem Bfree_bounds : 9.16 < Bfree ∧ Bfree < 9.18 := by
  unfold Bfree; constructor <;> norm_num

theorem free_excluded : BNa < Bfree := by
  have := Bfree_bounds; have := BNa_bounds; linarith

theorem hf_excluded : (1 - 0.166 * 3.93) * Bfree < BNa := by
  have := Bfree_bounds; have := BNa_bounds; nlinarith

theorem bracketed : (1 - 0.166 * 3.93) * Bfree < BNa ∧ BNa < Bfree :=
  ⟨hf_excluded, free_excluded⟩

theorem bulk_from_pressure (n EF : ℝ) : 5 / 3 * (2 / 5 * n * EF) = 2 / 3 * n * EF := by ring

theorem pressure_from_energy (c V : ℝ) (hV : 0 < V) :
    HasDerivAt (fun W => c * W ^ (-(2 : ℝ) / 3)) (-(2 / 3) * (c * V ^ (-(2 : ℝ) / 3)) / V) V := by
  have h := ((Real.hasDerivAt_rpow_const (p := -(2 : ℝ) / 3) (Or.inl hV.ne')).const_mul c)
  convert h using 1
  have : V ^ (-(2 : ℝ) / 3 - 1) = V ^ (-(2 : ℝ) / 3) / V := by
    rw [Real.rpow_sub hV, Real.rpow_one]
  rw [this]; ring

theorem hf_ratio_na : 0.347 < (1 - 0.166 * 3.93 : ℝ) ∧ (1 - 0.166 * 3.93 : ℝ) < 0.349 := by
  norm_num

theorem hf_instability (rs : ℝ) (h : 6.03 < rs) : 1 - 0.166 * rs < 0 := by linarith

end WikiPhysics.ElectronGasCompressibility
