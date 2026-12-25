import WikiPhysics.Basic

/-!
# Bottom eta meson η_b (מזון אטה תחתון)

Experimental inputs (axioms), PDG:
* `M(η_b(1S)) = 9398.7 ± 2.0 MeV`;
* `M(Υ(1S)) = 9460.40 ± 0.10 MeV` (0.09 ± 0.04 combined).

Theory input: the lattice-NRQCD prediction of Meinel (2010) for the hyperfine
splitting, `60.3 ± 7.7 MeV` (errors 5.5, 5.0, 2.1 combined in quadrature). It is a
number from a lattice calculation, taken as input — Lean does not compute it.

Checks:
* `hfs_within_error_bar`: every measured splitting `M(Υ) − M(η_b)` allowed by
  the PDG bars (59.6–63.8 MeV) lies inside the lattice bar;
* `pnrqcd_2004_excluded`: it lies above the 2004 resummed-perturbative prediction
  `39 ± 14.2 MeV` (11 and +9 combined; honest: an older prediction that the
  data excluded at 1σ);
* exact: the Coulomb coefficient `(32/72) C_F³ = C_F⁴/3 = 256/243` with `C_F = 4/3`;
* the BaBar photon energy `(10355.2² − 9388.9²)/(2·10355.2)` between 921.2 and
  921.3 MeV;
* the lowest-order ratio `Γ(γγ)/Γ(gg) = 9 e_b⁴ α² / (2 α_s²)` with
  `e_b = −1/3`, `α = 1/137.036`, `α_s = 0.22`, between 6.0e-5 and 6.2e-5.
-/

namespace WikiPhysics.BottomEtaMeson

open WikiPhysics

def etab_bar : Bar := pm 9398.7 2.0
def ups_bar : Bar := pm 9460.40 0.10
axiom M_etab : ℝ
axiom M_etab_in : etab_bar.mem M_etab
axiom M_ups : ℝ
axiom M_ups_in : ups_bar.mem M_ups

def lattice_bar : Bar := pm 60.3 7.7
def pnrqcd_bar : Bar := pm 39 14.2

theorem hfs_within_error_bar : lattice_bar.mem (M_ups - M_etab) := by
  obtain ⟨a, b⟩ := M_etab_in; obtain ⟨c, d⟩ := M_ups_in
  simp only [etab_bar, ups_bar, lattice_bar, pm] at *
  constructor <;> linarith

theorem pnrqcd_2004_excluded : pnrqcd_bar.hi < M_ups - M_etab := by
  obtain ⟨a, b⟩ := M_etab_in; obtain ⟨c, d⟩ := M_ups_in
  simp only [etab_bar, ups_bar, pnrqcd_bar, pm] at *
  linarith

theorem coulomb_coeff : (32 / 72 : ℝ) * (4 / 3) ^ 3 = (4 / 3) ^ 4 / 3 ∧
    ((4:ℝ) / 3) ^ 4 / 3 = 256 / 243 := by norm_num

theorem babar_photon :
    (921.2:ℝ) < (10355.2 ^ 2 - 9388.9 ^ 2) / (2 * 10355.2) ∧
    (10355.2 ^ 2 - 9388.9 ^ 2) / (2 * 10355.2) < (921.3:ℝ) := by
  constructor <;> norm_num

theorem gamma_gamma_ratio :
    (6.0e-5:ℝ) < 9 * (1 / 3) ^ 4 * (1 / 137.036) ^ 2 / (2 * 0.22 ^ 2) ∧
    9 * (1 / 3) ^ 4 * (1 / 137.036) ^ 2 / (2 * 0.22 ^ 2) < (6.2e-5:ℝ) := by
  constructor <;> norm_num

end WikiPhysics.BottomEtaMeson
