import WikiPhysics.Basic

/-!
# QCD matter (חומר QCD)

Experimental axiom: the chiral pseudo-critical temperature from lattice QCD,
T_pc = 156.5 ± 1.5 MeV (HotQCD, Phys. Lett. B 795 (2019) 15).

* In kelvin: T_pc / k_B is between 1.816·10¹² and 1.817·10¹² K.
* Degrees of freedom: pion gas g = 3; QGP with u,d: 16 + (7/8)·24 = 37; with u,d,s: 16 + (7/8)·36 = 47.5.
* Bag model: P_QGP − B = P_π gives T_c⁴ = 90B/(34π²).
  - B^{1/4} = 218 MeV: 155⁴ < T_c⁴ < 158⁴, inside the bar.
  - B^{1/4} = 145 MeV (the original MIT hadron-spectroscopy fit): T_c⁴ < 155⁴, excluded.
* Energy density of a three-flavour Stefan–Boltzmann plasma at T = 200 MeV: between 3254 and 3255 MeV/fm³.
* Nuclear matter: quark chemical potential (939 − 16)/3 MeV, between 307 and 308.
* Free two-flavour quark matter at μ = 400 MeV: baryon density between 0.562 and 0.563 fm⁻³.
-/

namespace WikiPhysics.QCDMatter

/-- Lattice QCD (HotQCD 2019): T_pc in MeV. -/
axiom T_pc : ℝ
axiom T_pc_measured : (pm 156.5 1.5).mem T_pc

def hbarc : ℝ := 197.327
def kB_eV : ℝ := 8.617333262e-5

theorem tpc_kelvin : (1.816e12 : ℝ) < 156.5e6 / kB_eV ∧ 156.5e6 / kB_eV < (1.817e12 : ℝ) := by
  unfold kB_eV; constructor <;> norm_num

theorem dof : (16 : ℝ) + 7 / 8 * (2 * 2 * 3 * 2) = 37 ∧ (16 : ℝ) + 7 / 8 * (2 * 2 * 3 * 3) = 47.5 := by norm_num

lemma pi_sq_bounds : (9.869600 : ℝ) < Real.pi ^ 2 ∧ Real.pi ^ 2 < 9.869605 := by
  have p1 := Real.pi_gt_d6
  have p2 := Real.pi_lt_d6
  have a : (3.141592 : ℝ) ^ 2 < Real.pi ^ 2 := pow_lt_pow_left₀ p1 (by norm_num) (by norm_num)
  have b : Real.pi ^ 2 < (3.141593 : ℝ) ^ 2 := pow_lt_pow_left₀ p2 (by positivity) (by norm_num)
  constructor <;> nlinarith

/-- From a bound on T⁴ to a bound on T (T ≥ 0). -/
lemma lt_of_pow4 {T a : ℝ} (hT : 0 ≤ T) (ha : 0 ≤ a) (h : T ^ 4 < a ^ 4) : T < a := by
  by_contra hc
  push_neg at hc
  have := pow_le_pow_left₀ ha hc 4
  linarith

theorem bag_fit_inside : (155 : ℝ) ^ 4 < 90 * 218 ^ 4 / (34 * Real.pi ^ 2) ∧
    90 * 218 ^ 4 / (34 * Real.pi ^ 2) < (158 : ℝ) ^ 4 := by
  obtain ⟨h1, h2⟩ := pi_sq_bounds
  have hp : (0 : ℝ) < 34 * Real.pi ^ 2 := by positivity
  constructor
  · rw [lt_div_iff₀ hp]; nlinarith
  · rw [div_lt_iff₀ hp]; nlinarith

/-- B^{1/4} = 218 MeV puts the bag-model T_c inside the lattice bar. -/
theorem bag218_within_error_bar (T : ℝ) (hT : 0 ≤ T) (h : T ^ 4 = 90 * 218 ^ 4 / (34 * Real.pi ^ 2)) :
    (pm 156.5 1.5).mem T := by
  obtain ⟨b1, b2⟩ := bag_fit_inside
  have l : (155 : ℝ) < T := lt_of_pow4 (by norm_num) hT (by rw [h]; exact b1)
  have u : T < 158 := lt_of_pow4 hT (by norm_num) (by rw [h]; exact b2)
  constructor
  · show (156.5 : ℝ) - 1.5 ≤ T; linarith
  · show T ≤ (156.5 : ℝ) + 1.5; linarith

/-- The MIT bag constant B^{1/4} = 145 MeV predicts T_c ≈ 104 MeV: excluded by the lattice bar. -/
theorem mit_bag_excluded (T : ℝ) (hT : 0 ≤ T) (h : T ^ 4 = 90 * 145 ^ 4 / (34 * Real.pi ^ 2)) :
    ¬ (pm 156.5 1.5).mem T := by
  obtain ⟨h1, _⟩ := pi_sq_bounds
  have hp : (0 : ℝ) < 34 * Real.pi ^ 2 := by positivity
  have h4 : T ^ 4 < (155 : ℝ) ^ 4 := by
    rw [h, div_lt_iff₀ hp]; nlinarith
  have := lt_of_pow4 hT (by norm_num) h4
  rintro ⟨l, _⟩
  have l' : (156.5 : ℝ) - 1.5 ≤ T := l
  linarith

theorem mit_bag_vs_lattice (T : ℝ) (hT : 0 ≤ T) (h : T ^ 4 = 90 * 145 ^ 4 / (34 * Real.pi ^ 2)) :
    T ≠ T_pc := by
  intro e
  exact mit_bag_excluded T hT h (e ▸ T_pc_measured)

theorem energy_density_200 : (3254 : ℝ) < 47.5 * Real.pi ^ 2 / 30 * 200 ^ 4 / hbarc ^ 3 ∧
    47.5 * Real.pi ^ 2 / 30 * 200 ^ 4 / hbarc ^ 3 < 3255 := by
  obtain ⟨h1, h2⟩ := pi_sq_bounds
  unfold hbarc
  have hp : (0 : ℝ) < (197.327 : ℝ) ^ 3 := by norm_num
  constructor
  · rw [lt_div_iff₀ hp]; nlinarith
  · rw [div_lt_iff₀ hp]; nlinarith

theorem nuclear_mu : (307 : ℝ) < (939 - 16) / 3 ∧ (939 - 16 : ℝ) / 3 < 308 := by norm_num

theorem baryon_density_400 : (0.562 : ℝ) < 2 * 400 ^ 3 / (3 * Real.pi ^ 2 * hbarc ^ 3) ∧
    2 * 400 ^ 3 / (3 * Real.pi ^ 2 * hbarc ^ 3) < 0.563 := by
  obtain ⟨h1, h2⟩ := pi_sq_bounds
  unfold hbarc
  have hp : (0 : ℝ) < 3 * Real.pi ^ 2 * 197.327 ^ 3 := by positivity
  constructor
  · rw [lt_div_iff₀ hp]; nlinarith
  · rw [div_lt_iff₀ hp]; nlinarith

end WikiPhysics.QCDMatter
