import WikiPhysics.Basic

/-!
# Virial theorem (משפט הוויריאל)

**No experimental axiom.** The astrophysical numbers (Coma velocity dispersion 1000 km/s and
radius 1 Mpc, the Milky Way halo mass 10¹² M☉, solar luminosity and radius) are round
literature values used for order-of-magnitude illustrations, not comparisons with one
measurement with a published error bar.

Exact derivations:
* `virial_time_derivative`: for one particle, `d/dt (m v x) = m a x + m v² = F x + 2T`
  when `F = m a` and `T = ½ m v²`;
* `virial_hasDeriv`: the same as a `HasDerivAt` statement for `G(t) = m v(t) x(t)`;
* `power_law_homogeneity`: for `V = k rⁿ` (n natural), `r · V'(r) = n V(r)`;
* `gravity_homogeneity`: for `V = −k/r`, `r · V'(r) = −V(r)` (degree −1);
* `circular_orbit`: on a circular orbit (`v² = GM/r`), `2T + V = 0` and `E = −T`;
* `hydrogen_virial`: with `T = 13.6057 eV`, `V = −27.2114 eV`: `2T + V = 0`, `E = −T` within 10⁻⁴ eV;
* `ultrarelativistic_energy`: if `⟨T⟩ = −⟨V⟩` the total energy is zero;
* `virial_mass_formula`: `3Mσ² = (3/5)GM²/R` gives `M = 5σ²R/G`.

Numbers:
* `earth_T`: Earth's orbital kinetic energy `GM☉m/(2r) ∈ (2.64, 2.66)×10³³ J`;
* `kelvin_helmholtz`: `GM☉²/(R☉L☉)` lies in (31.3, 31.5) Myr;
* `coma_mass`: `5σ²R/G` for σ = 1000 km/s, R = 1 Mpc lies in (1.1, 1.2)×10¹⁵ M☉;
* `r200_milky_way`: `r₂₀₀³ = 3M/(800πρ_c)` for `M = 10¹² M☉`, `ρ_c = 8.53e-27 kg/m³`
  gives `r₂₀₀ ∈ (6.5, 6.6)×10²¹ m` (about 211 kpc).
-/

namespace WikiPhysics.VirialTheorem

noncomputable section

theorem virial_time_derivative (m a v x F : ℝ) (hF : F = m * a) :
    m * a * x + m * v * v = F * x + 2 * ((1 / 2) * m * v ^ 2) := by
  rw [hF]; ring

theorem virial_hasDeriv (m : ℝ) (x v : ℝ → ℝ) (t a : ℝ)
    (hx : HasDerivAt x (v t) t) (hv : HasDerivAt v a t) :
    HasDerivAt (fun s => m * v s * x s) (m * a * x t + m * v t * v t) t := by
  have h := (hv.const_mul m).mul hx
  convert h using 1

theorem power_law_homogeneity (k r : ℝ) (n : ℕ) :
    r * (k * (n : ℝ) * r ^ (n - 1)) = n * (k * r ^ n) := by
  rcases n with _ | m
  · simp
  · rw [Nat.succ_sub_one, pow_succ]
    push_cast
    ring

theorem gravity_homogeneity (k r : ℝ) (hr : r ≠ 0) : r * (k / r ^ 2) = -(-k / r) := by
  first | (field_simp; ring) | field_simp

theorem circular_orbit (G M m r : ℝ) (hr : r ≠ 0) :
    2 * ((1 / 2) * m * (G * M / r)) + (-(G * M * m / r)) = 0 ∧
    (1 / 2) * m * (G * M / r) + (-(G * M * m / r)) = -((1 / 2) * m * (G * M / r)) := by
  constructor <;> ring

theorem hydrogen_virial : 2 * (13.6057 : ℝ) + (-27.2114) = 0 ∧
    |((13.6057 : ℝ) + (-27.2114)) - (-13.6057)| < 1e-4 := by
  norm_num [abs_lt]

theorem ultrarelativistic_energy (T V : ℝ) (h : T = -V) : T + V = 0 := by linarith

theorem virial_mass_formula (M σ R G : ℝ) (hM : M ≠ 0) (hR : R ≠ 0) (hG : G ≠ 0)
    (h : 3 * M * σ ^ 2 = (3 / 5) * G * M ^ 2 / R) : M = 5 * σ ^ 2 * R / G := by
  rw [eq_div_iff hG]
  rw [eq_div_iff hR] at h
  have h2 : M * (5 * σ ^ 2 * R - M * G) = 0 := by linear_combination (5 / 3) * h
  rcases mul_eq_zero.mp h2 with h3 | h3
  · exact absurd h3 hM
  · linarith

theorem earth_T : (2.64e33 : ℝ) < 1.32712e20 * 5.972e24 / (2 * 1.496e11) ∧
    (1.32712e20 : ℝ) * 5.972e24 / (2 * 1.496e11) < 2.66e33 := by norm_num

theorem kelvin_helmholtz : (31.3 : ℝ) < 6.674e-11 * (1.989e30) ^ 2 / (6.957e8 * 3.828e26) / 3.156e13 ∧
    (6.674e-11 : ℝ) * (1.989e30) ^ 2 / (6.957e8 * 3.828e26) / 3.156e13 < 31.5 := by norm_num

theorem coma_mass : (1.1e15 : ℝ) < 5 * (1e6) ^ 2 * 3.0857e22 / 6.674e-11 / 1.989e30 ∧
    (5 : ℝ) * (1e6) ^ 2 * 3.0857e22 / 6.674e-11 / 1.989e30 < 1.2e15 := by norm_num

theorem r200_milky_way : (6.5e21 : ℝ) ^ 3 < 3 * (1e12 * 1.989e30) / (800 * Real.pi * 8.53e-27) ∧
    3 * (1e12 * 1.989e30) / (800 * Real.pi * 8.53e-27) < (6.6e21 : ℝ) ^ 3 := by
  have p1 := Real.pi_gt_d4
  have p2 := Real.pi_lt_d4
  have hpos : (0 : ℝ) < 800 * Real.pi * 8.53e-27 := by positivity
  constructor
  · rw [lt_div_iff₀ hpos]; nlinarith
  · rw [div_lt_iff₀ hpos]; nlinarith

end

end WikiPhysics.VirialTheorem
