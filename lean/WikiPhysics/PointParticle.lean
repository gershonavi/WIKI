import WikiPhysics.Basic

/-!
# Point particle (חלקיק נקודתי)

* **Shell theorem** (the algebra behind it): for a thin shell of radius R and a point at distance r,
  the ring at polar angle θ is at distance s with s² = r² + R² − 2rR cos θ, and the projection of the
  ring's pull onto the axis is (r − R cos θ)/s = (r² − R² + s²)/(2rs). Proved as an identity.
* Earth as a point mass: GM/R² with G = 6.6743·10⁻¹¹, M = 5.9722·10²⁴ kg, R = 6.371·10⁶ m lies
  between 9.82 and 9.821 m/s². The quadrupole correction at the Moon, J₂(R/d)², is below 3·10⁻⁷.
* Point pendulum vs. a bob of radius 2 cm on a 1 m string: the correction factor 1 + 2r²/(5L²) = 1.00016.
* Classical electron radius r_e = α·ƛ_C with α = 7.2973525643·10⁻³ and ƛ_C = 386.15926796 fm:
  between 2.8179 and 2.8180 fm.
* **Finite-size shift.** For a proton of charge radius r, the s-state energy shifts by
  (2/3)·α·ħc·r²·|ψ(0)|²·π, i.e. (2/3)αħc r²/a³ for 1S. Hydrogen 1S (a₀ = 52 917.721 fm):
  between 1.10 and 1.11 MHz·h. Muonic hydrogen 2S (a_μ = 284.75 fm): between 3.67 and 3.68 meV.
* **Proton radius.** Muonic hydrogen (Antognini et al. 2013): r_p = 0.84087 ± 0.00039 fm.
  A point proton (r = 0) is excluded, and so is the older CODATA-2014 value 0.8751 ± 0.0061 fm
  (the "proton radius puzzle"): the two bars do not overlap.
-/

namespace WikiPhysics.PointParticle

theorem shell_projection (r R s c : ℝ) (hs : s ^ 2 = r ^ 2 + R ^ 2 - 2 * r * R * c) :
    2 * r * (r - R * c) = r ^ 2 - R ^ 2 + s ^ 2 := by
  rw [hs]; ring

theorem earth_surface_g : (9.82 : ℝ) < 6.6743e-11 * 5.9722e24 / (6.371e6) ^ 2 ∧
    6.6743e-11 * 5.9722e24 / (6.371e6 : ℝ) ^ 2 < 9.821 := by norm_num

theorem moon_quadrupole : (1.08263e-3 : ℝ) * (6378.137 / 384400) ^ 2 < 3e-7 := by norm_num

theorem pendulum_bob : 1 + 2 * (0.02 : ℝ) ^ 2 / (5 * 1 ^ 2) = 1.00016 := by norm_num

theorem classical_electron_radius : (2.8179 : ℝ) < 7.2973525643e-3 * 386.15926796 ∧
    7.2973525643e-3 * 386.15926796 < (2.8180 : ℝ) := by norm_num

/-- αħc in eV·fm. -/
def alphaHbarC : ℝ := 7.2973525643e-3 * 197.3269804e6

/-- Finite-size shift of an s state with |ψ(0)|² = 1/(π a³ n³): (2/3) αħc r² / (a³ n³), in eV. -/
noncomputable def finiteSize (r a n : ℝ) : ℝ := 2 / 3 * alphaHbarC * r ^ 2 / (a ^ 3 * n ^ 3)

theorem hydrogen_1S_shift : (1.10e6 : ℝ) < finiteSize 0.84087 52917.721 1 / 4.135667696e-15 ∧
    finiteSize 0.84087 52917.721 1 / 4.135667696e-15 < 1.11e6 := by
  unfold finiteSize alphaHbarC; constructor <;> norm_num

theorem muonic_2S_shift : (3.67e-3 : ℝ) < finiteSize 0.84087 284.75 2 ∧ finiteSize 0.84087 284.75 2 < 3.68e-3 := by
  unfold finiteSize alphaHbarC; constructor <;> norm_num

axiom protonRadius : ℝ
axiom protonRadius_bar : (pm 0.84087 0.00039).mem protonRadius

theorem point_proton_excluded : ¬ (pm 0.84087 0.00039).mem 0 := by
  rintro ⟨h1, h2⟩; revert h1 h2; norm_num

theorem old_codata_excluded (x : ℝ) (hx : (pm 0.8751 0.0061).mem x) : ¬ (pm 0.84087 0.00039).mem x := by
  obtain ⟨l, _⟩ := hx
  rintro ⟨_, u⟩
  have l' : (0.8751 : ℝ) - 0.0061 ≤ x := l
  have u' : x ≤ (0.84087 : ℝ) + 0.00039 := u
  linarith

end WikiPhysics.PointParticle
