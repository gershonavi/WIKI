import WikiPhysics.Basic

/-!
# Scalar curvature — עקמומיות סקלרית

Checks of the derivations and worked numbers in the article:
* `dGamma`: `d/dθ (-sin θ cos θ) = -(cos²θ - sin²θ)`;
* `riemann_sphere`: with Γ^θ_φφ = -sin θ cos θ and Γ^φ_θφ = cos θ / sin θ,
  `R^θ_φθφ = -(cos²θ - sin²θ) - Γ^θ_φφ Γ^φ_θφ = sin²θ` (sin θ ≠ 0);
* `ricci_scalar_sphere`: `g^θθ R_θθ + g^φφ R_φφ = (1/r²)·1 + (1/(r² sin²θ))·sin²θ = 2/r²`;
* `n_sphere`: `n(n-1)` is 2, 6, 12 for n = 2, 3, 4;
* `disk_series`: `2π(ε²/2 - ε⁴/24) = πε²(1 - ε²/12)` and `R ε²/(6(n+2))` with R = 2, n = 2 is `ε²/12`;
* `ball_second_derivative`: `d²/dε² (1 - Rε²/(6(n+2))) = -R/(3(n+2))`;
* `trace_einstein`: in four dimensions `R - 2R + 4Λ = κT` gives `R = 4Λ - κT`;
* `de_sitter`: with `Λ = 3H²/c²`, `R = 4Λ = 12H²/c²`;
* `earth_surface`: `2/(6.371e6)² ∈ (4.92, 4.94)·10⁻¹⁴ m⁻²`;
* `uniform_ball`: `8πG·M/((4/3)π r³) = 6GM/r³`;
* `cosmology_today`: `3H²(0.31 + 4·0.69)/c²` with H = 67.4 km/s/Mpc lies in (4.8, 5.0)·10⁻⁵² m⁻²
  (H, Ω_m, Ω_Λ quoted from memory; numeric check only).

**Experimental axiom (published bar).** Earth's gravitational parameter
`GM_⊕ ∈ [3.986004410, 3.986004426]·10¹⁴ m³/s²` (IERS/WGS 84: 3.986004418(8)·10¹⁴).
There is no direct measurement of the scalar curvature inside the Earth; `earth_interior_R`
propagates the bar: for a uniform Earth with mean radius 6.371·10⁶ m and the pressure term neglected,
`R = 6GM/(c² r³) ∈ (1.028, 1.030)·10⁻²² m⁻²`.
-/

namespace WikiPhysics.ScalarCurvature

open Real

theorem dGamma (θ : ℝ) :
    HasDerivAt (fun t => -(Real.sin t * Real.cos t)) (-(Real.cos θ ^ 2 - Real.sin θ ^ 2)) θ := by
  have h := ((Real.hasDerivAt_sin θ).mul (Real.hasDerivAt_cos θ)).neg
  convert h using 1
  first | ring | (simp; ring)

theorem riemann_sphere (θ : ℝ) (hs : Real.sin θ ≠ 0) :
    -(Real.cos θ ^ 2 - Real.sin θ ^ 2) - (-(Real.sin θ * Real.cos θ)) * (Real.cos θ / Real.sin θ)
      = Real.sin θ ^ 2 := by
  first | (field_simp; ring) | field_simp

theorem ricci_scalar_sphere (r θ : ℝ) (hr : r ≠ 0) (hs : Real.sin θ ≠ 0) :
    1 / r ^ 2 * 1 + 1 / (r ^ 2 * Real.sin θ ^ 2) * Real.sin θ ^ 2 = 2 / r ^ 2 := by
  first | (field_simp; ring) | field_simp

theorem n_sphere : (2 : ℝ) * (2 - 1) = 2 ∧ (3 : ℝ) * (3 - 1) = 6 ∧ (4 : ℝ) * (4 - 1) = 12 := by norm_num

theorem disk_series (ε : ℝ) : 2 * π * (ε ^ 2 / 2 - ε ^ 4 / 24) = π * ε ^ 2 * (1 - ε ^ 2 / 12) ∧
    2 * ε ^ 2 / (6 * (2 + 2)) = ε ^ 2 / 12 := by
  constructor <;> ring

theorem ball_second_derivative (Rs n : ℝ) (hn : n + 2 ≠ 0) (ε : ℝ) :
    HasDerivAt (fun e => -(2 * Rs * e / (6 * (n + 2)))) (-Rs / (3 * (n + 2))) ε := by
  have h := ((hasDerivAt_id ε).const_mul (2 * Rs / (6 * (n + 2)))).neg
  convert h using 1
  · funext e; simp only [id]; ring
  · first | ring | (field_simp; ring) | field_simp

theorem trace_einstein (Rs Λ κ T : ℝ) (h : Rs - 1 / 2 * Rs * 4 + Λ * 4 = κ * T) : Rs = 4 * Λ - κ * T := by
  linarith

theorem de_sitter (H cc : ℝ) (hc : cc ≠ 0) : 4 * (3 * H ^ 2 / cc ^ 2) = 12 * H ^ 2 / cc ^ 2 := by
  ring

theorem earth_surface : (4.92e-14 : ℝ) < 2 / (6.371e6) ^ 2 ∧ 2 / (6.371e6 : ℝ) ^ 2 < 4.94e-14 := by
  norm_num

theorem uniform_ball (G M r : ℝ) (hr : r ≠ 0) :
    8 * π * G * (M / (4 / 3 * π * r ^ 3)) = 6 * G * M / r ^ 3 := by
  have hp : π ≠ 0 := Real.pi_pos.ne'
  first | (field_simp; ring) | field_simp

theorem cosmology_today : (4.8e-52 : ℝ) < 3 * (67.4e3 / 3.0857e22) ^ 2 * (0.31 + 4 * 0.69) / c ^ 2 ∧
    3 * (67.4e3 / 3.0857e22) ^ 2 * (0.31 + 4 * 0.69) / c ^ 2 < (5.0e-52 : ℝ) := by
  unfold c; norm_num

axiom GM_earth : ℝ
axiom GM_earth_bar : (3.986004410e14 : ℝ) ≤ GM_earth ∧ GM_earth ≤ 3.986004426e14

theorem earth_interior_R : (1.028e-22 : ℝ) < 6 * GM_earth / (c ^ 2 * (6.371e6) ^ 3) ∧
    6 * GM_earth / (c ^ 2 * (6.371e6 : ℝ) ^ 3) < 1.030e-22 := by
  obtain ⟨g1, g2⟩ := GM_earth_bar
  have hd : (0 : ℝ) < c ^ 2 * (6.371e6) ^ 3 := by unfold c; norm_num
  constructor
  · rw [lt_div_iff₀ hd]; unfold c; linarith
  · rw [div_lt_iff₀ hd]; unfold c; linarith

end WikiPhysics.ScalarCurvature
