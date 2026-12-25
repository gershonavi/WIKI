import WikiPhysics.Basic

/-!
# Cavity optomechanics (אופטומכניקה של מהודים)

**Experimental axiom**: the final phonon occupancy of the sideband-cooled aluminium membrane
of Teufel et al. (Nature 475, 359 (2011)), `n_f = 0.34 ± 0.05` (published bar). The article
does not reproduce the full cooling calculation (it needs the exact optical damping rate);
the checks are the two statements the article draws from it:
* the measured occupancy is below one quantum (ground-state regime);
* the quantum back-action limit of resolved-sideband cooling, `n_min = (κ/4Ω_m)²` with
  `κ/2π = 200 kHz`, `Ω_m/2π = 10.56 MHz` (parameters as reported, ours to round), is
  about `2.2 × 10⁻⁵`, far below the measured value, so the cooling was limited by the
  thermal bath, not by the quantum limit.

Exact algebra:
* Fabry–Pérot: `ω_c(x) = ω_c L/(L + x)` has derivative `−ω_c/L` at `x = 0` (so `G = ω_c/L`);
* red detuning (`Δ < 0`) makes the optical damping positive: the anti-Stokes Lorentzian
  `κ/((Δ+Ω)² + κ²/4)` exceeds the Stokes one `κ/((Δ−Ω)² + κ²/4)`;
* the steady occupancy `(Γ_m n_th + Γ_opt n_min)/(Γ_m + Γ_opt)` lies between `n_min` and `n_th`;
* strong coupling: `Ω ± g` are eigenvalues of `[[Ω, g], [g, Ω]]` (splitting `2g`).
-/

namespace WikiPhysics.CavityOptomechanics

open WikiPhysics

theorem fabry_perot_G (ωc L : ℝ) (hL : 0 < L) :
    HasDerivAt (fun x => ωc * L / (L + x)) (-(ωc / L)) 0 := by
  have h1 : HasDerivAt (fun x => L + x) 1 0 := by simpa using (hasDerivAt_id (0:ℝ)).const_add L
  have h2 := (hasDerivAt_const (0:ℝ) (ωc * L)).div h1 (by simp; exact hL.ne')
  convert h2 using 1
  simp; field_simp

theorem red_detuning_cools (Δ Ω κ : ℝ) (hΔ : Δ < 0) (hΩ : 0 < Ω) (hκ : 0 < κ) :
    κ / ((Δ - Ω) ^ 2 + κ ^ 2 / 4) < κ / ((Δ + Ω) ^ 2 + κ ^ 2 / 4) := by
  apply div_lt_div_of_pos_left hκ (by positivity)
  nlinarith [mul_neg_of_neg_of_pos hΔ hΩ]

theorem occupancy_between (Γm Γo nth nmin : ℝ) (h1 : 0 < Γm) (h2 : 0 ≤ Γo) (h3 : nmin ≤ nth) :
    nmin ≤ (Γm * nth + Γo * nmin) / (Γm + Γo) ∧ (Γm * nth + Γo * nmin) / (Γm + Γo) ≤ nth := by
  have hs : 0 < Γm + Γo := by linarith
  constructor
  · rw [le_div_iff₀ hs]; nlinarith
  · rw [div_le_iff₀ hs]; nlinarith

theorem normal_modes (Ω g : ℝ) :
    Matrix.det !![Ω - (Ω + g), g; g, Ω - (Ω + g)] = 0 ∧
      Matrix.det !![Ω - (Ω - g), g; g, Ω - (Ω - g)] = 0 := by
  constructor <;> rw [Matrix.det_fin_two_of] <;> ring

axiom n_teufel : ℝ
def teufel_bar : Bar := pm 0.34 0.05
axiom n_teufel_bar : teufel_bar.mem n_teufel

noncomputable def n_min_teufel : ℝ := (0.2 / (4 * 10.56)) ^ 2

theorem n_min_value : (2.2e-5:ℝ) < n_min_teufel ∧ n_min_teufel < 2.3e-5 := by
  unfold n_min_teufel; constructor <;> norm_num

theorem ground_state_regime : n_teufel < 1 := by
  have h := n_teufel_bar.2; simp only [teufel_bar, pm] at h; linarith

theorem bath_limited : n_min_teufel < n_teufel := by
  have h := n_teufel_bar.1; have h2 := n_min_value.2
  simp only [teufel_bar, pm] at h; linarith

end WikiPhysics.CavityOptomechanics
