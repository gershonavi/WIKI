import WikiPhysics.Basic

/-!
# Atom optics — laser-cooled sodium: Doppler limit, recoil limit, and the 1988 measurement

* Exact SI definitions: h = 6.62607015 × 10⁻³⁴ J s, k_B = 1.380649 × 10⁻²³ J/K.
* Experimental axioms:
  - natural linewidth of the Na D₂ line, Γ/2π = 9.7946 MHz; bar [9.79, 9.80] MHz;
  - temperature of sodium in optical molasses, Lett et al. (1988): 43 ± 20 μK.
* Theory:
  - Doppler limit T_D = ħΓ/(2k_B) = h·(Γ/2π)/(2k_B);
  - recoil temperature T_r = ħ²k²/(m k_B) = h²/(λ² m k_B), with λ = 589.158 nm and
    m = 22.98977 u (u = 1.66053906660 × 10⁻²⁷ kg), taken as given.
* `doppler_limit_bounds`: T_D ∈ [234.9, 235.2] μK.
* `doppler_excluded`: the measured temperature is far *below* T_D — the Doppler theory is
  excluded, which is what led to polarisation-gradient (Sisyphus) cooling.
* `recoil_below_measurement`: T_r ≈ 2.4 μK lies below the measured bar, as it must.
-/

namespace WikiPhysics.AtomOptics

def hP : ℝ := 6.62607015e-34
def kB : ℝ := 1.380649e-23

def gammaBar : Bar := ⟨9.79e6, 9.80e6⟩
axiom gammaNa : ℝ
axiom gammaNa_measured : gammaBar.mem gammaNa

def molasses : Bar := ⟨43e-6 - 20e-6, 43e-6 + 20e-6⟩
axiom Tmol : ℝ
axiom Tmol_measured : molasses.mem Tmol

noncomputable def dopplerT (γ : ℝ) : ℝ := hP * γ / (2 * kB)

noncomputable def recoilT : ℝ :=
  hP ^ 2 / ((589.158e-9) ^ 2 * (22.98977 * 1.66053906660e-27) * kB)

theorem doppler_limit_bounds (γ : ℝ) (hγ : gammaBar.mem γ) :
    (2.349e-4 : ℝ) ≤ dopplerT γ ∧ dopplerT γ ≤ 2.352e-4 := by
  obtain ⟨h1, h2⟩ := hγ
  have h1' : (9.79e6 : ℝ) ≤ γ := h1
  have h2' : γ ≤ (9.80e6 : ℝ) := h2
  unfold dopplerT hP kB
  constructor
  · rw [le_div_iff₀ (by norm_num)]; nlinarith
  · rw [div_le_iff₀ (by norm_num)]; nlinarith

theorem doppler_excluded (γ : ℝ) (hγ : gammaBar.mem γ) : ¬ molasses.mem (dopplerT γ) := by
  rintro ⟨-, h⟩
  have := (doppler_limit_bounds γ hγ).1
  have h' : dopplerT γ ≤ (43e-6 + 20e-6 : ℝ) := h
  linarith

theorem recoil_bounds : (2.3e-6 : ℝ) ≤ recoilT ∧ recoilT ≤ 2.5e-6 := by
  unfold recoilT hP kB
  constructor
  · rw [le_div_iff₀ (by norm_num)]; norm_num
  · rw [div_le_iff₀ (by norm_num)]; norm_num

theorem recoil_below_measurement (T : ℝ) (hT : molasses.mem T) : recoilT < T := by
  obtain ⟨h, -⟩ := hT
  have h' : (43e-6 - 20e-6 : ℝ) ≤ T := h
  have := recoil_bounds.2
  linarith

end WikiPhysics.AtomOptics
