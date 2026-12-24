import WikiPhysics.Basic

/-!
# Baroclinic instability — the Eady wavelength of mid-latitude weather systems

Eady model: the fastest-growing wave has k R = 1.6061 with R = N H / f, so its wavelength is
λ = 2π R / 1.6061, and its growth rate is σ = 0.3098 f Λ / N (Λ = dU/dz). The constants 1.6061
and 0.3098 come from the numerical maximisation of the Eady dispersion relation (done in the
article, not in Lean).

Mid-latitude atmosphere at 45°: N = 1.2 × 10⁻² s⁻¹, H = 10 km, f = 1.0313 × 10⁻⁴ s⁻¹
(typical values, taken as given).

* "Experimental" axiom: the dominant wavelength of mid-latitude synoptic disturbances,
  4000 km with *our* broad bar ± 1000 km (zonal wavenumbers of about 5–8 at 45°). This is an
  order-of-magnitude observation, so the check is **weak**.
* `eady_within`: the Eady wavelength (≈ 4550 km) is inside the bar.
* `rossby_radius_excluded`: the deformation radius itself (≈ 1160 km) is not.
* `growth_time`: with Λ = 3 × 10⁻³ s⁻¹ the e-folding time 1/σ is between 1.4 and 1.5 days.
-/

namespace WikiPhysics.BaroclinicInstability

def Nb : ℝ := 1.2e-2
def H : ℝ := 1e4
def f : ℝ := 1.0313e-4

noncomputable def R : ℝ := Nb * H / f
noncomputable def lamEady : ℝ := 2 * Real.pi * R / 1.6061

def barLam : Bar := ⟨4000e3 - 1000e3, 4000e3 + 1000e3⟩
axiom lamObs : ℝ
axiom lamObs_observed : barLam.mem lamObs

theorem eady_within : barLam.mem lamEady := by
  have p1 := Real.pi_gt_d2
  have p2 := Real.pi_lt_d2
  have hc : lamEady = Real.pi * (2 * (Nb * H / f) / 1.6061) := by
    unfold lamEady R; ring
  have c1 : (1448000 : ℝ) < 2 * (Nb * H / f) / 1.6061 := by unfold Nb H f; norm_num
  have c2 : 2 * (Nb * H / f) / 1.6061 < (1450000 : ℝ) := by unfold Nb H f; norm_num
  rw [hc]
  unfold Bar.mem barLam
  constructor <;> nlinarith

theorem rossby_radius_excluded : ¬ barLam.mem R := by
  unfold Bar.mem R Nb H f barLam
  rintro ⟨h, -⟩; norm_num at h

theorem growth_time : (1.4 : ℝ) * 86400 < 1 / (0.3098 * f * 3e-3 / Nb) ∧
    1 / (0.3098 * f * 3e-3 / Nb) < 1.5 * 86400 := by
  unfold f Nb; constructor <;> norm_num

end WikiPhysics.BaroclinicInstability
