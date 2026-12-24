import WikiPhysics.Basic

/-!
# Atomic layer deposition — growth per cycle of Al₂O₃ from TMA and water

A crude steric model: after the TMA half-cycle the surface is covered by a close-packed
layer of methyl groups. Each methyl is a disc of diameter 0.4 nm (van der Waals radius
0.2 nm) in hexagonal packing, area (√3/2)·d² per methyl. If each chemisorbed Al keeps
k methyls, the Al areal density is σ_CH₃ / k, and the film grows by
GPC = σ_Al / n_Al, where n_Al = 2ρN_A/M is the Al number density of the film.

* Data taken as given: ρ = 3.0 g/cm³ (amorphous ALD alumina), M = 101.961 g/mol, N_A,
  methyl diameter 0.4 nm. The model is crude: the packing constant and the diameter are
  choices, and real surfaces carry a mix of AlMe₂ and AlMe groups.
* Experimental axiom: GPC of the TMA/water process, 0.11 nm per cycle, with *our* bar
  0.09–0.13 nm (roughly the spread of values reported between about 150 and 300 °C).
* `steric_k2_within`: k = 2 methyls per Al gives a GPC inside the bar;
* `steric_k1_excluded`, `steric_k3_excluded`: k = 1 and k = 3 are outside it;
* `monolayer_excluded`: one full Al₂O₃ "monolayer" per cycle (thickness d with
  d³ = volume per formula unit) is far outside the bar.
-/

namespace WikiPhysics.AtomicLayerDeposition

def NA : ℝ := 6.02214076e23
def rho : ℝ := 3.0
def M : ℝ := 101.961

/-- Al atoms per nm³ in the film. -/
noncomputable def nVol : ℝ := 2 * rho * NA / M * 1e-21

/-- Growth per cycle (nm) when each chemisorbed Al keeps k methyl groups. -/
noncomputable def gpc (k : ℝ) : ℝ := 1 / (Real.sqrt 3 / 2 * 0.16 * k * nVol)

/-- Volume of one Al₂O₃ formula unit, nm³. -/
noncomputable def vFU : ℝ := M / (rho * NA) * 1e21

def gpcBar : Bar := ⟨0.09, 0.13⟩
axiom gpcTMA : ℝ
axiom gpcTMA_measured : gpcBar.mem gpcTMA

theorem sqrt3_bounds : (1.732 : ℝ) < Real.sqrt 3 ∧ Real.sqrt 3 < 1.7321 := by
  constructor
  · exact Real.lt_sqrt_of_sq_lt (by norm_num)
  · rw [Real.sqrt_lt' (by norm_num)]; norm_num

theorem steric_k2_within : gpcBar.mem (gpc 2) := by
  obtain ⟨h1, h2⟩ := sqrt3_bounds
  unfold gpcBar gpc nVol rho NA M
  constructor
  · rw [le_div_iff₀ (by positivity)]; nlinarith
  · rw [div_le_iff₀ (by positivity)]; nlinarith

theorem steric_k1_excluded : ¬ gpcBar.mem (gpc 1) := by
  obtain ⟨h1, h2⟩ := sqrt3_bounds
  unfold gpcBar gpc nVol rho NA M
  rintro ⟨-, h⟩
  rw [div_le_iff₀ (by positivity)] at h
  nlinarith

theorem steric_k3_excluded : ¬ gpcBar.mem (gpc 3) := by
  obtain ⟨h1, h2⟩ := sqrt3_bounds
  unfold gpcBar gpc nVol rho NA M
  rintro ⟨h, -⟩
  rw [le_div_iff₀ (by positivity)] at h
  nlinarith

theorem monolayer_excluded (d : ℝ) (hpos : 0 < d) (hd : d ^ 3 = vFU) : ¬ gpcBar.mem d := by
  unfold gpcBar
  rintro ⟨-, h⟩
  have e : d ^ 3 = d * d * d := by ring
  have h2 : d * d ≤ 0.13 * 0.13 := by nlinarith
  have h3 : d * d * d ≤ 0.13 * 0.13 * 0.13 := by nlinarith
  unfold vFU M rho NA at hd
  norm_num at hd
  nlinarith

end WikiPhysics.AtomicLayerDeposition
