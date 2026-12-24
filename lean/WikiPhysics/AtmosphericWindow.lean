import WikiPhysics.Basic

/-!
# Atmospheric window — where thermal sources peak, and the 40 W/m² estimate

* Experimental axioms (illustrative bars, *ours*):
  - edges of the infrared window: lower 8.0 ± 0.5 μm, upper 13.0 ± 0.5 μm;
  - ozone cut-off of the optical window: 0.30 ± 0.02 μm;
  - surface emission that escapes to space through the window: 40 ± 10 W/m² (budget diagrams).
* Theory: Wien's displacement constant b = 2.897771955 × 10⁻³ m K (from the exact SI h, c, k).
  - `earth_peak_inside`: λ_peak(288 K) = b/288 ≈ 10.06 μm lies between the edges;
  - `earth_peak_not_co2`: it is not in the CO₂ band 14–16 μm;
  - `sun_peak_inside`: λ_peak(5772 K) ≈ 0.502 μm is above the ozone cut-off;
  - `window_flux_within`: 121.6 W/m² (Planck fraction 8–13 μm of σ·288⁴, computed numerically
    and *taken as given*) × clear-sky transmission 0.8 × clear-sky fraction 0.4 = 38.9 W/m²
    lies in the bar. Transmission and cloud fraction are rough assumptions: a weak check.
  - `budget_closes`: 340 = 105 + 235 (the article's top-of-atmosphere numbers).
-/

namespace WikiPhysics.AtmosphericWindow

def wienB : ℝ := 2.897771955e-3

def lowerEdge : Bar := ⟨8.0e-6 - 0.5e-6, 8.0e-6 + 0.5e-6⟩
def upperEdge : Bar := ⟨13.0e-6 - 0.5e-6, 13.0e-6 + 0.5e-6⟩
def ozoneCut : Bar := ⟨0.30e-6 - 0.02e-6, 0.30e-6 + 0.02e-6⟩
def windowFlux : Bar := ⟨40 - 10, 40 + 10⟩

axiom lo : ℝ
axiom lo_measured : lowerEdge.mem lo
axiom hi : ℝ
axiom hi_measured : upperEdge.mem hi
axiom oz : ℝ
axiom oz_measured : ozoneCut.mem oz
axiom fw : ℝ
axiom fw_measured : windowFlux.mem fw

theorem earth_peak_inside (a b : ℝ) (ha : lowerEdge.mem a) (hb : upperEdge.mem b) :
    a < wienB / 288 ∧ wienB / 288 < b := by
  obtain ⟨-, ha2⟩ := ha
  obtain ⟨hb1, -⟩ := hb
  have ha2' : a ≤ (8.0e-6 + 0.5e-6 : ℝ) := ha2
  have hb1' : (13.0e-6 - 0.5e-6 : ℝ) ≤ b := hb1
  unfold wienB
  constructor <;> norm_num <;> linarith

theorem earth_peak_not_co2 : ¬ ((14e-6 : ℝ) ≤ wienB / 288 ∧ wienB / 288 ≤ 16e-6) := by
  unfold wienB; rintro ⟨h, -⟩; norm_num at h

theorem sun_peak_inside (c : ℝ) (hc : ozoneCut.mem c) : c < wienB / 5772 := by
  obtain ⟨-, h⟩ := hc
  have h' : c ≤ (0.30e-6 + 0.02e-6 : ℝ) := h
  unfold wienB; norm_num; linarith

theorem window_flux_within : windowFlux.mem ((121.6 : ℝ) * 0.8 * 0.4) := by
  unfold windowFlux; constructor <;> norm_num

theorem budget_closes : (105 : ℝ) + 235 = 340 := by norm_num

end WikiPhysics.AtmosphericWindow
