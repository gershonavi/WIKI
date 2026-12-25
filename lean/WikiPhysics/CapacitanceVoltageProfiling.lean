import WikiPhysics.Basic

/-!
# Capacitance–voltage profiling (פרופיל קיבול–מתח)

**No experimental axiom.** The article's numbers describe illustrative devices (a silicon
Schottky diode with `N = 10¹⁶ cm⁻³`, a MOS capacitor with a 10 nm oxide), not a published
measurement. The vacuum permittivity is used as the CODATA 2022 value
`ε₀ = 8.8541878188 × 10⁻¹² F/m` (a definition here; its relative uncertainty, 1.6e-10,
is irrelevant at the precision used). Exact checks:
* depletion approximation: `W² = 2εφ/(qN)` and `C = εA/W` give the Mott–Schottky law
  `1/C² = 2φ/(qεNA²)`;
* its slope with respect to the applied voltage, `d(1/C²)/dV = −2/(qεNA²)` (a `HasDerivAt`),
  and the recovered doping `N = −2/(qεA² · slope)`;
* Hilibrand–Gold: from `C W = εA`, `dW/dV_R = C/(qNA)` and `dC/dV_R = −εA W'/W²` follows
  `N = −C³/(qεA² dC/dV_R)` for an arbitrary profile;
* series capacitance of oxide and depletion layer is smaller than the oxide capacitance;
* silicon, `N = 10²² m⁻³`, `V_bi = 0.7 V`, zero bias: `0.3008 µm < W < 0.3009 µm`;
* `C_ox = 3.9 ε₀ / 10 nm` lies between 3.4531e-3 and 3.4532e-3 F/m²;
* a fixed oxide charge of `10¹¹ cm⁻²` shifts the flat-band voltage by 0.0463–0.0465 V.
-/

namespace WikiPhysics.CapacitanceVoltageProfiling

open WikiPhysics

/-- Vacuum permittivity, CODATA 2022 value (F/m). -/
def ε₀ : ℝ := 8.8541878188e-12

/-- Mott–Schottky law from the depletion approximation. -/
theorem mott_schottky (ε A q N φ W : ℝ) (hε : 0 < ε) (hA : 0 < A) (hq : 0 < q) (hN : 0 < N)
    (hW : 0 < W) (hWsq : W ^ 2 = 2 * ε * φ / (q * N)) :
    1 / (ε * A / W) ^ 2 = 2 * φ / (q * ε * N * A ^ 2) := by
  rw [div_pow, one_div_div, hWsq]
  field_simp
  ring

/-- Slope of the Mott–Schottky line. -/
theorem mott_schottky_slope (ε A q N Vbi V : ℝ) :
    HasDerivAt (fun x => 2 * (Vbi - x) / (q * ε * N * A ^ 2)) (-2 / (q * ε * N * A ^ 2)) V := by
  have h : HasDerivAt (fun x => 2 * (Vbi - x)) (-2) V := by
    have h1 := ((hasDerivAt_id V).const_sub Vbi).const_mul 2
    simpa using h1
  have h2 := h.div_const (q * ε * N * A ^ 2)
  simpa using h2

/-- The doping is recovered from the slope. -/
theorem doping_from_slope (ε A q N : ℝ) (hε : ε ≠ 0) (hA : A ≠ 0) (hq : q ≠ 0) (hN : N ≠ 0) :
    -2 / (q * ε * A ^ 2 * (-2 / (q * ε * N * A ^ 2))) = N := by
  field_simp

/-- Hilibrand–Gold formula for an arbitrary doping profile (derivatives w.r.t. reverse bias). -/
theorem hilibrand_gold (ε A q N C W W' C' : ℝ) (hε : 0 < ε) (hA : 0 < A) (hq : 0 < q)
    (hN : 0 < N) (hC : 0 < C) (hW : W = ε * A / C) (hW' : W' = C / (q * N * A))
    (hC' : C' = -(ε * A * W' / W ^ 2)) :
    N = -C ^ 3 / (q * ε * A ^ 2 * C') := by
  have hC'2 : C' = -(C ^ 3 / (q * N * ε * A ^ 2)) := by
    rw [hC', hW', hW]; field_simp; ring
  rw [hC'2]
  field_simp

/-- Oxide and depletion capacitances in series: smaller than the oxide alone. -/
theorem series_lt_oxide (Cox Cd : ℝ) (h1 : 0 < Cox) (h2 : 0 < Cd) :
    1 / (1 / Cox + 1 / Cd) < Cox := by
  have hs : 0 < 1 / Cox + 1 / Cd := by positivity
  rw [div_lt_iff₀ hs]
  have : Cox * (1 / Cox) = 1 := by field_simp
  have h3 : 0 < Cox * (1 / Cd) := by positivity
  nlinarith

/-- Zero-bias depletion width of silicon, `N = 10²² m⁻³`, `V_bi = 0.7 V`. -/
theorem depletion_width_si :
    (0.3008e-6:ℝ) ^ 2 < 2 * (11.7 * ε₀) * 0.7 / (e * 1e22) ∧
      2 * (11.7 * ε₀) * 0.7 / (e * 1e22) < (0.3009e-6:ℝ) ^ 2 := by
  unfold ε₀ e; constructor <;> norm_num

/-- Oxide capacitance per area for 10 nm SiO₂. -/
theorem oxide_capacitance :
    (3.4531e-3:ℝ) < 3.9 * ε₀ / 10e-9 ∧ 3.9 * ε₀ / 10e-9 < 3.4532e-3 := by
  unfold ε₀; constructor <;> norm_num

/-- Flat-band shift from `10¹¹ cm⁻² = 10¹⁵ m⁻²` fixed oxide charge. -/
theorem flat_band_shift :
    (0.0463:ℝ) < e * 1e15 / (3.9 * ε₀ / 10e-9) ∧ e * 1e15 / (3.9 * ε₀ / 10e-9) < 0.0465 := by
  unfold ε₀ e; constructor <;> norm_num

end WikiPhysics.CapacitanceVoltageProfiling
