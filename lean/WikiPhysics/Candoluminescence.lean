import WikiPhysics.Basic

/-!
# Candoluminescence (קנדולומינסנציה)

**No experimental axiom.** The published evidence on candoluminescence is spectra of
oxides in flames, compared qualitatively with black bodies; there is no single number
with a published error bar that a theory derives. The file checks the physics arguments
of the article:
* **Kirchhoff bound:** a body in thermal equilibrium with emissivity `0 ≤ ε ≤ 1` cannot
  out-shine a black body at its own temperature (`ε B ≤ B`), so emission above `B(T)` at
  some wavelength needs a non-equilibrium source;
* **the "selective emitter" argument:** in the steady state `h (T_g − T) = ε σ T⁴`
  (convective heating by the flame gas = radiative loss), a smaller total emissivity gives
  a strictly higher temperature;
* the steady temperatures of the worked example (`T_g = 2200 K`, `h = 200 W/(m² K)`):
  `ε = 0.9` gives `1350 < T < 1351`, `ε = 0.1` gives `1860 < T < 1861` (sign changes of the
  balance function, i.e. a root in the interval);
* the energy of the radical recombination `H + OH → H₂O` (498 kJ/mol) is `≈ 5.16 eV`, and
  the matching photon wavelength `hc/E` for 5.16 eV is `≈ 240 nm` (ultraviolet).
-/

namespace WikiPhysics.Candoluminescence

open WikiPhysics

/-- Kirchhoff: `ε ≤ 1` and `B ≥ 0` give `ε B ≤ B`. -/
theorem kirchhoff_bound (ε B : ℝ) (hε : ε ≤ 1) (hB : 0 ≤ B) : ε * B ≤ B := by
  nlinarith

/-- Lower total emissivity ⇒ higher steady temperature. -/
theorem selective_hotter (hc σ Tg T1 T2 ε1 ε2 : ℝ) (hh : 0 < hc) (hσ : 0 < σ)
    (hT2 : 0 < T2) (hε2 : 0 < ε2) (hε : ε2 < ε1)
    (e1 : hc * (Tg - T1) = ε1 * σ * T1 ^ 4) (e2 : hc * (Tg - T2) = ε2 * σ * T2 ^ 4) :
    T1 < T2 := by
  by_contra hcon
  push_neg at hcon
  have hp : T2 ^ 4 ≤ T1 ^ 4 := pow_le_pow_left₀ hT2.le hcon 4
  have a1 : hc * T2 ≤ hc * T1 := mul_le_mul_of_nonneg_left hcon hh.le
  have hε1 : 0 < ε1 := lt_trans hε2 hε
  have a2 : ε1 * σ * T2 ^ 4 ≤ ε1 * σ * T1 ^ 4 := mul_le_mul_of_nonneg_left hp (by positivity)
  have hq : 0 < σ * T2 ^ 4 := by positivity
  have a3 : ε2 * σ * T2 ^ 4 < ε1 * σ * T2 ^ 4 := by nlinarith [mul_pos (sub_pos.mpr hε) hq]
  nlinarith

/-- Stefan–Boltzmann constant (rounded value of the exact SI expression). -/
def sigma : ℝ := 5.670374419e-8

/-- Balance function `h (T_g − T) − ε σ T⁴` for `T_g = 2200 K`, `h = 200`. -/
def bal (ε T : ℝ) : ℝ := 200 * (2200 - T) - ε * sigma * T ^ 4

theorem gray_root_bracket : 0 < bal 0.9 1350 ∧ bal 0.9 1351 < 0 := by
  unfold bal sigma; constructor <;> norm_num

theorem selective_root_bracket : 0 < bal 0.1 1860 ∧ bal 0.1 1861 < 0 := by
  unfold bal sigma; constructor <;> norm_num

/-- `498 kJ/mol` in electron-volts per molecule. -/
theorem bond_energy_eV : (5.16:ℝ) < 498000 / (NA * e) ∧ 498000 / (NA * e) < 5.17 := by
  unfold NA e; constructor <;> norm_num

/-- Photon wavelength for 5.16 eV, in metres. -/
theorem photon_wavelength : (2.402e-7:ℝ) < h * c / (5.16 * e) ∧ h * c / (5.16 * e) < 2.403e-7 := by
  unfold h c e; constructor <;> norm_num

end WikiPhysics.Candoluminescence
