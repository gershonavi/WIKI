import WikiPhysics.Basic

/-!
# Nuclear fuel cycle information system (מערכת מידע על מחזור הדלק הגרעיני)

Worked numbers for the fuel cycle that the database describes.

* Energy: 1 g of U-235 fully fissioned at 200 MeV per fission gives N_A/235.0439 · 200 MeV ≈ 0.95 MWd.
* Enrichment mass balance: F = P + T and x_f F = x_p P + x_t T ⇒ F(x_f − x_t) = P(x_p − x_t).
  For x_p = 4.5 %, x_f = 0.711 %, x_t = 0.25 %: F/P ≈ 9.22.
* A 1 GWe-year at 33 % efficiency and burnup 45 GWd/t needs 365/(0.33·45) ≈ 24.6 t of enriched uranium.
* Oklo (1972): uranium from the Oklo mine had U-235 atom fraction 0.7171 % instead of the
  natural 0.7204(6) %. Bars: natural ± 0.0006 (IUPAC), Oklo sample ± 0.0010 (our conservative bar).
  The bars are disjoint: "the isotopic composition of uranium is the same everywhere" is excluded.
-/

namespace WikiPhysics.NuclearFuelCycle

theorem energy_per_gram :
    0.94 < NA / 235.0439 * (200e6 * e) / 86400 / 1e6 ∧ NA / 235.0439 * (200e6 * e) / 86400 / 1e6 < 0.96 := by
  constructor <;> norm_num [NA, e]

theorem mass_balance (F P T xf xp xt : ℝ) (h1 : F = P + T) (h2 : xf * F = xp * P + xt * T) :
    F * (xf - xt) = P * (xp - xt) := by
  linear_combination h2 - xt * h1

theorem feed_ratio : 9.21 < (0.045 - 0.0025 : ℝ) / (0.00711 - 0.0025) ∧ (0.045 - 0.0025 : ℝ) / (0.00711 - 0.0025) < 9.23 := by
  constructor <;> norm_num

theorem reactor_fuel : 24.5 < (365 : ℝ) / (0.33 * 45) ∧ (365 : ℝ) / (0.33 * 45) < 24.7 := by
  constructor <;> norm_num

axiom x_natural : ℝ
axiom x_natural_bar : (pm 0.7204 0.0006).mem x_natural
axiom x_oklo : ℝ
axiom x_oklo_bar : (pm 0.7171 0.0010).mem x_oklo

theorem natural_within_error_bar : (pm 0.7204 0.0006).mem 0.7204 := by
  unfold Bar.mem pm; norm_num

theorem uniform_composition_excluded (x : ℝ) : ¬ ((pm 0.7204 0.0006).mem x ∧ (pm 0.7171 0.0010).mem x) := by
  unfold Bar.mem pm; rintro ⟨⟨h1, _⟩, ⟨_, h2⟩⟩; norm_num at h1 h2; linarith

end WikiPhysics.NuclearFuelCycle
