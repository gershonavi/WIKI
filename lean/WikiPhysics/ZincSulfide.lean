import WikiPhysics.Basic

/-!
# Zinc sulfide — אבץ גופרי

Checks of the worked numbers in the article.

* **Experimental axiom (bar is ours).** The density of zinc sulfide in the zinc-blende
  (sphalerite) form, ρ = 4.090 g/cm³ (value given by en.wikipedia). The bar ±0.005 g/cm³ is ours.
* **Within.** The X-ray density of the zinc-blende cell: four formula units of molar mass
  97.474 g/mol in a cube of edge a = 5.4093 Å gives ρ = 4 M/(N_A a³) = 4.0905 g/cm³. The lattice
  constant is a standard tabulated value taken from memory, used here as a definition (it is
  itself measured, so this is a consistency check between two measured numbers through the
  crystal structure, not a first-principles prediction).
* **Excluded.** The density of zinc oxide, 5.61 g/cm³, lies far outside the bar.
* **Geometry.** Bond length a√3/4 ≈ 2.342 Å, (111) spacing a/√3 ≈ 3.123 Å, and the Bragg condition
  for Cu Kα₁ (1.5406 Å): sin θ = λ/(2d) ≈ 0.2466.
* **Photon energies.** E[eV] = 1239.84198/λ[nm] (hc/e, exact in the SI): the absorption edges of the
  cubic (3.54 eV) and hexagonal (3.91 eV) forms at 350.2 nm and 317.1 nm; the emission bands of
  ZnS:Ag (450 nm, 2.755 eV) and ZnS:Mn (590 nm, 2.101 eV) lie below the gap.
* **Fresnel loss.** R = ((n − 1)/(n + 1))² ≈ 0.165 for n = 2.3677, and the two-surface transmission of
  a non-absorbing plate with incoherent multiple reflections, (1 − R)/(1 + R) ≈ 0.717; for n = 2.2
  (infrared, approximate) R = 0.1406, T ≈ 0.753.
-/

namespace WikiPhysics.ZincSulfide

/-- Density of the zinc-blende cell, g/cm³: 4 formula units, molar mass M (g/mol), edge a (cm). -/
noncomputable def cellDensity (M a : ℝ) : ℝ := 4 * M / (NA * a ^ 3)

axiom rho_ZnS : ℝ
/-- ρ = 4.090 g/cm³; the bar ±0.005 is ours. -/
axiom rho_ZnS_bar : (pm 4.090 0.005).mem rho_ZnS

theorem density_within_error_bar : (pm 4.090 0.005).mem (cellDensity 97.474 5.4093e-8) := by
  unfold cellDensity NA pm Bar.mem; constructor <;> norm_num

theorem zinc_oxide_excluded : ¬ (pm 4.090 0.005).mem (5.61 : ℝ) := by
  unfold pm Bar.mem; rintro ⟨_, h⟩; norm_num at h

/-- Bond length a√3/4 with a = 5.4093 Å lies between 2.342 and 2.343 Å. -/
theorem bond_length : (2.342 : ℝ) < 5.4093 * Real.sqrt 3 / 4 ∧ 5.4093 * Real.sqrt 3 / 4 < (2.343 : ℝ) := by
  have l : (1.7319 : ℝ) < Real.sqrt 3 := by
    rw [Real.lt_sqrt (by norm_num)]; norm_num
  have u : Real.sqrt 3 < (1.7325 : ℝ) := by
    rw [Real.sqrt_lt' (by norm_num)]; norm_num
  constructor <;> linarith

/-- (111) spacing a/√3: its square is a²/3, between 3.123² and 3.1231². -/
theorem d111_sq : (3.123 : ℝ) ^ 2 < 5.4093 ^ 2 / 3 ∧ (5.4093 : ℝ) ^ 2 / 3 < 3.1231 ^ 2 := by
  constructor <;> norm_num

/-- Bragg: sin θ = λ/(2 d₁₁₁) for Cu Kα₁, with d₁₁₁ between 3.123 and 3.1231 Å. -/
theorem bragg_sin : (0.2466 : ℝ) < 1.5406 / (2 * 3.1231) ∧ (1.5406 : ℝ) / (2 * 3.123) < 0.2467 := by
  constructor <;> norm_num

/-- hc/e in eV·nm, from the exact SI constants. -/
theorem hc_over_e : (1239.84 : ℝ) < h * c / e * 1e9 ∧ h * c / e * 1e9 < (1239.85 : ℝ) := by
  unfold h c e; constructor <;> norm_num

theorem absorption_edges :
    (350.2 : ℝ) < 1239.84198 / 3.54 ∧ (1239.84198 : ℝ) / 3.54 < 350.3 ∧
      (317.0 : ℝ) < 1239.84198 / 3.91 ∧ (1239.84198 : ℝ) / 3.91 < 317.2 := by
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩

theorem emission_below_gap :
    (1239.84198 : ℝ) / 450 < 2.76 ∧ (2.75 : ℝ) < 1239.84198 / 450 ∧
      (1239.84198 : ℝ) / 590 < 2.11 ∧ (2.10 : ℝ) < 1239.84198 / 590 ∧
      (1239.84198 : ℝ) / 450 < 3.54 := by
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

/-- Fresnel reflectance at normal incidence. -/
noncomputable def fresnelR (n : ℝ) : ℝ := ((n - 1) / (n + 1)) ^ 2

/-- Plate transmission with incoherent multiple reflections: (1 − R)²/(1 − R²) = (1 − R)/(1 + R). -/
theorem plate_transmission (R : ℝ) (h0 : R < 1) (h1 : 0 ≤ R) :
    (1 - R) ^ 2 / (1 - R ^ 2) = (1 - R) / (1 + R) := by
  have ha : 1 - R ≠ 0 := by linarith
  have hb : 1 + R ≠ 0 := by linarith
  have hc : 1 - R ^ 2 = (1 - R) * (1 + R) := by ring
  rw [hc]; first | (field_simp; ring) | field_simp

theorem fresnel_visible :
    (0.1649 : ℝ) < fresnelR 2.3677 ∧ fresnelR 2.3677 < 0.1650 ∧
      (0.7168 : ℝ) < (1 - fresnelR 2.3677) / (1 + fresnelR 2.3677) ∧
      (1 - fresnelR 2.3677) / (1 + fresnelR 2.3677) < 0.7169 := by
  unfold fresnelR; refine ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩

theorem fresnel_infrared :
    fresnelR 2.2 = 0.140625 ∧ (0.7534 : ℝ) < (1 - 0.140625) / (1 + 0.140625) ∧
      (1 - 0.140625 : ℝ) / (1 + 0.140625) < 0.7535 := by
  unfold fresnelR; refine ⟨by norm_num, by norm_num, by norm_num⟩

end WikiPhysics.ZincSulfide
