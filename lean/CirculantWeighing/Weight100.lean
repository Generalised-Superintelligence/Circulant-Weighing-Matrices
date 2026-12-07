import CirculantWeighing.Check

/-!
# Weight 100: `CW(120 r, 100)` for every `r ≥ 2` (GSI-R-0023)

`B` and `C` are the two sequences of length 120 found by GSI's discovery engine. The kernel checks
the identities `B C⁽⁻¹⁾ = 0` and `B B⁽⁻¹⁾ + C C⁽⁻¹⁾ = 100` in `ℤ[x]/(x^120 - 1)`; the lifting rule
does the rest. For `r = 1` the identity `A₁ A₁⁽⁻¹⁾ = 100` still holds, but `B + x C` has entries
`±2`, so it is not the row of a weighing matrix.
-/

namespace CirculantWeighing

def BP : List Nat := [10, 24, 28, 29, 32, 34, 36, 38, 39, 40, 49, 50, 51, 53, 59, 65, 66, 71, 72,
  73, 76, 78, 81, 84, 85, 87, 89, 90, 94, 99, 102, 103, 107, 109, 112, 115, 116, 117, 118, 119]
def BN : List Nat := [0, 1, 2, 3, 4, 5, 6, 8, 11, 12, 15, 20, 22, 23, 31, 35, 37, 41, 42, 47, 54,
  58, 61, 63, 64, 67, 70, 75, 77, 86, 88, 93, 96, 97, 100, 105, 106, 108, 113, 114]
def CP : List Nat := [12, 36, 60, 84, 108]
def CN : List Nat := [0, 1, 13, 24, 25, 37, 48, 49, 61, 72, 73, 85, 96, 97, 109]

/-- `B`: `+1` at `BP`, `-1` at `BN`, as printed in the paper. -/
def B : Nat → Int := seq BP BN

/-- `C`: `+1` at `CP`, `-1` at `CN`, as printed in the paper. -/
def C : Nat → Int := seq CP CN

/-- The first row of `A_r = B(x^r) + x C(x^r)`, of length `120 r`. -/
def A (r : Nat) : Nat → Int := lift r B C

theorem base100 : liftB 120 100 BP BN CP CN = true := by decide +kernel

/-- **GSI-R-0023.** For every `r ≥ 2`, `A_r = B(x^r) + x C(x^r)` is the first row of a proper
`CW(120 r, 100)`. -/
theorem weight100 (r : Nat) (hr : 2 ≤ r) : IsCW (120 * r) 100 (A r) ∧ IsProper (120 * r) (A r) :=
  lift_of (by decide) base100 r hr

/-- The seven orders from 240 to 960 that version 2.0 of the La Jolla repository lists “Open” for
weight 100 have proper matrices. -/
theorem weight100_orders :
    ∀ n ∈ [240, 360, 480, 600, 720, 840, 960], ∃ a, IsCW n 100 a ∧ IsProper n a := by
  have h : ∀ n ∈ [240, 360, 480, 600, 720, 840, 960], 2 ≤ n / 120 ∧ 120 * (n / 120) = n := by
    decide
  intro n hn
  obtain ⟨h1, h2⟩ := h n hn
  rw [← h2]
  exact ⟨A (n / 120), weight100 (n / 120) h1⟩

/-- The first row of `A₁ = B + x C`, of length 120. -/
def A₁ (i : Nat) : Int := B i + C ((i + 119) % 120)

/-- At `r = 1`, `A₁ A₁⁽⁻¹⁾ = 100` holds ... -/
theorem A₁_corr : ∀ s, s < 120 → corr 120 A₁ s = if s = 0 then 100 else 0 := by
  decide +kernel

/-- ... but `A₁` has entries `2` and `-2`, so no weighing matrix of order 120 results. -/
theorem A₁_not_ternary : A₁ 1 = -2 ∧ A₁ 85 = 2 ∧ ¬ IsTernary 120 A₁ := by
  have h1 : A₁ 1 = -2 := by decide
  refine ⟨h1, by decide, fun h => ?_⟩
  rcases h 1 (by decide) with e | e | e <;> rw [h1] at e <;> exact absurd e (by decide)

end CirculantWeighing
