import CirculantWeighing.Check
import CirculantWeighing.Data36

/-!
# Weight 4: `CW(2m, 4)` for every `m ≥ 2`

With `y = x^m`, the row `a = -1 + x + x^m + x^(m+1) = (x - 1) + y (x + 1)` is the lift of
`E = -1 + y` and `S = 1 + y` over `ℤ/2`. Version 1.3 of the La Jolla repository lists 199 of these
orders “No”.
-/

namespace CirculantWeighing

/-- `E = -1 + y` over `ℤ/2`. -/
def E4 : Nat → Int := seq [1] [0]

/-- `S = 1 + y` over `ℤ/2`. -/
def S4 : Nat → Int := seq [0, 1] []

/-- The row `-1 + x + x^m + x^(m+1)` of length `2m`. -/
def row4 (m : Nat) (z : Nat) : Int :=
  if z = 0 then -1 else if z = 1 ∨ z = m ∨ z = m + 1 then 1 else 0

theorem base4 : liftB 2 4 [1] [0] [0, 1] [] = true := by decide +kernel

theorem row4_eq_lift {m : Nat} (hm : 2 ≤ m) (z : Nat) (hz : z < 2 * m) :
    row4 m z = lift m E4 S4 z := by
  have hE0 : E4 0 = -1 := by decide
  have hE1 : E4 1 = 1 := by decide
  have hS0 : S4 0 = 1 := by decide
  have hS1 : S4 1 = 1 := by decide
  unfold row4 lift
  by_cases h : z < m
  · rw [Nat.mod_eq_of_lt h, Nat.div_eq_of_lt h]
    rcases (show z = 0 ∨ z = 1 ∨ 2 ≤ z by omega) with rfl | rfl | h2
    · simp [hE0]
    · simp [hS0]
    · simp [show z ≠ 0 by omega, show z ≠ 1 by omega, show z ≠ m by omega,
        show z ≠ m + 1 by omega]
  · have e1 : z % m = z - m := by rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
    have e2 : z / m = 1 := by
      rw [Nat.div_eq_sub_div (by omega) (by omega), Nat.div_eq_of_lt (by omega)]
    rw [e1, e2]
    rcases (show z = m ∨ z = m + 1 ∨ m + 2 ≤ z by omega) with rfl | rfl | h2
    · simp [hE1, show z ≠ 0 by omega]
    · simp [hS1]
    · simp [show z ≠ 0 by omega, show z ≠ 1 by omega, show z ≠ m by omega,
        show z ≠ m + 1 by omega, show z - m ≠ 0 by omega, show z - m ≠ 1 by omega]

/-- **Weight 4.** For every `m ≥ 2`, `-1 + x + x^m + x^(m+1)` is the first row of a proper
`CW(2m, 4)`. -/
theorem weight4 (m : Nat) (hm : 2 ≤ m) : IsCW (2 * m) 4 (row4 m) ∧ IsProper (2 * m) (row4 m) := by
  have ⟨h1, h2⟩ := lift_of (by decide) base4 m hm
  have e : ∀ z, z < 2 * m → lift m E4 S4 z = row4 m z := fun z hz => (row4_eq_lift hm z hz).symm
  exact ⟨isCW_congr e h1, isProper_congr e h2⟩

theorem orders4_length : orders4.length = 199 := by decide +kernel

/-- The 199 orders of weight 4 listed “No” in La Jolla version 1.3 have proper matrices. For each
`n` the row is `-1 + x + x^(n/2) + x^(n/2 + 1)`, the row of `checks/gsi-r-0005/lj_weight4.json`. -/
theorem weight4_orders :
    ∀ n ∈ orders4, IsCW n 4 (row4 (n / 2)) ∧ IsProper n (row4 (n / 2)) := by
  have h : ∀ n ∈ orders4, 2 ≤ n / 2 ∧ 2 * (n / 2) = n := by decide +kernel
  intro n hn
  obtain ⟨h1, h2⟩ := h n hn
  have := weight4 (n / 2) h1
  rwa [h2] at this

end CirculantWeighing
