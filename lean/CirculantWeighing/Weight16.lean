import CirculantWeighing.Check
import CirculantWeighing.Data36

/-!
# Weight 16: `CW(14m, 16)` for every `m ≥ 2`

The row `A = (1 - X^(7m)) C(X^(2m)) + (1 + X^(7m)) X C(X^m)` with `C = -1 + X + X^2 + X^4`, the
construction in the proof of Theorem 6.2 of Arasu, Gordon and Zhang, is the lift of
`E = (1 - y^7) C(y^2)` and `S = (1 + y^7) C(y)` over `ℤ/14`. Version 1.3 of the La Jolla repository
lists the orders `98 j`, `j = 1, …, 10`, “No”.
-/

namespace CirculantWeighing

/-- The coefficient of `x^i` in `f g`, in `ℤ[x]/(x^m - 1)`. -/
def cconv (m : Nat) (f g : Nat → Int) (i : Nat) : Int :=
  sumTo m (fun j => f j * g ((i + m - j) % m))

/-- `E = (1 - y^7) C(y^2) = -1 - y + y^2 + y^4 + y^7 + y^8 - y^9 - y^11` over `ℤ/14`. -/
def E16 : Nat → Int := seq [2, 4, 7, 8] [0, 1, 9, 11]

/-- `S = (1 + y^7) C(y) = -1 + y + y^2 + y^4 - y^7 + y^8 + y^9 + y^11` over `ℤ/14`. -/
def S16 : Nat → Int := seq [1, 2, 4, 8, 9, 11] [0, 7]

theorem E16_eq : ∀ i, i < 14 → E16 i = cconv 14 (seq [0] [7]) (seq [2, 4, 8] [0]) i := by
  decide +kernel

theorem S16_eq : ∀ i, i < 14 → S16 i = cconv 14 (seq [0, 7] []) (seq [1, 2, 4] [0]) i := by
  decide +kernel

theorem base16 : liftB 14 16 [2, 4, 7, 8] [0, 1, 9, 11] [1, 2, 4, 8, 9, 11] [0, 7] = true := by
  decide +kernel

/-- **Weight 16.** For every `m ≥ 2`, `E(X^m) + X S(X^m)` is the first row of a proper
`CW(14m, 16)`. -/
theorem weight16 (m : Nat) (hm : 2 ≤ m) :
    IsCW (14 * m) 16 (lift m E16 S16) ∧ IsProper (14 * m) (lift m E16 S16) :=
  lift_of (by decide) base16 m hm

/-- The published row for `n = 98 j` is the row of the family with `m = 7 j`. -/
theorem rows16_eq : ∀ j, j < 10 → ∀ z, z < 98 * (j + 1) →
    seq (row16P j) (row16N j) z = lift (7 * (j + 1)) E16 S16 z := by
  decide +kernel

theorem orders16_eq : orders16 = (List.range 10).map (fun j => 98 * (j + 1)) := by decide

/-- The 10 orders of weight 16 listed “No” in La Jolla version 1.3 have proper matrices: the
published rows. -/
theorem weight16_rows (j : Nat) (hj : j < 10) :
    IsCW (98 * (j + 1)) 16 (seq (row16P j) (row16N j)) ∧
      IsProper (98 * (j + 1)) (seq (row16P j) (row16N j)) := by
  have ⟨h1, h2⟩ := weight16 (7 * (j + 1)) (by omega)
  rw [show 14 * (7 * (j + 1)) = 98 * (j + 1) by omega] at h1 h2
  have e : ∀ z, z < 98 * (j + 1) → lift (7 * (j + 1)) E16 S16 z =
      seq (row16P j) (row16N j) z :=
    fun z hz => (rows16_eq j hj z hz).symm
  exact ⟨isCW_congr e h1, isProper_congr e h2⟩

end CirculantWeighing
