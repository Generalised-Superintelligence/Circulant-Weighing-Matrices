import CirculantWeighing.Check
import CirculantWeighing.Data36

/-!
# Six proper `CW(120, 36)` and twelve proper `CW(180, 36)` (GSI-R-0005)

Each row is checked against the definition, and the rows of each order are pairwise
inequivalent under shifts, multipliers and negation. Tan (2018), Theorem 4.24, states that no
`CW(120, 36)` exists; version 1.3 of the La Jolla repository lists `CW(180, 36)` “Open”.
Completeness of the two lists is not claimed here.

The kernel checks each row separately; the theorems that collect the rows raise `maxHeartbeats`.
-/

namespace CirculantWeighing

/-- The first row of class `i` of `CW(120, 36)`, `i < 6`. -/
def row120 (i : Nat) : Nat → Int := seq (cls120P i) (cls120N i)

/-- The first row of class `i` of `CW(180, 36)`, `i < 12`. -/
def row180 (i : Nat) : Nat → Int := seq (cls180P i) (cls180N i)

/-- Row `i` is a proper `CW(120, 36)`, and no other row is equivalent to it. The searches are
anchored at the first position of `1` in row `i`. -/
def check120 (i : Nat) : Bool :=
  cwB 120 36 (cls120P i) (cls120N i) && properB 120 (row120 i) &&
    allBelow 6 fun j => j == i ||
      inequivB 120 (cls120P j, cls120N j) (cls120P i, cls120N i) ((cls120P i).headD 0)

/-- Row `i` is a proper `CW(180, 36)`, and no other row is equivalent to it. -/
def check180 (i : Nat) : Bool :=
  cwB 180 36 (cls180P i) (cls180N i) && properB 180 (row180 i) &&
    allBelow 12 fun j => j == i ||
      inequivB 180 (cls180P j, cls180N j) (cls180P i, cls180N i) ((cls180P i).headD 0)

set_option maxHeartbeats 4000000 in
theorem check120_eq (i : Nat) (hi : i < 6) : check120 i = true := by
  iterate 6 (rcases i with _ | i; · decide +kernel)
  omega

set_option maxHeartbeats 4000000 in
theorem check180_eq (i : Nat) (hi : i < 12) : check180 i = true := by
  iterate 12 (rcases i with _ | i; · decide +kernel)
  omega

/-- **Six proper `CW(120, 36)`.** -/
theorem cw120 (i : Nat) (hi : i < 6) : IsCW 120 36 (row120 i) ∧ IsProper 120 (row120 i) := by
  have h := check120_eq i hi
  simp only [check120, Bool.and_eq_true] at h
  exact ⟨isCW_of h.1.1, isProper_of (by decide) h.1.2⟩

/-- **Twelve proper `CW(180, 36)`.** -/
theorem cw180 (i : Nat) (hi : i < 12) : IsCW 180 36 (row180 i) ∧ IsProper 180 (row180 i) := by
  have h := check180_eq i hi
  simp only [check180, Bool.and_eq_true] at h
  exact ⟨isCW_of h.1.1, isProper_of (by decide) h.1.2⟩

/-- The six classes of `CW(120, 36)` are pairwise inequivalent. -/
theorem cw120_inequivalent (i j : Nat) (hi : i < 6) (hj : j < 6) (hij : i ≠ j) :
    ¬ Equivalent 120 (row120 i) (row120 j) := by
  have ha := check120_eq i hi
  have hb := check120_eq j hj
  simp only [check120, Bool.and_eq_true] at ha hb
  have := of_allBelow hb.2 i hi
  simp only [Bool.or_eq_true, beq_iff_eq, hij, false_or] at this
  exact not_equivalent (a := (cls120P i, cls120N i)) (b := (cls120P j, cls120N j))
    (supportB_of_cwB ha.1.1) (supportB_of_cwB hb.1.1) this

/-- The twelve classes of `CW(180, 36)` are pairwise inequivalent. -/
theorem cw180_inequivalent (i j : Nat) (hi : i < 12) (hj : j < 12) (hij : i ≠ j) :
    ¬ Equivalent 180 (row180 i) (row180 j) := by
  have ha := check180_eq i hi
  have hb := check180_eq j hj
  simp only [check180, Bool.and_eq_true] at ha hb
  have := of_allBelow hb.2 i hi
  simp only [Bool.or_eq_true, beq_iff_eq, hij, false_or] at this
  exact not_equivalent (a := (cls180P i, cls180N i)) (b := (cls180P j, cls180N j))
    (supportB_of_cwB ha.1.1) (supportB_of_cwB hb.1.1) this

end CirculantWeighing
