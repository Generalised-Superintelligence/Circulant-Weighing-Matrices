import CirculantWeighing.Weight100
import CirculantWeighing.Data100

/-!
# The 176 pairs of GSI-R-0023

The data file lists 16 sequences `B` and 11 sequences `C` of length 120; the pair of
`Weight100.lean` is the first of each. Write `H = 1 + x^24 + x^48 + x^72 + x^96`. Every `B` sums
to `0` on each residue class mod 24 and has `B B̄ = 100 - 20 H`; every `C` has period 24 and
`C C̄ = 20 H`. So each of the 176 pairs has `B B̄ + C C̄ = 100`, and `B C̄ = 0` because a sequence
of period 24 correlates to `0` with one that sums to `0` on every class mod 24. Each pair therefore
gives a proper `CW(120 r, 100)` for every `r ≥ 2`. The sequences of each list are pairwise
inequivalent under translation and sign. Completeness of the lists is not claimed.

The kernel checks each sequence separately, which keeps its working memory small; the theorems
that collect the rows therefore raise `maxHeartbeats`.
-/

namespace CirculantWeighing

/-- The `i`-th sequence `B` of the data file, `i < 16`. -/
def Bs (i : Nat) : Nat → Int := seq (bP i) (bN i)

/-- The `j`-th sequence `C` of the data file, `j < 11`. -/
def Cs (j : Nat) : Nat → Int := seq (cP j) (cN j)

theorem first_pair : bP 0 = BP ∧ bN 0 = BN ∧ cP 0 = CP ∧ cN 0 = CN := ⟨rfl, rfl, rfl, rfl⟩

/-- `100 - 20 H` at `x^s`. -/
def autoB (s : Nat) : Int := (if s = 0 then 100 else 0) - (if s % 24 = 0 then 20 else 0)

/-- `20 H` at `x^s`. -/
def autoC (s : Nat) : Int := if s % 24 = 0 then 20 else 0

theorem autoB_symm : ∀ s, s < 120 → autoB ((120 - s) % 120) = autoB s := by decide +kernel
theorem autoC_symm : ∀ s, s < 120 → autoC ((120 - s) % 120) = autoC s := by decide +kernel

/-- `Bᵢ` is nonzero at `0`, sums to `0` on every class mod 24, and `Bᵢ B̄ᵢ = 100 - 20 H` (checked
for `s ≤ 60`, which suffices by symmetry). -/
def checkB (i : Nat) : Bool :=
  supportB 120 (bP i) (bN i) && Bs i 0 != 0 &&
    (allBelow 24 fun r => sumTo 5 (fun l => Bs i (l * 24 + r)) == 0) &&
    allBelow 61 fun s => ccorr 120 (bP i) (bN i) (bP i) (bN i) s == autoB s

/-- `Cⱼ` is nonzero at `0`, has period 24, and `Cⱼ C̄ⱼ = 20 H` (checked for `s ≤ 60`). -/
def checkC (j : Nat) : Bool :=
  supportB 120 (cP j) (cN j) && Cs j 0 != 0 &&
    (allBelow 120 fun i => Cs j ((i + 24) % 120) == Cs j i) &&
    allBelow 61 fun s => ccorr 120 (cP j) (cN j) (cP j) (cN j) s == autoC s

set_option maxHeartbeats 4000000 in
theorem checkB_eq (i : Nat) (hi : i < 16) : checkB i = true := by
  iterate 16 (rcases i with _ | i; · decide +kernel)
  omega

set_option maxHeartbeats 4000000 in
theorem checkC_eq (j : Nat) (hj : j < 11) : checkC j = true := by
  iterate 11 (rcases j with _ | j; · decide +kernel)
  omega

/-- **All 176 pairs.** For `i < 16`, `j < 11` and every `r ≥ 2`, `Bᵢ(x^r) + x Cⱼ(x^r)` is the
first row of a proper `CW(120 r, 100)`. -/
theorem pairs100 (i j r : Nat) (hi : i < 16) (hj : j < 11) (hr : 2 ≤ r) :
    IsCW (120 * r) 100 (lift r (Bs i) (Cs j)) ∧ IsProper (120 * r) (lift r (Bs i) (Cs j)) := by
  have hB := checkB_eq i hi
  have hC := checkC_eq j hj
  simp only [checkB, checkC, Bool.and_eq_true, bne_iff_ne, ne_eq] at hB hC
  obtain ⟨⟨⟨hBs, hB0⟩, hBH⟩, hBB⟩ := hB
  obtain ⟨⟨⟨hCs, hC0⟩, hCp⟩, hCC⟩ := hC
  refine ⟨lift_isCW (by decide) hr (seq_ternary _ _ _) (seq_ternary _ _ _) (fun s hs => ?_)
    (fun s _ => ?_), lift_isProper (by decide) hr hB0 hC0⟩
  · have e1 : corr 120 (Bs i) s = autoB s := by
      refine corr_half (by decide) autoB_symm (fun s hs => ?_) s hs
      unfold corr Bs
      rw [sumTo_ccorr hBs]
      exact beq_iff_eq.mp (of_allBelow hBB s hs)
    have e2 : corr 120 (Cs j) s = autoC s := by
      refine corr_half (by decide) autoC_symm (fun s hs => ?_) s hs
      unfold corr Cs
      rw [sumTo_ccorr hCs]
      exact beq_iff_eq.mp (of_allBelow hCC s hs)
    rw [e1, e2]
    unfold autoB autoC
    by_cases h0 : s = 0
    · subst h0; rfl
    · by_cases h24 : s % 24 = 0 <;> simp [h0, h24]
  · show xcorr (5 * 24) (Bs i) (Cs j) s = 0
    exact xcorr_eq_zero_of_periodic (by decide) (by decide)
      (fun r hr => beq_iff_eq.mp (of_allBelow hBH r hr))
      (fun x hx => beq_iff_eq.mp (of_allBelow hCp x hx)) s

theorem supportB_B (i : Nat) (hi : i < 16) : supportB 120 (bP i) (bN i) = true := by
  have h := checkB_eq i hi
  simp only [checkB, Bool.and_eq_true] at h
  exact h.1.1.1

theorem supportB_C (j : Nat) (hj : j < 11) : supportB 120 (cP j) (cN j) = true := by
  have h := checkC_eq j hj
  simp only [checkC, Bool.and_eq_true] at h
  exact h.1.1.1

/-- No other `B` is a translate of `± Bᵢ`. The search is anchored at a point of the support of
`Bᵢ`. -/
def distinctB (i : Nat) : Bool := allBelow 16 fun j =>
  i == j || shiftInequivB 120 (bP j, bN j) (bP i, bN i) ((bP i).headD 0)

/-- No other `C` is a translate of `± Cⱼ`. -/
def distinctC (j : Nat) : Bool := allBelow 11 fun i =>
  i == j || shiftInequivB 120 (cP i, cN i) (cP j, cN j) ((cP j).headD 0)

set_option maxHeartbeats 4000000 in
theorem distinctB_eq (i : Nat) (hi : i < 16) : distinctB i = true := by
  iterate 16 (rcases i with _ | i; · decide +kernel)
  omega

set_option maxHeartbeats 4000000 in
theorem distinctC_eq (j : Nat) (hj : j < 11) : distinctC j = true := by
  iterate 11 (rcases j with _ | j; · decide +kernel)
  omega

/-- The 16 sequences `B` are pairwise inequivalent under translation and sign. -/
theorem Bs_inequivalent (i j : Nat) (hi : i < 16) (hj : j < 16) (hij : i ≠ j) :
    ¬ ShiftEquivalent 120 (Bs i) (Bs j) := by
  have := of_allBelow (distinctB_eq j hj) i hi
  simp only [Bool.or_eq_true, beq_iff_eq, Ne.symm hij, false_or] at this
  exact not_shiftEquivalent (supportB_B i hi) (supportB_B j hj) this

/-- The 11 sequences `C` are pairwise inequivalent under translation and sign. -/
theorem Cs_inequivalent (i j : Nat) (hi : i < 11) (hj : j < 11) (hij : i ≠ j) :
    ¬ ShiftEquivalent 120 (Cs i) (Cs j) := by
  have := of_allBelow (distinctC_eq j hj) i hi
  simp only [Bool.or_eq_true, beq_iff_eq, hij, false_or] at this
  exact not_shiftEquivalent (supportB_C i hi) (supportB_C j hj) this

end CirculantWeighing
