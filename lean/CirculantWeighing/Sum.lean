/-!
# Finite sums

Integer sums over `0, 1, …, n - 1`, with the rearrangements the proofs need, and a bounded
universal quantifier that the kernel can evaluate.
-/

namespace CirculantWeighing

/-- `sumTo n f = f 0 + f 1 + ⋯ + f (n - 1)`. -/
def sumTo : Nat → (Nat → Int) → Int
  | 0, _ => 0
  | n + 1, f => sumTo n f + f n

@[simp] theorem sumTo_zero (f : Nat → Int) : sumTo 0 f = 0 := rfl

theorem sumTo_succ (n : Nat) (f : Nat → Int) : sumTo (n + 1) f = sumTo n f + f n := rfl

theorem sumTo_congr {n : Nat} {f g : Nat → Int} (h : ∀ i, i < n → f i = g i) :
    sumTo n f = sumTo n g := by
  induction n with
  | zero => rfl
  | succ n ih => rw [sumTo_succ, sumTo_succ, ih (fun i hi => h i (by omega)), h n (by omega)]

theorem sumTo_eq_zero {n : Nat} {f : Nat → Int} (h : ∀ i, i < n → f i = 0) : sumTo n f = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [sumTo_succ, ih (fun i hi => h i (by omega)), h n (by omega)]; rfl

theorem sumTo_add (n : Nat) (f g : Nat → Int) :
    sumTo n (fun i => f i + g i) = sumTo n f + sumTo n g := by
  induction n with
  | zero => rfl
  | succ n ih => rw [sumTo_succ, sumTo_succ, sumTo_succ, ih]; omega

theorem sumTo_sub (n : Nat) (f g : Nat → Int) :
    sumTo n (fun i => f i - g i) = sumTo n f - sumTo n g := by
  induction n with
  | zero => rfl
  | succ n ih => rw [sumTo_succ, sumTo_succ, sumTo_succ, ih]; omega

/-- `Σ_{i < m} [i = j] g i = g j` for `j < m`. -/
theorem sumTo_delta (m j : Nat) (hj : j < m) (g : Nat → Int) :
    sumTo m (fun i => (if i = j then (1 : Int) else 0) * g i) = g j := by
  induction m with
  | zero => omega
  | succ m ih =>
    rw [sumTo_succ]
    by_cases h : j = m
    · subst h
      rw [sumTo_eq_zero (fun i hi => by simp [show i ≠ j by omega])]
      simp
    · rw [ih (by omega)]
      simp [show m ≠ j by omega]

theorem sumTo_append (m n : Nat) (f : Nat → Int) :
    sumTo (m + n) f = sumTo m f + sumTo n (fun i => f (m + i)) := by
  induction n with
  | zero => simp [sumTo]
  | succ n ih => rw [← Nat.add_assoc, sumTo_succ, ih, sumTo_succ]; omega

/-- Split `0, …, m t - 1` into the blocks `q t, …, q t + t - 1`. -/
theorem sumTo_blocks (m t : Nat) (f : Nat → Int) :
    sumTo (m * t) f = sumTo m (fun q => sumTo t (fun τ => f (q * t + τ))) := by
  induction m with
  | zero => simp
  | succ m ih => rw [Nat.succ_mul, sumTo_append, ih, sumTo_succ]

theorem sumTo_mul_right (n : Nat) (f : Nat → Int) (c : Int) :
    sumTo n (fun i => f i * c) = sumTo n f * c := by
  induction n with
  | zero => simp
  | succ n ih => rw [sumTo_succ, sumTo_succ, ih, Int.add_mul]

/-- Exchange of the order of summation. -/
theorem sumTo_comm (m n : Nat) (f : Nat → Nat → Int) :
    sumTo m (fun i => sumTo n (fun j => f i j)) = sumTo n (fun j => sumTo m (fun i => f i j)) := by
  induction m with
  | zero => exact (sumTo_eq_zero (fun _ _ => rfl)).symm
  | succ m ih => rw [sumTo_succ, ih, ← sumTo_add]; rfl

theorem sumTo_rotate_aux (r k N : Nat) (g : Nat → Int) (hN : N = r + k) :
    sumTo (k + r) (fun x => g ((x + r) % N)) = sumTo (r + k) g := by
  rw [sumTo_append, sumTo_append]
  have h1 : sumTo k (fun x => g ((x + r) % N)) = sumTo k (fun i => g (r + i)) := by
    apply sumTo_congr; intro i hi; congr 1; rw [Nat.mod_eq_of_lt (by omega)]; omega
  have h2 : sumTo r (fun i => g ((k + i + r) % N)) = sumTo r g := by
    apply sumTo_congr; intro i hi; congr 1
    rw [show k + i + r = i + N by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
  rw [h1, h2]; omega

/-- A sum over `ℤ/n` is unchanged by a rotation `x ↦ x + s`. -/
theorem sumTo_rotate (n s : Nat) (f : Nat → Int) :
    sumTo n (fun x => f ((x + s) % n)) = sumTo n f := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rfl
  have e1 : sumTo n (fun x => f ((x + s) % n)) = sumTo n (fun x => f ((x + s % n) % n)) := by
    apply sumTo_congr; intro i _; congr 1; rw [Nat.add_mod i s, Nat.add_mod i (s % n), Nat.mod_mod]
  have hs : s % n < n := Nat.mod_lt _ hn
  rw [e1]
  generalize s % n = r at hs
  have h1 : sumTo n (fun x => f ((x + r) % n)) =
      sumTo ((n - r) + r) (fun x => f ((x + r) % n)) := by
    rw [Nat.sub_add_cancel (by omega)]
  have h2 : sumTo n f = sumTo (r + (n - r)) f := by rw [Nat.add_sub_cancel' (by omega)]
  rw [h1, h2]
  exact sumTo_rotate_aux r (n - r) n f (by omega)

/-! ## Bounded quantifiers that the kernel can evaluate

Both scan `0, 1, …, n - 1` upwards and stop at the first decisive index.
-/

/-- `allFrom k i p` is `true` when `p j` holds for `i ≤ j < i + k`. -/
def allFrom : Nat → Nat → (Nat → Bool) → Bool
  | 0, _, _ => true
  | k + 1, i, p => p i && allFrom k (i + 1) p

/-- `anyFrom k i p` is `true` when `p j` holds for some `i ≤ j < i + k`. -/
def anyFrom : Nat → Nat → (Nat → Bool) → Bool
  | 0, _, _ => false
  | k + 1, i, p => p i || anyFrom k (i + 1) p

/-- `allBelow n p` is `true` when `p i` holds for every `i < n`. -/
def allBelow (n : Nat) (p : Nat → Bool) : Bool := allFrom n 0 p

/-- `anyBelow n p` is `true` when `p i` holds for some `i < n`. -/
def anyBelow (n : Nat) (p : Nat → Bool) : Bool := anyFrom n 0 p

theorem of_allFrom {k i : Nat} {p : Nat → Bool} (h : allFrom k i p = true) :
    ∀ j, i ≤ j → j < i + k → p j = true := by
  induction k generalizing i with
  | zero => intro j _ _; omega
  | succ k ih =>
    simp only [allFrom, Bool.and_eq_true] at h
    intro j h1 h2
    rcases Nat.eq_or_lt_of_le h1 with rfl | h1
    · exact h.1
    · exact ih h.2 j (by omega) (by omega)

theorem anyFrom_of {k i j : Nat} {p : Nat → Bool} (h1 : i ≤ j) (h2 : j < i + k) (h : p j = true) :
    anyFrom k i p = true := by
  induction k generalizing i with
  | zero => omega
  | succ k ih =>
    simp only [anyFrom, Bool.or_eq_true]
    rcases Nat.eq_or_lt_of_le h1 with rfl | h1
    · exact Or.inl h
    · exact Or.inr (ih (by omega) (by omega))

theorem of_anyFrom {k i : Nat} {p : Nat → Bool} (h : anyFrom k i p = true) :
    ∃ j, i ≤ j ∧ j < i + k ∧ p j = true := by
  induction k generalizing i with
  | zero => simp [anyFrom] at h
  | succ k ih =>
    simp only [anyFrom, Bool.or_eq_true] at h
    rcases h with h | h
    · exact ⟨i, Nat.le_refl _, by omega, h⟩
    · obtain ⟨j, h1, h2, h3⟩ := ih h
      exact ⟨j, by omega, by omega, h3⟩

theorem of_allBelow {n : Nat} {p : Nat → Bool} (h : allBelow n p = true) :
    ∀ i, i < n → p i = true :=
  fun i hi => of_allFrom h i (Nat.zero_le _) (by omega)

theorem anyBelow_of {n i : Nat} {p : Nat → Bool} (hi : i < n) (h : p i = true) :
    anyBelow n p = true :=
  anyFrom_of (Nat.zero_le _) (by omega) h

theorem of_anyBelow {n : Nat} {p : Nat → Bool} (h : anyBelow n p = true) :
    ∃ i, i < n ∧ p i = true := by
  obtain ⟨j, _, h2, h3⟩ := of_anyFrom h
  exact ⟨j, by omega, h3⟩

end CirculantWeighing
