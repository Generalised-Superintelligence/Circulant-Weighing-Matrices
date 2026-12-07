import CirculantWeighing.Basic

/-!
# The lifting rule

Let `E` and `S` be ternary sequences of length `m` with `E Ē + S S̄ = k` and `E S̄ = 0` in the group
ring of `ℤ/m`, where `Ē(x) = E(x⁻¹)`. Then for every `t ≥ 2` the sequence `E(x^t) + x S(x^t)` of
length `m t` is the first row of a circulant weighing matrix `CW(m t, k)`, and it is proper when
`E` and `S` are nonzero at `0`. This is Lemma 1 and Corollary 2 of Sitjar's paper, stated there
over the group ring; here it is proved from the definitions.
-/

namespace CirculantWeighing

/-- The sequence of length `m t` with `E q` at `q t`, `S q` at `q t + 1` and `0` elsewhere: the
first row of `E(x^t) + x S(x^t)` when `E` and `S` have length `m`. -/
def lift (t : Nat) (E S : Nat → Int) (z : Nat) : Int :=
  if z % t = 0 then E (z / t) else if z % t = 1 then S (z / t) else 0

/-- The periodic cross-correlation of `E` and `S` at shift `s`. -/
def xcorr (m : Nat) (E S : Nat → Int) (s : Nat) : Int := sumTo m (fun q => E q * S ((q + s) % m))

theorem block_mod {m t x ρ : Nat} (hm : 0 < m) (hρ : ρ < t) :
    (x * t + ρ) % (m * t) = x % m * t + ρ := by
  have h1 : x * t + ρ = (x % m * t + ρ) + m * t * (x / m) := by
    have := Nat.mod_add_div x m
    calc x * t + ρ = (x % m + m * (x / m)) * t + ρ := by rw [this]
      _ = _ := by rw [Nat.add_mul, Nat.mul_right_comm m (x / m) t]; omega
  rw [h1, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt]
  have h3 : (x % m + 1) * t ≤ m * t := Nat.mul_le_mul_right t (Nat.mod_lt x hm)
  rw [Nat.add_mul, Nat.one_mul] at h3
  omega

theorem lift_block (t : Nat) (E S : Nat → Int) (y ρ : Nat) (hρ : ρ < t) :
    lift t E S (y * t + ρ) = if ρ = 0 then E y else if ρ = 1 then S y else 0 := by
  have h1 : (y * t + ρ) % t = ρ := by
    rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hρ]
  have h2 : (y * t + ρ) / t = y := by
    rw [Nat.mul_comm, Nat.mul_add_div (by omega), Nat.div_eq_of_lt hρ, Nat.add_zero]
  simp only [lift, h1, h2]

/-- The value of the lift at `x t + ρ` read modulo `m t`. -/
theorem lift_at {m t : Nat} (E S : Nat → Int) (hm : 0 < m) (x ρ : Nat) (hρ : ρ < t) :
    lift t E S ((x * t + ρ) % (m * t)) =
      if ρ = 0 then E (x % m) else if ρ = 1 then S (x % m) else 0 := by
  rw [block_mod hm hρ, lift_block t E S _ ρ hρ]

/-- Within one block only the first two places carry entries. -/
theorem sumTo_block {t : Nat} (ht : 2 ≤ t) (E S : Nat → Int) (q : Nat) (g : Nat → Int) :
    sumTo t (fun τ => lift t E S (q * t + τ) * g τ) = E q * g 0 + S q * g 1 := by
  obtain ⟨t', rfl⟩ : ∃ t', t = 2 + t' := ⟨t - 2, by omega⟩
  have e0 : lift (2 + t') E S (q * (2 + t') + 0) = E q := by
    simpa using lift_block (2 + t') E S q 0 (by omega)
  have e1 : lift (2 + t') E S (q * (2 + t') + 1) = S q := by
    simpa using lift_block (2 + t') E S q 1 (by omega)
  rw [sumTo_append, sumTo_eq_zero (f := fun i => _ * g (2 + i))]
  · simp only [sumTo_succ, sumTo_zero, e0, e1, Int.zero_add, Int.add_zero]
  · intro i _
    rw [lift_block _ E S q (2 + i) (by omega)]
    simp only [show ¬2 + i = 0 by omega, show ¬2 + i = 1 by omega, ite_false, Int.zero_mul]

theorem ite_distrib3 (c₀ c₁ c₂ : Prop) [Decidable c₀] [Decidable c₁] [Decidable c₂]
    (a b x y z w : Int) :
    a * ((if c₀ then x else 0) + (if c₁ then y else 0)) +
      b * ((if c₀ then z else 0) + (if c₂ then w else 0)) =
    ((if c₀ then a * x + b * z else 0) + (if c₁ then a * y else 0)) +
      (if c₂ then b * w else 0) := by
  by_cases h₀ : c₀ <;> by_cases h₁ : c₁ <;> by_cases h₂ : c₂ <;>
    simp only [h₀, h₁, h₂, ite_true, ite_false, Int.mul_add, Int.mul_zero, Int.add_zero,
      Int.zero_add] <;> omega

theorem sumTo_ite (n : Nat) (c : Prop) [Decidable c] (f : Nat → Int) :
    sumTo n (fun q => if c then f q else 0) = if c then sumTo n f else 0 := by
  by_cases h : c
  · simp only [h, ite_true]
  · simp only [h, ite_false]; exact sumTo_eq_zero (fun _ _ => rfl)

/-- The autocorrelation of the lift, block by block. With `s = σ t + ρ`, `ρ < t`, only
`ρ = 0`, `ρ = 1` and `ρ = t - 1` can contribute. -/
theorem corr_lift {m t : Nat} (E S : Nat → Int) (hm : 0 < m) (ht : 2 ≤ t) (s : Nat) :
    corr (m * t) (lift t E S) s =
      (if s % t = 0 then corr m E (s / t) + corr m S (s / t) else 0) +
      (if s % t = 1 then xcorr m E S (s / t) else 0) +
      (if s % t + 1 = t then xcorr m S E (s / t + 1) else 0) := by
  have hs : s = s / t * t + s % t := by rw [Nat.mul_comm]; exact (Nat.div_add_mod s t).symm
  have hρ : s % t < t := Nat.mod_lt _ (by omega)
  generalize s / t = σ at hs
  generalize s % t = ρ at hs hρ
  subst hs
  unfold corr
  rw [sumTo_blocks]
  have hA : ∀ q, lift t E S ((q * t + 0 + (σ * t + ρ)) % (m * t)) =
      (if ρ = 0 then E ((q + σ) % m) else 0) + (if ρ = 1 then S ((q + σ) % m) else 0) := by
    intro q
    rw [show q * t + 0 + (σ * t + ρ) = (q + σ) * t + ρ by rw [Nat.add_mul]; omega,
      lift_at E S hm _ _ hρ]
    by_cases h0 : ρ = 0 <;> by_cases h1 : ρ = 1 <;> simp [h0, h1] <;> omega
  have hB : ∀ q, lift t E S ((q * t + 1 + (σ * t + ρ)) % (m * t)) =
      (if ρ = 0 then S ((q + σ) % m) else 0) +
      (if ρ + 1 = t then E ((q + (σ + 1)) % m) else 0) := by
    intro q
    by_cases hl : ρ + 1 < t
    · rw [show q * t + 1 + (σ * t + ρ) = (q + σ) * t + (ρ + 1) by rw [Nat.add_mul]; omega,
        lift_at E S hm _ _ hl]
      by_cases h0 : ρ = 0 <;> simp [h0, show ρ + 1 ≠ t by omega, show (1 : Nat) ≠ t by omega]
    · rw [show q * t + 1 + (σ * t + ρ) = (q + (σ + 1)) * t + 0 by
          rw [Nat.add_mul, Nat.add_mul, Nat.one_mul]; omega,
        lift_at E S hm _ _ (by omega)]
      simp [show ρ ≠ 0 by omega, show ρ + 1 = t by omega]
  have hblock : ∀ q, sumTo t (fun τ => lift t E S (q * t + τ) *
      lift t E S ((q * t + τ + (σ * t + ρ)) % (m * t))) =
      ((if ρ = 0 then E q * E ((q + σ) % m) + S q * S ((q + σ) % m) else 0) +
        (if ρ = 1 then E q * S ((q + σ) % m) else 0)) +
      (if ρ + 1 = t then S q * E ((q + (σ + 1)) % m) else 0) := by
    intro q
    rw [sumTo_block ht E S q (fun τ => lift t E S ((q * t + τ + (σ * t + ρ)) % (m * t))), hA, hB]
    exact ite_distrib3 _ _ _ _ _ _ _ _ _
  rw [sumTo_congr (fun q _ => hblock q), sumTo_add, sumTo_add, sumTo_ite, sumTo_ite, sumTo_ite,
    sumTo_add]
  rfl

/-- `S Ē = 0` follows from `E S̄ = 0`: reverse the cross-correlation. -/
theorem xcorr_swap {m : Nat} (hm : 0 < m) (E S : Nat → Int) (c : Nat) :
    xcorr m S E c = xcorr m E S ((m - c % m) % m) := by
  unfold xcorr
  rw [← sumTo_rotate m c (fun q => E q * S ((q + (m - c % m) % m) % m))]
  apply sumTo_congr
  intro q hq
  have : ((q + c) % m + (m - c % m) % m) % m = q := by
    rw [← Nat.add_mod]
    have h1 := Nat.mod_add_div c m
    have h2 := Nat.mod_lt c hm
    rw [show q + c + (m - c % m) = q + m * (c / m + 1) by rw [Nat.mul_succ]; omega,
      Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hq]
  simp only [this, Int.mul_comm]

/-- The autocorrelation is symmetric: `corr n a s = corr n a (n - s)`. -/
theorem corr_symm {n : Nat} (hn : 0 < n) (a : Nat → Int) (s : Nat) :
    corr n a s = corr n a ((n - s % n) % n) :=
  xcorr_swap hn a a s

/-- A condition on the autocorrelation that is invariant under `s ↦ n - s` need only be checked
for `s ≤ n / 2`. -/
theorem corr_half {n : Nat} {a : Nat → Int} {f : Nat → Int} (hn : 0 < n)
    (hf : ∀ s, s < n → f ((n - s) % n) = f s)
    (h : ∀ s, s < n / 2 + 1 → corr n a s = f s) (s : Nat) (hs : s < n) : corr n a s = f s := by
  by_cases hle : s < n / 2 + 1
  · exact h s hle
  · have e : (n - s % n) % n = n - s := by
      rw [Nat.mod_eq_of_lt hs, Nat.mod_eq_of_lt (by omega)]
    rw [corr_symm hn, e, h _ (by omega), ← hf s hs, Nat.mod_eq_of_lt (by omega)]

/-- The target `k δ` of a weighing matrix is invariant under `s ↦ n - s`. -/
theorem delta_symm (n : Nat) (k : Int) (s : Nat) (hs : s < n) :
    (if (n - s) % n = 0 then k else 0) = if s = 0 then k else 0 := by
  by_cases h : s = 0
  · subst h; simp
  · rw [Nat.mod_eq_of_lt (by omega)]
    simp [h, show n - s ≠ 0 by omega]

/-- **The lifting rule.** If `E Ē + S S̄ = k` and `E S̄ = 0` over `ℤ/m`, then `E(x^t) + x S(x^t)`
is the first row of a `CW(m t, k)` for every `t ≥ 2`. -/
theorem lift_isCW {m t k : Nat} {E S : Nat → Int} (hm : 0 < m) (ht : 2 ≤ t)
    (hE : IsTernary m E) (hS : IsTernary m S)
    (hauto : ∀ s, s < m → corr m E s + corr m S s = if s = 0 then (k : Int) else 0)
    (hcross : ∀ s, s < m → xcorr m E S s = 0) :
    IsCW (m * t) k (lift t E S) := by
  rw [isCW_iff]
  constructor
  · intro z hz
    have hq : z / t < m := (Nat.div_lt_iff_lt_mul (by omega)).mpr hz
    unfold lift
    split
    · exact hE _ hq
    · split
      · exact hS _ hq
      · exact Or.inl rfl
  · intro s hs
    have hq : s / t < m := (Nat.div_lt_iff_lt_mul (by omega)).mpr hs
    have hsw : xcorr m S E (s / t + 1) = 0 := by
      rw [xcorr_swap hm]; exact hcross _ (Nat.mod_lt _ hm)
    rw [corr_lift E S hm ht s, hsw, hcross _ hq]
    have hs0 : s = 0 ↔ s % t = 0 ∧ s / t = 0 := by
      constructor
      · rintro rfl; simp
      · intro ⟨h1, h2⟩; have := Nat.div_add_mod s t; rw [h1, h2] at this; omega
    by_cases h0 : s % t = 0
    · rw [hauto _ hq]
      by_cases h : s / t = 0
      · simp [hs0.mpr ⟨h0, h⟩]
      · simp [h0, h, show s ≠ 0 from fun e => h (hs0.mp e).2]
    · simp [h0, show s ≠ 0 from fun e => h0 (hs0.mp e).1]

/-- The cross-correlation vanishes when `S` has period `d` and `E` sums to `0` on every residue
class mod `d`: write `q = l d + r`; then `S (q + s) = S (r + s)`, and the sum over `l` of
`E (l d + r)` is `0`. -/
theorem xcorr_eq_zero_of_periodic {q d : Nat} {E S : Nat → Int} (hq : 0 < q) (hd : 0 < d)
    (hE : ∀ r, r < d → sumTo q (fun l => E (l * d + r)) = 0)
    (hS : ∀ i, i < q * d → S ((i + d) % (q * d)) = S i) (s : Nat) :
    xcorr (q * d) E S s = 0 := by
  have hm : 0 < q * d := Nat.mul_pos hq hd
  have hper : ∀ l i, S ((i + l * d) % (q * d)) = S (i % (q * d)) := by
    intro l
    induction l with
    | zero => intro i; simp
    | succ l ih =>
      intro i
      rw [Nat.add_mul, Nat.one_mul, ← Nat.add_assoc, ← Nat.mod_add_mod, hS _ (Nat.mod_lt _ hm),
        ih]
  unfold xcorr
  rw [sumTo_blocks q d]
  have e : ∀ l r, E (l * d + r) * S ((l * d + r + s) % (q * d)) =
      E (l * d + r) * S ((r + s) % (q * d)) := by
    intro l r
    rw [show l * d + r + s = r + s + l * d by omega, hper]
  simp only [e]
  rw [sumTo_comm]
  apply sumTo_eq_zero
  intro r hr
  rw [sumTo_mul_right, hE r hr, Int.zero_mul]

/-- The lift is proper when `E` and `S` are nonzero at `0`: its support contains `0` and `1`. -/
theorem lift_isProper {m t : Nat} {E S : Nat → Int} (hm : 0 < m) (ht : 2 ≤ t)
    (hE0 : E 0 ≠ 0) (hS0 : S 0 ≠ 0) : IsProper (m * t) (lift t E S) := by
  apply isProper_of_zero_one
  · have := Nat.mul_le_mul hm ht; omega
  · simpa [lift] using hE0
  · have h1 : 1 % t = 1 := Nat.mod_eq_of_lt (by omega)
    have h2 : 1 / t = 0 := Nat.div_eq_of_lt (by omega)
    simpa [lift, h1, h2] using hS0

end CirculantWeighing
