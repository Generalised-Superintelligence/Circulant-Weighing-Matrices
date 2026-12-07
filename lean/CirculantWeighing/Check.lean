import CirculantWeighing.Lift

/-!
# Certificates the kernel evaluates

Each Boolean test below comes with a proof that it implies the property it tests, so a statement
about given sequences is proved by evaluating the test with `decide +kernel`.

A sequence is given by the lists `P` and `N` of its positions of `1` and `-1`. Its values are read
from the bit masks of the lists, and correlations are computed by counting: for `a = seq P N` and
`b = seq P' N'`, `Σ_q a q · b (q + s)` is the number of `j ∈ P` with `j + s ∈ P'` plus those of
`N` in `N'`, minus the mixed counts. The kernel then works with natural numbers only.
-/

namespace CirculantWeighing

/-! ## Sequences from lists of positions -/

/-- Bit `i` of `M`, as the number `0` or `1`. -/
def bit (M i : Nat) : Nat := (M >>> i) % 2

/-- The bit mask of a list of positions. -/
def mask (l : List Nat) : Nat := l.foldl (fun acc i => acc ||| 1 <<< i) 0

/-- The sequence with `1` at the positions in `P`, `-1` at those in `N` and `0` elsewhere. (A
position in both lists would get `0`; `supportB` rules this out wherever it matters.) -/
def seq (P N : List Nat) (i : Nat) : Int := (bit (mask P) i : Int) - bit (mask N) i

theorem bit_le (M i : Nat) : bit M i ≤ 1 := by
  unfold bit; have := Nat.mod_lt (M >>> i) (by omega : 0 < 2); omega

/-- Every `seq P N` is ternary. -/
theorem seq_ternary (n : Nat) (P N : List Nat) : IsTernary n (seq P N) := by
  intro i _
  have h1 := bit_le (mask P) i
  have h2 := bit_le (mask N) i
  unfold seq
  omega

/-- The number of occurrences of `i` in `L`. -/
def occ (L : List Nat) (i : Nat) : Nat := (L.map fun j => if i == j then 1 else 0).sum

/-- The number of `j ∈ L` with bit `j + s mod m` of `M` set. -/
def hits (L : List Nat) (M m s : Nat) : Nat := (L.map fun j => bit M ((j + s) % m)).sum

/-- `P` and `N` are the positions of `1` and `-1` in `seq P N` on `0, …, m - 1`, each listed
once, and they are disjoint. -/
def supportB (m : Nat) (P N : List Nat) : Bool :=
  (P ++ N).all (· < m) && allBelow m fun i =>
    bit (mask P) i == occ P i && bit (mask N) i == occ N i && occ P i * occ N i == 0

theorem sumTo_occ (m : Nat) (L : List Nat) (hL : ∀ j ∈ L, j < m) (g : Nat → Int) :
    sumTo m (fun i => (occ L i : Int) * g i) = (L.map g).sum := by
  induction L with
  | nil => exact sumTo_eq_zero (fun i _ => by simp [occ])
  | cons j L ih =>
    have hj := hL j (List.mem_cons_self ..)
    have hL' := ih (fun x hx => hL x (List.mem_cons_of_mem _ hx))
    have e : ∀ i, (occ (j :: L) i : Int) * g i =
        (if i = j then (1 : Int) else 0) * g i + (occ L i : Int) * g i := by
      intro i
      by_cases h : i = j <;> simp [occ, h, beq_iff_eq, Int.add_mul]
    rw [sumTo_congr (fun i _ => e i), sumTo_add, sumTo_delta m j hj, hL']
    simp

theorem sum_map_sub (L : List Nat) (f g : Nat → Nat) :
    (L.map fun j => (f j : Int) - g j).sum = ((L.map f).sum : Int) - ((L.map g).sum : Nat) := by
  induction L with
  | nil => rfl
  | cons j L ih => simp only [List.map_cons, List.sum_cons, ih]; push_cast; omega

/-- The correlation `Σ_q a q · b (q + s)` of `a = seq P N` and `b = seq P' N'`, by counting. -/
def ccorr (m : Nat) (P N P' N' : List Nat) (s : Nat) : Int :=
  ((hits P (mask P') m s + hits N (mask N') m s : Nat) : Int) -
    ((hits P (mask N') m s + hits N (mask P') m s : Nat) : Int)

theorem supportB_lt {m : Nat} {P N : List Nat} (h : supportB m P N = true) :
    ∀ j ∈ P ++ N, j < m := by
  simp only [supportB, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h
  exact h.1

theorem supportB_at {m : Nat} {P N : List Nat} (h : supportB m P N = true) {i : Nat}
    (hi : i < m) :
    bit (mask P) i = occ P i ∧ bit (mask N) i = occ N i ∧ occ P i * occ N i = 0 := by
  simp only [supportB, Bool.and_eq_true] at h
  have := of_allBelow h.2 i hi
  simp only [Bool.and_eq_true, beq_iff_eq] at this
  exact ⟨this.1.1, this.1.2, this.2⟩

theorem sumTo_ccorr {m : Nat} {P N : List Nat} (h : supportB m P N = true) (P' N' : List Nat)
    (s : Nat) :
    sumTo m (fun q => seq P N q * seq P' N' ((q + s) % m)) = ccorr m P N P' N' s := by
  have hP : ∀ j ∈ P, j < m := fun j hj => supportB_lt h j (List.mem_append_left _ hj)
  have hN : ∀ j ∈ N, j < m := fun j hj => supportB_lt h j (List.mem_append_right _ hj)
  have e : ∀ q, q < m → seq P N q * seq P' N' ((q + s) % m) =
      (occ P q : Int) * seq P' N' ((q + s) % m) - (occ N q : Int) * seq P' N' ((q + s) % m) := by
    intro q hq
    obtain ⟨h1, h2, _⟩ := supportB_at h hq
    rw [seq, h1, h2, Int.sub_mul]
  rw [sumTo_congr e, sumTo_sub, sumTo_occ m P hP, sumTo_occ m N hN]
  unfold ccorr hits
  simp only [seq]
  rw [sum_map_sub, sum_map_sub]
  push_cast
  omega

/-! ## Weighing matrices and properness -/

/-- `seq P N` is the first row of a `CW(n, k)`: weight `k` and every other autocorrelation `0`.
By symmetry only the shifts `s ≤ n / 2` are computed. -/
def cwB (n k : Nat) (P N : List Nat) : Bool :=
  supportB n P N && allBelow (n / 2 + 1) fun s =>
    ccorr n P N P N s == if s = 0 then (k : Int) else 0

theorem isCW_of {n k : Nat} {P N : List Nat} (h : cwB n k P N = true) : IsCW n k (seq P N) := by
  simp only [cwB, Bool.and_eq_true] at h
  rw [isCW_iff]
  refine ⟨seq_ternary n P N, fun s hs => ?_⟩
  have hn : 0 < n := by omega
  refine corr_half (f := fun s => if s = 0 then (k : Int) else 0) hn (delta_symm n k)
    (fun s hs => ?_) s hs
  unfold corr
  rw [sumTo_ccorr h.1]
  simpa using of_allBelow h.2 s hs

theorem supportB_of_cwB {n k : Nat} {P N : List Nat} (h : cwB n k P N = true) :
    supportB n P N = true := by
  simp only [cwB, Bool.and_eq_true] at h
  exact h.1

/-- For every divisor `d > 1` of `n`, two points of the support lie in different classes mod `d`. -/
def properB (n : Nat) (a : Nat → Int) : Bool :=
  allBelow (n + 1) fun d => !(decide (1 < d) && n % d == 0) ||
    anyBelow n fun i => a i != 0 && anyBelow n fun j => a j != 0 && i % d != j % d

theorem isProper_of {n : Nat} {a : Nat → Int} (hn : 0 < n) (h : properB n a = true) :
    IsProper n a := by
  intro d c hd hdn
  have hdle : d < n + 1 := by have := Nat.le_of_dvd hn hdn; omega
  have := of_allBelow h d hdle
  simp only [Bool.or_eq_true, Bool.not_eq_true', Bool.and_eq_false_iff, decide_eq_false_iff_not,
    beq_eq_false_iff_ne] at this
  rcases this with (h1 | h1) | h1
  · omega
  · exact absurd (Nat.mod_eq_zero_of_dvd hdn) h1
  · obtain ⟨i, hi, hi'⟩ := of_anyBelow h1
    simp only [Bool.and_eq_true, bne_iff_ne, ne_eq] at hi'
    obtain ⟨j, hj, hj'⟩ := of_anyBelow hi'.2
    simp only [Bool.and_eq_true, bne_iff_ne, ne_eq] at hj'
    by_cases hc : i % d = c % d
    · exact ⟨j, hj, hj'.1, fun e => hj'.2 (hc.trans e.symm)⟩
    · exact ⟨i, hi, hi'.1, hc⟩

/-! ## The hypotheses of the lifting rule -/

/-- With `E = seq EP EN` and `S = seq SP SN` on `ℤ/m`: `E Ē + S S̄ = k`, `S Ē = 0`, and
`E 0 ≠ 0 ≠ S 0`. -/
def liftB (m k : Nat) (EP EN SP SN : List Nat) : Bool :=
  supportB m EP EN && supportB m SP SN &&
    (allBelow m fun s => ccorr m EP EN EP EN s + ccorr m SP SN SP SN s ==
      if s = 0 then (k : Int) else 0) &&
    (allBelow m fun s => ccorr m SP SN EP EN s == 0) && seq EP EN 0 != 0 && seq SP SN 0 != 0

theorem lift_of {m k : Nat} {EP EN SP SN : List Nat} (hm : 0 < m)
    (h : liftB m k EP EN SP SN = true) (t : Nat) (ht : 2 ≤ t) :
    IsCW (m * t) k (lift t (seq EP EN) (seq SP SN)) ∧
      IsProper (m * t) (lift t (seq EP EN) (seq SP SN)) := by
  simp only [liftB, Bool.and_eq_true, bne_iff_ne, ne_eq] at h
  obtain ⟨⟨⟨⟨⟨hE, hS⟩, ha⟩, hx⟩, h0⟩, h1⟩ := h
  refine ⟨lift_isCW hm ht (seq_ternary m EP EN) (seq_ternary m SP SN) (fun s hs => ?_)
    (fun s _ => ?_), lift_isProper hm ht h0 h1⟩
  · unfold corr
    rw [sumTo_ccorr hE, sumTo_ccorr hS]
    simpa using of_allBelow ha s hs
  · rw [xcorr_swap hm]
    unfold xcorr
    rw [sumTo_ccorr hS]
    simpa using of_allBelow hx _ (Nat.mod_lt _ hm)

/-! ## Searches for an equivalence

Values are compared through the code `seq P N i + 1 ∈ {0, 1, 2}`, a natural number. -/

/-- `seq P N i + 1`. -/
def code (P N : List Nat) (i : Nat) : Nat := bit (mask P) i + 1 - bit (mask N) i

theorem code_eq (P N : List Nat) (i : Nat) : (code P N i : Int) = seq P N i + 1 := by
  have := bit_le (mask N) i
  unfold code seq; omega

theorem code_le (P N : List Nat) (i : Nat) : code P N i ≤ 2 := by
  have := bit_le (mask P) i; unfold code; omega

/-- `b i = ε · a (u i + s)` at every `i` in `L`, with `ε = -1` when `neg`. -/
def matchOn (L : List Nat) (n : Nat) (a b : List Nat × List Nat) (u s : Nat) (neg : Bool) :
    Bool :=
  L.all fun i => code b.1 b.2 i ==
    if neg then 2 - code a.1 a.2 ((u * i + s) % n) else code a.1 a.2 ((u * i + s) % n)

/-- Whether `b = ε · a (u · + s)` for some shift `s` and sign `ε`, for the given multiplier `u`.
Both are pinned by a point `i₀` of the support of `b`: the point `p = u i₀ + s` lies in the support
of `a`, and `ε = b i₀ · a p`. So the search runs over `p` alone; it compares the support of `b`
first, and all positions only when the support matches. -/
def searchB (n u : Nat) (a b : List Nat × List Nat) (i₀ : Nat) : Bool :=
  (a.1 ++ a.2).any fun p =>
    matchOn (b.1 ++ b.2) n a b u ((p + n - u * i₀ % n) % n) (code b.1 b.2 i₀ != code a.1 a.2 p) &&
      matchOn (List.range n) n a b u ((p + n - u * i₀ % n) % n)
        (code b.1 b.2 i₀ != code a.1 a.2 p)

/-- `i₀` is a point of the support of `b`, where a search is anchored. -/
def anchorB (n : Nat) (b : List Nat × List Nat) (i₀ : Nat) : Bool :=
  decide (i₀ < n) && seq b.1 b.2 i₀ != 0

/-- No multiplier `u` of `ℤ/n` maps `seq a.1 a.2` to `± seq b.1 b.2` up to a shift. -/
def inequivB (n : Nat) (a b : List Nat × List Nat) (i₀ : Nat) : Bool :=
  anchorB n b i₀ && !((List.range n).filter fun u => Nat.gcd u n == 1).any fun u =>
    searchB n u a b i₀

/-- `seq b.1 b.2` is not a translate of `± seq a.1 a.2`. -/
def shiftInequivB (n : Nat) (a b : List Nat × List Nat) (i₀ : Nat) : Bool :=
  anchorB n b i₀ && !searchB n 1 a b i₀

theorem mem_of_occ {L : List Nat} {i : Nat} (h : occ L i ≠ 0) : i ∈ L := by
  induction L with
  | nil => simp [occ] at h
  | cons j L ih =>
    by_cases hij : i = j
    · subst hij; exact List.mem_cons_self ..
    · have : occ (j :: L) i = occ L i := by simp [occ, hij, beq_iff_eq]
      exact List.mem_cons_of_mem _ (ih (this ▸ h))

theorem matchOn_of {L : List Nat} {n : Nat} {a b : List Nat × List Nat} {u s : Nat} {ε : Int}
    (hL : ∀ i ∈ L, i < n) (hε : ε = 1 ∨ ε = -1)
    (hb : ∀ i, i < n → seq b.1 b.2 i = ε * seq a.1 a.2 ((u * i + s) % n)) :
    matchOn L n a b u s (decide (ε = -1)) = true := by
  simp only [matchOn, List.all_eq_true, beq_iff_eq]
  intro i hi
  have e := hb i (hL i hi)
  have c1 := code_eq b.1 b.2 i
  have c2 := code_eq a.1 a.2 ((u * i + s) % n)
  have c3 := code_le a.1 a.2 ((u * i + s) % n)
  rcases hε with rfl | rfl
  · simp only [show ¬((1 : Int) = -1) by decide, decide_false, Bool.false_eq_true, ite_false]
    omega
  · simp only [decide_true, ite_true]
    omega

/-- A search with the right multiplier succeeds. -/
theorem searchB_of {n u s : Nat} {ε : Int} {a b : List Nat × List Nat} {i₀ : Nat}
    (hsa : supportB n a.1 a.2 = true) (hsb : supportB n b.1 b.2 = true)
    (h : anchorB n b i₀ = true) (hs : s < n) (hε : ε = 1 ∨ ε = -1)
    (hb : ∀ i, i < n → seq b.1 b.2 i = ε * seq a.1 a.2 ((u * i + s) % n)) :
    searchB n u a b i₀ = true := by
  simp only [anchorB, Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne, ne_eq] at h
  obtain ⟨hi₀, hb₀⟩ := h
  have hn : 0 < n := by omega
  have hp : (u * i₀ + s) % n < n := Nat.mod_lt _ hn
  have hbp : seq b.1 b.2 i₀ = ε * seq a.1 a.2 ((u * i₀ + s) % n) := hb i₀ hi₀
  have hap : seq a.1 a.2 ((u * i₀ + s) % n) ≠ 0 := fun e => hb₀ (by rw [hbp, e, Int.mul_zero])
  -- `p = u i₀ + s` is in the support list of `a`
  have hmem : (u * i₀ + s) % n ∈ a.1 ++ a.2 := by
    obtain ⟨h1, h2, _⟩ := supportB_at hsa hp
    by_cases h3 : occ a.1 ((u * i₀ + s) % n) = 0
    · have h4 : occ a.2 ((u * i₀ + s) % n) ≠ 0 := by
        intro h4; apply hap; unfold seq; rw [h1, h2, h3, h4]; rfl
      exact List.mem_append_right _ (mem_of_occ h4)
    · exact List.mem_append_left _ (mem_of_occ h3)
  -- the shift and the sign are the ones the search tries at `p`
  have hs' : ((u * i₀ + s) % n + n - u * i₀ % n) % n = s := by
    have hr := Nat.mod_lt (u * i₀) hn
    have e1 : (u * i₀ + s) % n = (u * i₀ % n + s) % n := by rw [Nat.add_mod, Nat.mod_eq_of_lt hs]
    rw [e1]
    by_cases hlt : u * i₀ % n + s < n
    · rw [Nat.mod_eq_of_lt hlt, show u * i₀ % n + s + n - u * i₀ % n = s + n by omega,
        Nat.add_mod_right, Nat.mod_eq_of_lt hs]
    · have e2 : (u * i₀ % n + s) % n = u * i₀ % n + s - n := by
        rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
      rw [e2, show u * i₀ % n + s - n + n - u * i₀ % n = s by omega, Nat.mod_eq_of_lt hs]
  have hneg : (code b.1 b.2 i₀ != code a.1 a.2 ((u * i₀ + s) % n)) = decide (ε = -1) := by
    have c1 := code_eq b.1 b.2 i₀
    have c2 := code_eq a.1 a.2 ((u * i₀ + s) % n)
    rcases hε with rfl | rfl
    · have : code b.1 b.2 i₀ = code a.1 a.2 ((u * i₀ + s) % n) := by omega
      simp [this]
    · have : code b.1 b.2 i₀ ≠ code a.1 a.2 ((u * i₀ + s) % n) := by omega
      simp [this]
  simp only [searchB, List.any_eq_true, Bool.and_eq_true]
  refine ⟨(u * i₀ + s) % n, hmem, ?_⟩
  rw [hs', hneg]
  exact ⟨matchOn_of (supportB_lt hsb) hε hb, matchOn_of (fun i hi => List.mem_range.mp hi) hε hb⟩

theorem not_equivalent {n : Nat} {a b : List Nat × List Nat} {i₀ : Nat}
    (hsa : supportB n a.1 a.2 = true) (hsb : supportB n b.1 b.2 = true)
    (h : inequivB n a b i₀ = true) : ¬ Equivalent n (seq a.1 a.2) (seq b.1 b.2) := by
  simp only [inequivB, Bool.and_eq_true, Bool.not_eq_true', List.any_eq_false, List.mem_filter,
    List.mem_range, beq_iff_eq] at h
  intro ⟨u, s, ε, hu, hs, hg, hε, hb⟩
  exact h.2 u ⟨hu, hg⟩ (searchB_of hsa hsb h.1 hs hε hb)

theorem not_shiftEquivalent {n : Nat} {a b : List Nat × List Nat} {i₀ : Nat}
    (hsa : supportB n a.1 a.2 = true) (hsb : supportB n b.1 b.2 = true)
    (h : shiftInequivB n a b i₀ = true) : ¬ ShiftEquivalent n (seq a.1 a.2) (seq b.1 b.2) := by
  simp only [shiftInequivB, Bool.and_eq_true, Bool.not_eq_true'] at h
  intro ⟨s, ε, hs, hε, hb⟩
  have := searchB_of (u := 1) hsa hsb h.1 hs hε (fun i hi => by rw [Nat.one_mul]; exact hb i hi)
  rw [h.2] at this
  exact Bool.noConfusion this

end CirculantWeighing
