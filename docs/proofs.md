# The Lean proofs

The proofs are in `lean/CirculantWeighing/`. Lean names are in brackets. They use core Lean 4.35.0
and nothing else: no Mathlib, no `sorry`, no `native_decide`.

**Definitions.** A sequence of length n is a function a : ℕ → ℤ read on 0, …, n − 1, indices
modulo n. a is the first row of a CW(n, k) if the circulant matrix W with entries
W(i, j) = a(j − i) has entries in {0, ±1} and W Wᵀ = kI [`IsCW`]. This is equivalent to the
autocorrelation form: a is ternary, Σᵢ a(i) a(i + s) = k at s = 0 and 0 at every other s
[`isCW_iff`]. a is proper if its support lies in no coset of a proper subgroup of ℤ/n, that is,
for every divisor d > 1 of n it meets at least two classes modulo d [`IsProper`]. b is equivalent
to a if b(i) = ε a(ui + s) for a unit u of ℤ/n, a shift s and a sign ε [`Equivalent`]; with u = 1
this is equivalence under translation and sign [`ShiftEquivalent`]. Every theorem is stated with
these definitions; the Boolean tests of step 2 are only a means of proof.

**1. The lifting rule.** Let E, S be ternary of length m with E Ē + S S̄ = k and E S̄ = 0 in
ℤ[ℤ/m], where Ē(x) = E(x⁻¹). For t ≥ 2 let A = E(xᵗ) + x S(xᵗ), of length mt [`lift`]. Write a
shift as s = σt + ρ with ρ < t. Only the residues 0 and 1 of an index modulo t carry entries, so
the autocorrelation of A at s is E Ē + S S̄ at σ when ρ = 0, E S̄ at σ when ρ = 1, S Ē at σ + 1
when ρ = t − 1, and 0 otherwise [`corr_lift`]. S Ē is E S̄ reversed [`xcorr_swap`]. Hence A is the
first row of a CW(mt, k) [`lift_isCW`]. If E(0) ≠ 0 and S(0) ≠ 0, the support of A contains 0 and
1, which lie in different classes modulo every d > 1, so A is proper [`lift_isProper`]. This is
Lemma 1 and Corollary 2 of Sitjar's paper; here it is proved for every m, t and k.

**2. Certificates.** A sequence with a given support is written seq(P, N): 1 on the list P, −1 on
the list N [`seq`]. The kernel evaluates Boolean tests on such sequences with `decide +kernel`;
each test comes with a theorem that it implies the property it tests. A correlation
Σ_q a(q) b(q + s) is computed by counting: the number of j ∈ P with j + s in the support list P′,
and so on, read from bit masks [`ccorr`, `sumTo_ccorr`]. Autocorrelations are checked only for
s ≤ n/2, since the value at n − s equals the value at s [`corr_symm`, `corr_half`]. A failed
search for an equivalence is anchored at a point i₀ of the support of b: if b(i) = ε a(ui + s),
then p = ui₀ + s lies in the support of a and ε = b(i₀) a(p), so for each unit u the search runs
over p alone [`searchB`, `not_equivalent`, `not_shiftEquivalent`].

**3. GSI-R-0023.** B and C are the sequences of length 120 printed in the paper. The kernel
checks E Ē + S S̄ = 100 and E S̄ = 0 for E = B, S = C [`base100`], and the lifting rule gives a
proper CW(120r, 100) for every r ≥ 2 [`weight100`]. The orders 240, 360, …, 960 follow
[`weight100_orders`]. At r = 1, A₁ = B + x C still has A₁ Ā₁ = 100 [`A₁_corr`], but A₁(1) = −2
and A₁(85) = 2, so A₁ is not ternary [`A₁_not_ternary`].

**4. The 176 pairs.** The data file lists 16 sequences B and 11 sequences C (`Data100.lean`). Let
H = Σ_{l<5} x^{24l}. Each B sums to 0 on every residue class modulo 24 and has B B̄ = 100 − 20H;
each C has period 24 and C C̄ = 20H [`checkB`, `checkC`]. If C has period d and B sums to 0 on
every class modulo d, then Σ_q B(q) C(q + s) = Σ_r C(r + s) Σ_l B(ld + r) = 0
[`xcorr_eq_zero_of_periodic`]. So every pair satisfies the hypotheses of the lifting rule, and
gives a proper CW(120r, 100) for every r ≥ 2 [`pairs100`]. No two B are equivalent under
translation and sign, and no two C [`Bs_inequivalent`, `Cs_inequivalent`].

**5. GSI-R-0005.** The 6 rows of order 120 and the 12 of order 180 are checked against the
definition: weight 36, autocorrelation 0 at every nonzero shift, and properness [`cw120`, `cw180`].
For each ordered pair of distinct rows of the same order, no unit u, shift s and sign ε map one to
the other [`cw120_inequivalent`, `cw180_inequivalent`]. The 199 orders of weight 4 listed “No” in
La Jolla version 1.3 have the proper row −1 + x + x^m + x^{m+1}, m = n/2, the lift of
E = −1 + y and S = 1 + y over ℤ/2 [`weight4`, `weight4_orders`]. The 10 orders 98j of weight 16
have proper rows: the row of order 14m with C = −1 + x + x² + x⁴ in the proof of Theorem 6.2 of
Arasu, Gordon and Zhang is the lift of E = (1 − y⁷) C(y²) and S = (1 + y⁷) C(y) over ℤ/14
[`E16_eq`, `S16_eq`, `weight16`], and the published row of order 98j is the one with m = 7j
[`rows16_eq`, `weight16_rows`].

**Not proved.** That the lists of 16 B, 11 C, 6 classes and 12 classes are complete; the counts
of inequivalent matrices at any order; the non-existence results of GSI-R-0005; anything about
CW(120, 100).
