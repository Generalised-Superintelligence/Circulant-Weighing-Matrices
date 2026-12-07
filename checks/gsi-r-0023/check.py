#!/usr/bin/env python3
"""Checker for: proper circulant weighing matrices CW(120 r, 100) for every r >= 2.

Pure Python 3 (standard library only), exact integer arithmetic throughout.  Mathematics:
https://generalised.si/research/circulant-weighing-matrices-120r-100

  python3 check.py        steps 0-9 (about 15 seconds); exit status 0 only if every check passes

Conventions.  A first row a = (a_0, ..., a_{n-1}) is the element sum a_i x^i of Z[Z_n] = Z[x]/(x^n - 1); a^(-1) has
coefficients a_{-i}.  CW(n, k): entries 0, +-1, k nonzero, a a^(-1) = k, i.e. the periodic autocorrelation
sum_i a_i a_{i+s} is 0 for every s != 0 (then W W^T = k I for the circulant W with first row a).  Proper: the support lies in
no coset of a proper subgroup, i.e. gcd(n, all differences of support elements) = 1.
"""
import sys, os, json, hashlib, time
from math import gcd
from operator import mul

M, K = 120, 100
HERE = os.path.dirname(os.path.abspath(__file__))
FAIL = []

# Base pair, as printed on the page: B = sum_{BP} x^i - sum_{BM} x^i, C = sum_{CP} x^i - sum_{CM} x^i in Z[Z_120].
BP = [10, 24, 28, 29, 32, 34, 36, 38, 39, 40, 49, 50, 51, 53, 59, 65, 66, 71, 72, 73, 76, 78, 81, 84, 85, 87, 89, 90, 94,
      99, 102, 103, 107, 109, 112, 115, 116, 117, 118, 119]
BM = [0, 1, 2, 3, 4, 5, 6, 8, 11, 12, 15, 20, 22, 23, 31, 35, 37, 41, 42, 47, 54, 58, 61, 63, 64, 67, 70, 75, 77, 86, 88,
      93, 96, 97, 100, 105, 106, 108, 113, 114]
CP = [12, 36, 60, 84, 108]
CM = [0, 1, 13, 24, 25, 37, 48, 49, 61, 72, 73, 85, 96, 97, 109]


def say(*a):
    print(*a, flush=True)


def require(cond, msg):
    if not cond:
        FAIL.append(msg)
    return bool(cond)


def vec(plus, minus, n=M):
    a = [0] * n
    for i in plus:
        a[i] += 1
    for i in minus:
        a[i] -= 1
    return a


def corr(a, b):
    """c[s] = sum_i a[i] b[i+s] (indices mod n): the coefficient of x^s in a^(-1) b."""
    n = len(a)
    bb = b + b
    return [sum(map(mul, a, bb[s:s + n])) for s in range(n)]


def ring_mul(a, b):
    """Product in Z[Z_n] (cyclic convolution), for sparse a and b."""
    n = len(a)
    c = [0] * n
    for i, x in enumerate(a):
        if x:
            for j, y in enumerate(b):
                if y:
                    c[(i + j) % n] += x * y
    return c


def inv(a):
    n = len(a)
    return [a[-i % n] for i in range(n)]


def delta(n, value):
    return [value] + [0] * (n - 1)


def is_cw(a, k=K):
    """Entries in {0, +-1}, weight k, all nonzero periodic autocorrelations zero."""
    n = len(a)
    if any(x not in (-1, 0, 1) for x in a) or sum(x * x for x in a) != k:
        return False
    c = corr(a, a)
    return c[0] == k and all(v == 0 for v in c[1:])


def is_proper(a):
    n = len(a)
    supp = [i for i, x in enumerate(a) if x]
    return gcd(n, *[i - supp[0] for i in supp]) == 1


def inflate(b, c, r):
    """A = B(x^r) + x C(x^r) in Z[Z_{m r}]."""
    n = len(b) * r
    a = [0] * n
    for i, x in enumerate(b):
        a[(i * r) % n] += x
    for i, x in enumerate(c):
        a[(1 + i * r) % n] += x
    return a


def sparse_cw(a, k=K):
    """Second, independent test: autocorrelation counted over pairs of support elements (no dense convolution)."""
    n = len(a)
    supp = [(i, x) for i, x in enumerate(a) if x]
    if any(x not in (-1, 1) for _, x in supp) or len(supp) != k:
        return False
    cnt = [0] * n
    for p, x in supp:
        for q, y in supp:
            if p != q:
                cnt[(q - p) % n] += x * y
    return not any(cnt)


def sha256(path):
    h = hashlib.sha256()
    with open(path, 'rb') as f:
        h.update(f.read())
    return h.hexdigest()


def step0_hashes():
    say('[0] data and auxiliary files against SHA256SUMS')
    ok = 0
    with open(os.path.join(HERE, 'SHA256SUMS')) as f:
        for line in f:
            h, name = line.split()
            if name in ('check.py', 'check.out'):
                continue
            fp = os.path.join(HERE, name)
            ok += require(os.path.exists(fp) and sha256(fp) == h, 'sha256 of ' + name)
    say('  %d files match' % ok)


def step1_pair(B, C):
    say('[1] base pair (B, C) in Z[Z_120]')
    require(all(x in (-1, 0, 1) for x in B) and all(x in (-1, 0, 1) for x in C), 'ternary')
    wB, wC = sum(x * x for x in B), sum(x * x for x in C)
    say('  weights %d and %d; row sums %d and %d' % (wB, wC, sum(B), sum(C)))
    require((wB, wC) == (80, 20), 'weights 80 and 20')
    cross = corr(B, C)
    say('  B C^(-1) = 0: %s (all 120 coefficients)' % all(v == 0 for v in cross))
    require(all(v == 0 for v in cross), 'B C^(-1) = 0')
    BB, CC = corr(B, B), corr(C, C)
    tot = [x + y for x, y in zip(BB, CC)]
    say('  B B^(-1) + C C^(-1) = 100: %s (all 120 coefficients)' % (tot == delta(M, K)))
    require(tot == delta(M, K), 'B B^(-1) + C C^(-1) = 100')


def step2_structure(B, C):
    say('[2] the shape of the pair: H = sum of x^(24 j), j < 5 (the subgroup of order 5)')
    H = [1 if i % 24 == 0 else 0 for i in range(M)]
    BH = ring_mul(B, H)
    say('  B H = 0: %s (every residue class of B modulo 24 sums to 0)' % (not any(BH)))
    require(not any(BH), 'B H = 0')
    BBi = ring_mul(B, inv(B))
    want = [K - 20 if i == 0 else (-20 if i % 24 == 0 else 0) for i in range(M)]
    say('  B B^(-1) = 100 - 20 H: %s' % (BBi == want))
    require(BBi == want, 'B B^(-1) = 100 - 20 H')
    E = [0] * M
    E[0], E[1], E[12], E[13] = -1, -1, 1, -1
    say('  C = H E with E = -1 - x + x^12 - x^13: %s' % (ring_mul(H, E) == C))
    require(ring_mul(H, E) == C, 'C = H E')
    E24 = [0] * 24
    for i in range(M):
        E24[i % 24] += E[i]
    EE = [sum(E24[i] * E24[(i + s) % 24] for i in range(24)) for s in range(24)]
    say('  E E^(-1) = 4 in Z[Z_24]: %s; hence C C^(-1) = 5 H * 4 = 20 H' % (EE == delta(24, 4)))
    require(EE == delta(24, 4), 'E E^(-1) = 4 in Z[Z_24]')
    CCi = ring_mul(C, inv(C))
    require(CCi == [20 if i % 24 == 0 else 0 for i in range(M)], 'C C^(-1) = 20 H')


def step3_general_r(B, C):
    say('[3] the step in r: supports of B(x^r) and x C(x^r) (the proof is on the page)')
    for r in (1, 2, 3, 12, 97):
        n = M * r
        sB = {(i * r) % n for i in range(M) if B[i]}
        sC = {(1 + i * r) % n for i in range(M) if C[i]}
        say('  r = %2d: |supp B(x^r)| = %d in the residue class 0 mod r, |supp x C(x^r)| = %d in the class 1 mod r; common positions %d'
            % (r, len(sB), len(sC), len(sB & sC)))
        require((len(sB), len(sC)) == (80, 20), 'support sizes')
        require((len(sB & sC) == 0) == (r >= 2), 'supports disjoint exactly for r >= 2')
    a1 = [x + y for x, y in zip(B, [C[(i - 1) % M] for i in range(M)])]
    ring = [sum(a1[i] * a1[(i + s) % M] for i in range(M)) for s in range(M)]
    big = sorted({abs(x) for x in a1})
    say('  r = 1 (the order 120 itself): B + xC satisfies a a^(-1) = 100 in Z[Z_120]: %s, but its entries have absolute values %s'
        % (ring == delta(M, K), big))
    require(ring == delta(M, K) and 2 in big, 'r = 1: identity holds, entries leave {0, +-1}')


def step4_dense(B, C, rmax=12):
    say('[4] CW(120 r, 100), r = 2..%d: entries, weight, all periodic autocorrelations, properness (dense, exact)' % rmax)
    for r in range(2, rmax + 1):
        a = inflate(B, C, r)
        n = M * r
        good = is_cw(a)
        prop = is_proper(a)
        require(good, 'CW(%d, 100)' % n)
        require(prop and a[0] != 0 and a[1] != 0, 'proper CW(%d, 100)' % n)
        say('  r = %2d  n = %4d  weight 100, autocorrelation 0 at all %4d shifts: %s; row sum %+d; proper: %s'
            % (r, n, n - 1, good, sum(a), prop))


def product_defects(a, k=K):
    """Number of entries of W W^T different from k I, W the circulant with first row a (entries W[i][j] = a[(j - i) mod n])."""
    n = len(a)
    W = [[a[(j - i) % n] for j in range(n)] for i in range(n)]
    bad = 0
    for i in range(n):
        Wi = W[i]
        for j in range(i, n):
            if sum(map(mul, Wi, W[j])) != (k if i == j else 0):
                bad += 1
    return bad


def step5_matrix(B, C, rs=(2, 3)):
    say('[5] the full matrix product W W^T = 100 I for the circulant W (no use of circulant structure), r in %s' % (rs,))
    for r in rs:
        a = inflate(B, C, r)
        n = M * r
        bad = product_defects(a)
        say('  r = %d: W is %d x %d, entries in {0, +-1}: %s; entries of W W^T different from 100 I: %d'
            % (r, n, n, all(x in (-1, 0, 1) for x in a), bad))
        require(bad == 0, 'W W^T = 100 I for r = %d' % r)


def step6_sparse(B, C, rmax=200):
    say('[6] second test (pairs of support elements, no dense convolution), r = 2..%d' % rmax)
    bad = [r for r in range(2, rmax + 1) if not sparse_cw(inflate(B, C, r))]
    say('  failures: %s; largest order tested %d' % (bad, M * rmax))
    require(not bad, 'sparse test for r = 2..%d' % rmax)


def step7_all_pairs(data):
    say('[7] the files data/pairs_120_100.json: all 16 x 11 pairs (B_i, C_j)')
    Bs = [vec(b['plus'], b['minus']) for b in data['B']]
    Cs = [vec(c['plus'], c['minus']) for c in data['C']]
    require((data['m'], data['k']) == (M, K) and len(Bs) == 16 and len(Cs) == 11, 'shape of the data file')
    require(Bs[0] == vec(BP, BM) and Cs[0] == vec(CP, CM), 'first entries are the base pair printed on the page')
    H = [1 if i % 24 == 0 else 0 for i in range(M)]
    want = [K - 20 if i == 0 else (-20 if i % 24 == 0 else 0) for i in range(M)]
    okB = sum((not any(ring_mul(b, H))) and ring_mul(b, inv(b)) == want for b in Bs)
    okC = 0
    for c in Cs:
        e = c[:24] + [0] * (M - 24)
        okC += ring_mul(H, e) == c and ring_mul(c, inv(c)) == [20 if i % 24 == 0 else 0 for i in range(M)]
    say('  B_i with B H = 0 and B B^(-1) = 100 - 20 H: %d of 16; C_j = H E_j with C C^(-1) = 20 H: %d of 11' % (okB, okC))
    require(okB == 16 and okC == 11, 'structure of every B_i and C_j')

    def canon(a):
        best = None
        for s in range(M):
            t = tuple(a[(i + s) % M] for i in range(M))
            for u in (t, tuple(-x for x in t)):
                if best is None or u < best:
                    best = u
        return best
    cb, cc = {canon(b) for b in Bs}, {canon(c) for c in Cs}
    say('  pairwise inequivalent under translation and sign: %d of 16 B_i, %d of 11 C_j' % (len(cb), len(cc)))
    require(len(cb) == 16 and len(cc) == 11, 'listed elements pairwise inequivalent')
    cnt = 0
    for b in Bs:
        BB = corr(b, b)
        for c in Cs:
            tot = [x + y for x, y in zip(BB, corr(c, c))]
            if tot == delta(M, K) and not any(corr(b, c)):
                cnt += 1
    say('  pairs with B B^(-1) + C C^(-1) = 100 and B C^(-1) = 0: %d of 176' % cnt)
    require(cnt == 176, 'all 176 pairs satisfy both identities')
    bad = 0
    tested = 0
    for b in Bs:
        for c in Cs:
            for r in range(2, 13):
                tested += 1
                a = inflate(b, c, r)
                if not (sparse_cw(a) and is_proper(a)):
                    bad += 1
    say('  proper CW(120 r, 100) from all 176 pairs for r = 2..12 (second test): %d matrices, %d failures' % (tested, bad))
    require(bad == 0, 'all 176 pairs x r = 2..12')


def step8_table():
    say('[8] the orders 120 r up to 1000, and the earlier families of the weight-100 row of Table 7 of Gordon (62m, 66m, 142m)')
    fam = lambda n: n % 62 == 0 or n % 66 == 0 or n % 142 == 0
    small = [120 * r for r in range(2, 9)]
    say('  orders 120 r, r = 2..8: %s' % small)
    say('  of these, orders in the families 62m, 66m, 142m: %s' % [n for n in small if fam(n)])
    require(small == [240, 360, 480, 600, 720, 840, 960] and not any(fam(n) for n in small), 'seven orders, none earlier')
    covered = [r for r in range(2, 400) if fam(120 * r)]
    expect = [r for r in range(2, 400) if r % 11 == 0 or r % 31 == 0 or r % 71 == 0]
    say('  r < 400 with 120 r in those families: %s' % covered)
    say('  these are exactly the r divisible by 11, 31 or 71: %s' % (covered == expect))
    require(covered == expect, 'families cover exactly 11 | r, 31 | r, 71 | r')


def step9_controls(B, C):
    say('[9] controls: the tests must accept a known CW, and must reject planted faults')
    cw12 = [0] * 12
    for i, x in ((0, -1), (1, 1), (6, 1), (7, 1)):
        cw12[i] = x
    say('  accept: -1 + x + x^6 + x^7 is a CW(12, 4): %s; proper: %s' % (is_cw(cw12, 4), is_proper(cw12)))
    require(is_cw(cw12, 4) and is_proper(cw12), 'control: known CW(12, 4)')
    infl = [0] * 24
    for i in range(12):
        infl[2 * i] = cw12[i]
    say('  inflation of it to order 24 is a CW(24, 4): %s, and is rejected as improper: %s'
        % (is_cw(infl, 4), not is_proper(infl)))
    require(is_cw(infl, 4) and not is_proper(infl), 'control: improper inflation')
    a = inflate(B, C, 2)
    flip = a[:]
    i = next(i for i, x in enumerate(a) if x)
    flip[i] = -flip[i]
    say('  one sign flipped in the matrix for r = 2: rejected by the dense test %s, by the sparse test %s'
        % (not is_cw(flip), not sparse_cw(flip)))
    require(not is_cw(flip) and not sparse_cw(flip), 'control: sign flip')
    move = a[:]
    i = next(i for i, x in enumerate(a) if x)
    j = next(j for j, x in enumerate(a) if not x)
    move[j], move[i] = move[i], 0
    say('  one entry moved to a free position (r = 2): rejected %s / %s'
        % (not is_cw(move), not sparse_cw(move)))
    require(not is_cw(move) and not sparse_cw(move), 'control: moved entry')
    d = product_defects(flip)
    say('  the same flipped matrix in the full product W W^T: %d entries differ from 100 I' % d)
    require(d > 0, 'control: full product detects the flip')
    E = [0] * M
    E[0], E[1], E[12], E[13] = 1, 1, 1, 1
    H = [1 if i % 24 == 0 else 0 for i in range(M)]
    C2 = ring_mul(H, E)
    tot = [x + y for x, y in zip(corr(B, B), corr(C2, C2))]
    say('  C replaced by H (1 + x + x^12 + x^13), where E E^(-1) != 4: B B^(-1) + C C^(-1) = 100 fails: %s' % (tot != delta(M, K)))
    require(tot != delta(M, K), 'control: wrong E')


def main():
    t0 = time.time()
    say('Checker: proper circulant weighing matrices CW(120 r, 100), r >= 2.  Python %s' % sys.version.split()[0])
    B, C = vec(BP, BM), vec(CP, CM)
    with open(os.path.join(HERE, 'data', 'pairs_120_100.json')) as f:
        data = json.load(f)
    step0_hashes()
    step1_pair(B, C)
    step2_structure(B, C)
    step3_general_r(B, C)
    step4_dense(B, C)
    step5_matrix(B, C)
    step6_sparse(B, C)
    step7_all_pairs(data)
    step8_table()
    step9_controls(B, C)
    say('conclusion: for every r tested (2..12 by the dense test, 2..200 by the second test) the first row B(x^r) + x C(x^r) is a '
        'proper CW(120 r, 100); the step for all r >= 2 is the proof on the page' if not FAIL else 'FAILURES: %s' % FAIL)
    say('total %.1f s, %s' % (time.time() - t0, 'ALL CHECKS PASSED' if not FAIL else '%d FAILURES' % len(FAIL)))
    sys.exit(1 if FAIL else 0)


if __name__ == '__main__':
    main()
