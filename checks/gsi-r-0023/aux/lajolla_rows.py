"""Usage: python3 lajolla_rows.py cwm.json      (or: ... | python3 lajolla_rows.py -).  Standard library only.
cwm.json is the data file of the La Jolla Circulant Weighing Matrices Repository, version 2.0 (Zenodo
doi:10.5281/zenodo.24170503; github.com/dmgordo/circulant-weighing-matrices, commit a0b0e52c720bf9719941e4ab129728f067107cf8,
12 November 2026).  Its keys CW(n,s) stand for weight s^2; the statuses refer to proper matrices.
Prints the status of CW(n,10), weight 100, for every multiple n of 120 in the file, the MD5 of the file, and the entries of
weight 100 whose status is Yes or All, with the orders that the families 62m, 66m, 142m of Gordon's Table 7 would give."""
import sys, json, hashlib
src = sys.stdin.buffer if sys.argv[1] == '-' else open(sys.argv[1], 'rb')
raw = src.read()
md5 = hashlib.md5(raw).hexdigest()
print('bytes', len(raw), 'md5', md5, '(commit a0b0e52: ccbabee2ceea7fdad738ec41a9744df8)',
      'MATCH' if md5 == 'ccbabee2ceea7fdad738ec41a9744df8' else 'DIFFERENT FILE')
d = json.loads(raw)
rows = {}
for key, e in d.items():
    n, s = map(int, key[3:-1].split(','))
    rows[(n, s)] = e
print('entries', len(rows), '; largest n', max(n for n, s in rows))
print('weight 100 (s = 10), multiples of 120:')
for n in sorted(n for n, s in rows if s == 10 and n % 120 == 0):
    e = rows[(n, 10)]
    print('  CW(%d,10)  status %-5s comment %r' % (n, e['status'], e.get('comment', '')))
yes = sorted(n for (n, s), e in rows.items() if s == 10 and e['status'] in ('Yes', 'All'))
fam = lambda n: n % 62 == 0 or n % 66 == 0 or n % 142 == 0
print('weight 100, status Yes or All: %d orders; multiples of 120 among them: %s' % (len(yes), [n for n in yes if n % 120 == 0]))
inf = [n for n in range(100, 1001) if fam(n) and (n, 10) in rows]
print('weight 100, orders 100 <= n <= 1000 divisible by 62, 66 or 142: %d, statuses %s' % (len(inf), sorted({rows[(n, 10)]['status'] for n in inf})))
print('first Yes/All orders at weight 100:', yes[:12])
