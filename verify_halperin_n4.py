"""Offline exact checks and a bounded inverse search. Python 3.9 or later."""
import ast
import os
from collections import Counter
from fractions import Fraction
from functools import lru_cache
from itertools import combinations, permutations, product
from pathlib import Path

for name in ("OMP_NUM_THREADS", "OPENBLAS_NUM_THREADS",
             "VECLIB_MAXIMUM_THREADS", "MKL_NUM_THREADS"):
    os.environ[name] = "1"


def check(ok, message):
    if not ok:
        raise RuntimeError(message)


def audit():
    tree = ast.parse(Path(__file__).read_text(encoding="utf-8"))
    forbidden = set(("float complex eval exec compile __import__ sqrt log log2 log10 "
                     "exp pow sin cos tan hypot isclose getcontext system popen").split())
    counts = [0, 0, 0, 0]
    for node in ast.walk(tree):
        counts[0] += isinstance(node, ast.Assert)
        counts[1] += isinstance(node, ast.Div)
        counts[2] += (isinstance(node, ast.Constant)
                      and isinstance(node.value, (float, complex)))
        if isinstance(node, ast.Call):
            key = getattr(node.func, "id", getattr(node.func, "attr", None))
            counts[3] += key in forbidden
    check(not any(counts), str(counts))
    print("AST " + "/".join(map(str, counts)))


# Sparse polynomials, indexed by exponent tuples. p=0 means rational arithmetic.
def weight(u, w):
    return sum(a * b for a, b in zip(u, w))


def addto(f, g, c=1, p=0):
    for u, a in g.items():
        v = f.get(u, 0) + c * a
        if p:
            v %= p
        if v:
            f[u] = v
        else:
            f.pop(u, None)
    return f


def plus(u, v):
    return tuple(a + b for a, b in zip(u, v))


def mul(f, g, p=0):
    h = {}
    for u, a in f.items():
        addto(h, {plus(u, v): b for v, b in g.items()}, a, p)
    return h


def partial(f, j):
    return {u[:j] + (u[j]-1,) + u[j+1:]: v*u[j]
            for u, v in f.items() if u[j]}


def act(f, a, p=0):
    h = {}
    for j, b in enumerate(a):
        if b:
            addto(h, mul(partial(f, j), b, p), 1, p)
    return h


def var(n, i, power=1):
    return {tuple(power if j == i else 0 for j in range(n)): 1}


@lru_cache(maxsize=2048)
def mons(w, d):
    if d < 0:
        return ()
    if not w:
        return ((),) if not d else ()
    return tuple((i,) + v for i in range(d // w[0] + 1)
                 for v in mons(w[1:], d - i*w[0]))


def normalize(f, u, p):
    v = f[u]
    if v == 1:
        return f
    if p:
        c = v ** (p-2) % p
        return {t: (c*a) % p for t, a in f.items()}
    c = Fraction(1, v)
    return {t: c*a for t, a in f.items()}


def reduce_row(f, rows, p, source=None, lifts=None):
    # Only a zero remainder or the leading free column is needed.
    while f:
        u = max(f)
        if u not in rows:
            break
        c = -f[u]
        addto(f, rows[u], c, p)
        if source is not None:
            addto(source, lifts[u], c, p)
    return f


def space(w, flags, d, p):
    rows = {}
    for e, f in flags:
        for v in mons(w, d-e):
            g = reduce_row({plus(u, v): c for u, c in f.items()}, rows, p)
            if g:
                u = max(g)
                rows[u] = normalize(g, u, p)
    return rows


def member(w, flags, d, f, p):
    return not f or not reduce_row(f.copy(), space(w, flags, d, p), p)


def allowed(w, a, k, flags, d, p):
    # Representatives for the kernel on degree d modulo earlier relations.
    prev = space(w, flags, d, p)
    rows, lifts, basis = space(w, flags, d-k, p), {}, []
    for u in rows:
        lifts[u] = {}
    for u in mons(w, d):
        if u in prev or sum(u) < 2:
            continue
        source = {u: 1}
        image = reduce_row(act(source, a, p), rows, p, source, lifts)
        if image:
            v = max(image)
            c = (image[v] ** (p-2) % p if p else Fraction(1, image[v]))
            rows[v] = normalize(image, v, p)
            lifts[v] = addto({}, source, c, p)
        else:
            basis.append(source)
    return basis


def nonzero(w, a, k, flags, p):
    return any(not member(w, flags, wi-k, b, p) for wi, b in zip(w, a))


def axis(f, i):
    return any(u[i] and u[i] == sum(u) for u in f)


def artin(w, flags, p):
    # A deficiency on any coordinate plane is an exact rejection.
    for r in range(1, len(w)):
        for coords in combinations(range(len(w)), r):
            outside = tuple(i for i in range(len(w)) if i not in coords)
            count = sum(any(all(not u[i] for i in outside) for u in f)
                        for e, f in flags)
            if count < r:
                return False
    top = sum(e for e, f in flags) - sum(w)
    if top < 0:
        return False
    # For a CI the top is exact. A whole band of zero pieces implies finiteness.
    for d in range(top + 1, top + max(w) + 1):
        if len(space(w, flags, d, p)) != len(mons(w, d)):
            return False
    return True


def homogeneous(f, w, d, order=0):
    return all(len(u) == len(w) and min(u) >= 0 and weight(u, w) == d
               and sum(u) >= order and isinstance(c, (int, Fraction)) and c
               for u, c in f.items())


def validate(w, a, k, flags, p=0, need_motion=True):
    if not (len(w) == len(a) == len(flags) and min(w) > 0 and k > 0):
        return False
    if tuple(sorted(w)) != w or any(not homogeneous(b, w, d-k, 1)
                                    for d, b in zip(w, a)):
        return False
    for j, (e, f) in enumerate(flags):
        if not f or not homogeneous(f, w, e, 2) or (j and flags[j-1][0] > e):
            return False
        if not member(w, flags[:j], e-k, act(f, a, p), p):
            return False
    return artin(w, flags, p) and (not need_motion or nonzero(w, a, k, flags, p))


def combinations_for_flag(w, basis, priority, p, seed):
    # First collect pure powers on still uncovered axes, then sample the kernel.
    targets = [i for i in priority if any(axis(b, i) for b in basis)]
    choices = []
    if targets:
        f = {}
        for i in targets:
            if not axis(f, i):
                b = next(b for b in basis if axis(b, i))
                addto(f, b, 1, p)
        choices.append(f)
    f = {}
    for b in basis:
        seed = (1664525*seed + 1013904223) % (1 << 32)
        addto(f, b, seed % 7 - 3, p)
    if f and f not in choices:
        choices.append(f)
    if basis:
        b = basis[seed % len(basis)]
        if b not in choices:
            choices.append(b)
    return choices


def actions(w):
    for k in range(1, max(w)):
        options = [mons(w, d-k) if d > k else () for d in w]
        if sum(bool(b) for b in options) < 2:
            continue
        seen = set()
        for mode in range(6):
            a = []
            for i, b in enumerate(options):
                if not b or (mode >= 4 and i == (mode - 3)):
                    a.append({})
                elif mode == 2:
                    a.append({u: (-1)**j for j, u in enumerate(b)})
                else:
                    a.append({b[(0, -1, 0, len(b)//2, 0, 0)[mode]]: 1})
            key = tuple(tuple(f.items()) for f in a)
            if key not in seen and sum(bool(f) for f in a) >= 2:
                seen.add(key)
                yield k, tuple(a)


def profiles(w):
    # Try both unmixed degree lists and adjacent mixed degrees.
    a = tuple(2*x for x in w)
    b = tuple(max(2*x, 3*w[0]) for x in w)
    c = tuple(w[i]+w[min(i+1, len(w)-1)] for i in range(len(w)))
    d = tuple(3*x if i < 2 else 2*x for i, x in enumerate(w))
    e = tuple(2*x + (i == 0) * w[0] for i, x in enumerate(w))
    for profile in dict.fromkeys(tuple(sorted(t)) for t in (a, b, c, d, e)):
        yield profile


def hunt(w, p, width):
    stat = Counter()
    for k, a in actions(w):
        stat["actions"] += 1
        for degrees in profiles(w):
            stat["starts"] += 1
            active = [()]
            for j, e in enumerate(degrees):
                queue = []
                for prefix in active:
                    B = allowed(w, a, k, prefix, e, p)
                    stat["kernels"] += 1
                    stat["dim"] += len(B)
                    missing = [i for i in reversed(range(len(w)))
                               if not any(axis(f, i) for _, f in prefix)]
                    options = combinations_for_flag(w, B, missing, p,
                                                    29*stat["kernels"]+k)
                    for f in options:
                        check(member(w, prefix, e-k, act(f, a, p), p),
                              "flag invariance")
                        trial = prefix + ((e, f),)
                        score = sum(axis(f, i) for i in missing) - len(missing)
                        if j + 1 < len(w):
                            queue.append((score, trial))
                            continue
                        stat["flags"] += 1
                        motion = nonzero(w, a, k, trial, p)
                        stat["moving"] += int(motion)
                        if score == 0:
                            stat["axes"] += 1
                            if artin(w, trial, p):
                                stat["finite"] += 1
                                if motion:
                                    raise RuntimeError(("inspect for lifting", w, p, k, a, trial))
                queue.sort(key=lambda t: -t[0])
                active = [value for score, value in queue[:width]]
                if not active:
                    break
    return stat


WEIGHTS = ((1, 2, 3, 4), (1, 2, 3, 5), (1, 2, 4, 5), (2, 3, 4, 5),
           (1, 3, 4, 6), (1, 2, 3, 4, 5), (1, 1, 2, 3, 4), (1, 2, 2, 3, 5))

GRID = tuple(dict.fromkeys(WEIGHTS + tuple(combinations(range(1, 7), 4))
                           + tuple(combinations(range(1, 7), 5))
                           + ((1, 1, 3, 3), (1, 1, 3, 3, 3),
                              (1, 2, 4, 4), (1, 2, 4, 4, 4),
                              (1, 3, 5, 6), (1, 3, 5, 6, 6),
                              (1, 2, 3, 5, 7), (1, 3, 4, 5, 7),
                              (2, 3, 4, 6, 7), (2, 3, 5, 7),
                              (1, 2, 2, 4), (1, 2, 2, 4, 5))))


def sweep(ws, p, width):
    for n in (4, 5):
        stat = Counter()
        for w in ws:
            if len(w) == n:
                stat["weights"] += 1
                stat.update(hunt(w, p, width))
                mons.cache_clear()
        print("Q" if not p else "F" + str(p), "n", n, "width", width,
              *(s + "=" + str(stat[s]) for s in (
                  "weights", "actions", "starts", "kernels", "dim",
                  "flags", "moving", "axes", "finite")), flush=True)


def chain_enumeration():
    # Every projective line in the successive kernels, with exact pruning.
    p = 13
    for n in (4, 5):
        counts = Counter()
        a = ({},) + tuple(var(n, i) for i in range(n-1))

        def visit(flags):
            j = len(flags)
            counts["nodes"] += 1
            missing = [i for i in range(n) if not any(axis(f, i) for e, f in flags)]
            if any(not any(e % w[i] == 0 and e >= 2*w[i] for e in degrees[j:])
                   for i in missing):
                return
            B = allowed(w, a, 1, flags, degrees[j], p)
            counts["kernels"] += 1
            if j == n-1 and any(not any(axis(b, i) for b in B) for i in missing):
                return
            for i, b in enumerate(B):
                for coeff in product(range(p), repeat=i):
                    f = b.copy()
                    for c, h in zip(coeff, B):
                        addto(f, h, c, p)
                    trial = flags + ((degrees[j], f),)
                    if j+1 < n:
                        visit(trial)
                    else:
                        counts["leaves"] += 1
                        check(not artin(w, trial, p), "finite chain flag")

        for start in (1, 2):
            w = tuple(range(start, start+n))
            for degrees in profiles(w):
                counts["profiles"] += 1
                visit(())
        print("F13 exhaustive chains n", n,
              *(s + "=" + str(counts[s]) for s in ("profiles", "nodes",
                                                   "kernels", "leaves")))



def scale(f, c):
    return addto({}, f, c)


def sub(f, g):
    return addto(f.copy(), g, -1)


def poly_sum(terms):
    f = {}
    for g in terms:
        addto(f, g)
    return f


def jac(fs):
    n = len(fs)
    return [[partial(f, i) for i in range(n)] for f in fs]


def id_flag(w, a, k, flags, M):
    for i, (e, f) in enumerate(flags):
        if any(g and (l >= i or not homogeneous(g, w, e-flags[l][0]-k))
               for l, g in enumerate(M[i])):
            return False
        if act(f, a) != poly_sum(mul(m, h) for m, (_, h) in zip(M[i], flags)):
            return False
    return True


def jac_chain(fs, a, M, J, R):
    n = len(a)
    for i in range(n):
        for j in range(n):
            lhs = act(J[i][j], a)
            rhs = {}
            for l in range(n):
                addto(lhs, mul(J[i][l], R[l][j]))
                addto(rhs, mul(M[i][l], J[l][j]))
                addto(rhs, mul(partial(M[i][l], j), fs[l]))
            if lhs != rhs:
                return False
    return True


def det(J, rows, cols):
    n = len(J)
    value = {}
    for perm in permutations(range(len(cols))):
        sign = (-1)**sum(a > b for i, a in enumerate(perm) for b in perm[i+1:])
        term = {(0,)*n: sign}
        for i, j in zip(rows, perm):
            term = mul(term, J[i][cols[j]])
            if not term:
                break
        addto(value, term)
    return value


def change(indices, i, value):
    return indices[:i] + (value,) + indices[i+1:]


def exterior(w, flags, a, k, M, J, R):
    n, count = len(w), 0
    for r in range(1, n+1):
        for rows, cols in product(combinations(range(n), r), repeat=2):
            value = act(det(J, rows, cols), a)
            for i in range(r):
                for j in range(n):
                    if M[rows[i]][j]:
                        addto(value, mul(M[rows[i]][j],
                                        det(J, change(rows, i, j), cols)), -1)
                    if R[j][cols[i]]:
                        addto(value, mul(R[j][cols[i]],
                                        det(J, rows, change(cols, i, j))))
            degree = sum(flags[i][0] for i in rows) - sum(w[j] for j in cols) - k
            check(member(w, flags, degree, value, 0), "exterior identity")
            count += 1
    return count


def leibniz(op, f, g):
    return op(mul(f, g)) == addto(mul(op(f), g), mul(f, op(g)))


def factorial(n):
    out = 1
    for i in range(2, n+1):
        out *= i
    return out


def along(f, a):
    terms = []
    while f:
        terms.append(scale(f, Fraction(1, factorial(len(terms)))))
        f = act(f, a)
    return terms


def degree_tests():
    # Exhaust small integer scalings of the inequalities in (3), (4) and (6).
    total = 0
    for L in range(2, 18):
        for k in range(1, L):
            for h in range(3*L+1):
                for hp in range(L-k+1):
                    c = (hp-h-k) // L
                    check(c <= 0 and c+1-2 <= -1, "two lost powers")
                    if not hp:
                        check(c <= -1, "zero gap")
                        if h > L-k:
                            check(c <= -2, "extra loss")
                    total += 1
    for b1, b2 in product(range(2, 24), repeat=2):
        check(max(0, b2-b1) <= b2-2, "second relation")
    return total


def five_variable_barrier():
    w = (1, 1, 1, 2, 2)
    x, y, u, z, t = (var(5, i) for i in range(5))
    action = ({}, {}, {}, x, y)
    U = sub(mul(x, t), mul(y, z))
    U2 = mul(U, U)
    x7, y7, u9 = var(5, 0, 7), var(5, 1, 7), var(5, 2, 9)
    f1 = addto(mul(x, U2), y7)
    f2 = addto(mul(y, U2), x7)
    f3 = poly_sum((sub(mul(t, y7), mul(z, x7)), mul(var(5, 2, 3), U2), u9))
    f4, f5 = var(5, 3, 5), var(5, 4, 5)
    flags = ((7, f1), (7, f2), (9, f3), (10, f4), (10, f5))
    check(all(homogeneous(f, w, d, 2) for d, f in flags), "barrier degrees")
    # After killing z,t the first three specialize to pure powers. The last
    # two equations make (z,t) nilpotent, certifying a regular completion.
    check([{v: c for v, c in f.items() if v[3:]==(0, 0)}
           for f in (f1, f2, f3)] == [y7, x7, u9], "finite completion")
    check([max(v[3]+v[4] for v in f) for f in (f1, f2, f3)] == [2, 2, 2],
          "auxiliary degrees")
    check([len(along(f, action))-1 for f in (f1, f2, f3)] == [0, 0, 1],
          "lost powers")
    check(act(f3, action) == sub(mul(y, f1), mul(x, f2)), "third row")
    check(not member(w, flags, 9, act(f4, action), 0), "fourth row fails")
    print("Five-variable regular prefix: orbit degrees 0 0 1; fourth row rejected")


def exact_examples():
    w, k = (1, 2, 3, 4), 1
    x, y, z, t = (var(4, i) for i in range(4))
    xx, yy, zz, tt = (var(4, i, 2) for i in range(4))
    cube = mul(xx, x)
    a = ({}, {}, xx, cube)
    flags = ((2, xx), (4, yy), (6, zz), (8, tt))
    fs = [f for _, f in flags]
    M = [[{} for j in range(4)] for i in range(4)]
    M[2][0] = scale(z, 2)
    M[3][0] = scale(mul(x, t), 2)
    J, R = jac(fs), jac(a)
    check(validate(w, a, k, flags, need_motion=False), "finite stable control")
    check(id_flag(w, a, k, flags, M), "polynomial flag certificate")
    check(jac_chain(fs, a, M, J, R), "derivative of flag")
    check(leibniz(lambda f: act(f, a), z, t), "product")
    minors = exterior(w, flags, a, k, M, J, R)
    index = tuple(range(4))
    top = sum(w)
    soc = det(J, index, index)
    check(soc == {(1, 1, 1, 1): 16}, "Jacobian determinant")
    check(not member(w, flags, top, soc, 0), "socle nonzero")
    check(all(member(w, flags, top+w[i], mul(soc, var(4, i)), 0)
              for i in range(4)), "socle annihilation")
    check(member(w, flags, top-k, act(soc, a), 0), "trace")
    for d in range(top+1):
        dim = len(mons(w, d))-len(space(w, flags, d, 0))
        expected = sum(weight(u, w) == d for u in product(range(2), repeat=4))
        check(dim == expected, "Hilbert series")

    # A nontrivial action on a finite non-CI: all products of two variables vanish.
    sq = tuple(sorted(((w[i]+w[j], mul(var(4, i), var(4, j)))
                       for i in range(4) for j in range(i, 4)), key=lambda e: e[0]))
    chain = ({}, x, y, z)
    check(nonzero(w, chain, 1, sq, 0), "genuine motion in square-zero example")
    check(all(member(w, sq[:i], e-1, act(f, chain), 0)
              for i, (e, f) in enumerate(sq)), "square-zero flag")
    check(len(along(tt, chain)) == 7, "LND order on product")

    # Cancellation in the three-moving-coordinate argument, weights (1,9,16,19).
    x2z, ysq = mul(xx, z), yy
    U = sub(ysq, scale(x2z, 2))
    tie = ({}, var(4, 0, 8), mul(var(4, 0, 6), y), U)
    relation = addto(U.copy(), var(4, 0, 18))
    corrected = tie[:3] + (scale(var(4, 0, 18), -1),)
    tw = (1, 9, 16, 19)
    check(all(homogeneous(b, tw, d-1) for d, b in zip(tw, tie)), "tie weights")
    check(not act(relation, tie) and sub(tie[3], corrected[3]) == relation,
          "lift adjustment")
    check(len(along(t, tie)) == 2 and len(along(z, tie)) == 3, "cancelled order")
    check(not act(addto(t.copy(), mul(var(4, 0, 10), y)), corrected),
          "triangular elimination")

    # A genuine syzygy of leading parts which does not lift with zero error.
    direction = ({}, {}, x, y)
    U = sub(mul(x, t), mul(y, z))
    p1 = addto(mul(x, U), var(4, 1, 5))
    p2 = addto(mul(y, U), var(4, 0, 5))
    p3 = sub(mul(var(4, 1, 5), t), mul(var(4, 0, 5), z))
    defect = sub(var(4, 1, 6), var(4, 0, 6))
    check(not act(p1, direction) and not act(p2, direction), "invariant pair")
    check(sub(mul(y, p1), mul(x, p2)) == act(p3, direction) == defect,
          "affine elimination")
    check(sub(mul(y, mul(x, U)), mul(x, mul(y, U))) == {}, "leading syzygy")

    # Mutations are accepted as tests only when the indicated property fails.
    rejected = []
    def reject(label, predicate):
        check(not predicate, "mutation escaped: " + label)
        rejected.append(label)

    reject("nonpositive generator weight",
           validate((0, 2, 3, 4), a, 1, flags, need_motion=False))
    reject("weight of t", validate((1, 2, 3, 5), a, 1, flags, need_motion=False))
    reject("positive shift required", validate(w, a, 0, flags, need_motion=False))
    reject("inhomogeneous image", validate(w, a[:3]+(addto(x.copy(), cube),),
                                        1, flags, need_motion=False))
    reject("slice", validate(w, ({(0,)*4: 1},)+a[1:], 1, flags, need_motion=False))
    reject("linear generator", validate(w, a, 1, ((1, x),)+flags[1:], need_motion=False))
    reject("wrong relation degree", validate(w, a, 1, ((3, xx),)+flags[1:],
                                               need_motion=False))
    reject("inhomogeneous relation", validate(w, a, 1, ((2, addto(xx.copy(), yy)),)
                                               +flags[1:], need_motion=False))
    reject("missing equation", validate(w, a, 1, flags[:-1], need_motion=False))
    reject("non-Artinian axis", artin(w, flags[:-1]+((8, var(4, 0, 8)),), 0))
    factor = sub(xx, yy)
    dep = ((2, factor), (2, addto(factor.copy(), zz)), (2, zz), (2, tt))
    reject("dependent quadrics all axes covered", artin((1,)*4, dep, 0))
    reject("zero lift", validate(w, ({},)*4, k, flags))
    reject("nonzero lift zero in quotient", validate(w, a, k, flags))
    reject("stable but too many relations", validate(w, chain, 1, sq))
    reject("not stable", validate(w, chain, 1, flags, need_motion=False))
    reject("false ideal membership", member(w, flags, 3, mul(x, y), 0))
    reject("second derivative as derivation",
           leibniz(lambda f: partial(partial(f, 2), 2), z, z))
    badM = [row[:] for row in M]
    badM[2][0] = z
    reject("wrong flag coefficient", id_flag(w, a, k, flags, badM))
    badM = [row[:] for row in M]
    badM[0][0] = x
    reject("diagonal entry", id_flag(w, a, k, flags, badM))
    badR = [row[:] for row in R]
    badR[2][0] = scale(R[2][0], -1)
    reject("wrong Jacobian sign", jac_chain(fs, a, M, J, badR))
    badJ = [row[:] for row in J]
    badJ[3][3] = {}
    reject("deleted derivative", jac_chain(fs, a, M, badJ, R))
    reject("incorrect socle degree", homogeneous(soc, w, top-1))
    reject("determinant perturbation", member(w, flags, top-k,
                                           addto(act(soc, a), mul(mul(y, z), t)), 0))
    reject("wrong affine eliminant", act(p3, direction) == sub(mul(x, p1), mul(y, p2)))
    reject("no tie cancellation", len(along(t, tie)) == 4)
    bad_lift_diff = sub(tie[3], var(4, 0, 18))
    good_lift_diff = sub(tie[3], corrected[3])
    check(homogeneous(bad_lift_diff, tw, 18) and homogeneous(good_lift_diff, tw, 18),
          "lift difference degree")
    check(member(tw, ((18, relation),), 18, good_lift_diff, 0), "correct new lift")
    reject("incorrect new lift", member(tw, ((18, relation),), 18, bad_lift_diff, 0))
    check(len(set(rejected)) == len(rejected) >= 15, "negative control count")
    print("Jacobian minors", minors, "degree comparisons", degree_tests())
    print("Semantic negative controls rejected", len(rejected))


if __name__ == "__main__":
    audit()
    exact_examples()
    five_variable_barrier()
    chain_enumeration()
    sweep(GRID, 101, 4)
    sweep(GRID, 0, 3)
    print("PASS")

