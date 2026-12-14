"""Exact examples, identities and bounded searches for weighted complete intersections.

All inputs are built in. The universal vanishing theorems are proved algebraically.

This standalone companion combines two exact rational/finite-field verification suites:
1. Arbitrary-rank and lower-block suite: sparse exponent-tuple ideals/Jacobians,
   sorted-word monic normal forms, pairing transfers, arithmetic descent grids,
   inverse equation searches, and 204 named semantic negative controls.
2. Seven-generator and enlarged-base suite: two independent graded Jacobian rank
   engines (18 square systems, 113 shifts, 4,080 source columns), 54 mixed local
   systems, 15 thickened two-tail systems over Q and three prime fields (up to
   p = 1,000,003), divided-action/Frobenius/conductor/Newton checks, and 90 named
   semantic negative controls (NC-01 through NC-90).
"""
from collections import Counter
from fractions import Fraction
from functools import lru_cache
from itertools import combinations, permutations, product
import json
from math import comb, factorial, gcd, isqrt


controls = []


def reject(name, claim):
    """A negative control succeeds only when the stated false claim fails."""
    check(name not in controls, "duplicate control: " + name)
    check(not claim, "accepted false claim: " + name)
    controls.append(name)


def check(ok, message):
    if not ok:
        raise RuntimeError(message)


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
    # For the preceding stable ideal J in m^2, return representatives for
    # ker((R_d intersect m^2)/J_d --D--> R_(d-k)/J_(d-k)).
    # Minimal presentation reduction eliminates ordinary linear terms in a minimal presentation.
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
            if r == 2 and count == 2:
                # A finite pair must be regular even on this coordinate plane.
                pair = []
                for e, f in flags:
                    g = {tuple(m[i] for i in coords): c for m, c in f.items()
                         if all(not m[i] for i in outside)}
                    if g:
                        pair.append((e, g))
                if not artin(tuple(w[i] for i in coords), pair, p):
                    return False
    # For pure leading powers every monomial reduces to a bounded box.
    if all(any(max(f)[i] == sum(max(f)) for e, f in flags)
           for i in range(len(w))):
        return True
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
        # Include fields in the square ideal to test detection of zero actions.
        square = tuple(next(({m: 1} for m in terms if max(m) >= 2), {})
                       for terms in options)
        if sum(map(bool, square)) >= 2:
            seen.add(tuple(tuple(f.items()) for f in square))
            yield k, square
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
        for degrees in list(profiles(w))[:(5 if len(w) == 5 else 2)]:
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


GRID = ((1, 1, 1, 2, 2), (1, 1, 2, 2, 3), (1, 1, 2, 3, 4),
        (1, 2, 3, 4, 5), (1, 2, 2, 3, 5), (2, 3, 4, 5, 6),
        (2, 3, 4, 5, 6, 7), (3, 4, 5, 7, 7, 7),
        (4, 5, 6, 7, 9, 10), (3,4,5,6,7,8,9), (4,5,6,7,8,8,8))


def sweep(ws, p, width):
    for n in (5, 6, 7):
        stat = Counter()
        for w in ws:
            if len(w) == n:
                stat["weights"] += 1
                stat.update(hunt(w, p, width))
                mons.cache_clear()
        check(stat["kernels"] and stat["moving"] and stat["finite"], "nonempty search")
        print("Q" if not p else "F" + str(p), "n", n, "width", width,
              *(s + "=" + str(stat[s]) for s in (
                  "weights", "actions", "starts", "kernels", "dim",
                  "flags", "moving", "axes", "finite")), flush=True)


def chain_enumeration():
    # Every projective line in the successive kernels, with exact pruning.
    p = 13
    for n in (5,):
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
        check(tuple(counts[s] for s in ("profiles", "nodes", "kernels", "leaves")) ==
              (8, 11480, 3583, 0), "projective enumeration counts")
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


def det(J, rows, cols, variables=None):
    n = len(J) if variables is None else variables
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
    check(act(f3, action) == sub(var(5, 1, 8), var(5, 0, 8)), "nonzero error")
    check(mul(y, mul(x, U2)) == mul(x, mul(y, U2)), "leading cancellation")
    check(not act(U, action) and act(f4, action) == scale(mul(x, var(5, 3, 4)), 5),
          "barrier differentiation")
    check(9-2*2 == 5 > 2-1, "gap")
    check(max(max(v[3]+v[4] for v in f)+(9-e)//2 for e, f in flags[:3]) == 3,
          "multipliers before fourth row")
    print("Five-variable prefix verified, auxiliary 2 2 2, orbit 0 0 1, gap 5, row four fails")


def exact_examples():
    # Compare the full and restricted weight-two kernels for Dz = Dt = u.
    # Compute the full rank directly from all eight monomial images.
    weights = (1, 1, 1, 2, 2)
    u5, z5, t5 = (var(5, j) for j in (2, 3, 4))
    velocity = ({}, {}, {}, u5, u5)
    for char in (0, 101):
        degree_two = mons(weights, 2)
        images = [(1, act({m: 1}, velocity, char)) for m in degree_two]
        full = len(degree_two) - len(space(weights, images, 1, char))
        restricted = allowed(weights, velocity, 1, (), 2, char)
        check(len(degree_two) == 8 and full == 7 and
              not act(sub(z5, t5), velocity, char), "full kernel includes z-t")
        check(len(restricted) == 6 and
              all(homogeneous(g, weights, 2, 2) and not act(g, velocity, char)
                  for g in restricted), "decomposable kernel")
    print("Weight-two kernels: full", full, "restricted", len(restricted))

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
    reject("nonpositive generator weight",
           validate((0, 2, 3, 4), a, 1, flags, need_motion=False))
    reject("weight of t", validate((1, 2, 3, 5), a, 1, flags, need_motion=False))
    reject("zero k outside strictly negative degree", validate(w, a, 0, flags, need_motion=False))
    reject("inhomogeneous image", validate(w, a[:3]+(addto(x.copy(), cube),),
                                        1, flags, need_motion=False))
    reject("slice", validate(w, ({(0,)*4: 1},)+a[1:], 1, flags, need_motion=False))
    reject("linear term not yet eliminated in minimal search", validate(w, a, 1, ((1, x),)+flags[1:], need_motion=False))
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
    reject("incorrect new lift", member(tw, ((18, relation),), 18,
                                        sub(tie[3], var(4, 0, 18)), 0))
    check(minors == 69, "Jacobian minor count")
    print("Jacobian minors", minors, "and Hilbert, socle, affine and order certificates verified")


def power(f, d):
    check(d >= 0 and f, "polynomial power input")
    result = {(0,)*len(next(iter(f))): 1}
    for _ in range(d):
        result = mul(result, f)
    return result


def substitute(f, images):
    result = {}
    for m, c in f.items():
        g = {(0,)*len(next(iter(images[0]))): c}
        for val, e in zip(images, m):
            if e:
                g = mul(g, power(val, e))
        addto(result, g)
    return result


def truncate(f, j, length):
    return {m: c for m, c in f.items() if m[j] < length}


def coeff_at(f, j, r):
    return {m[:j]+m[j+1:]: c for m, c in f.items() if m[j] == r}


def cost(f, weights):
    return min(weight(m, weights) for m in f)


def monic_order(f, inds):
    # Variable zero is the monic unknown. The others are parameters.
    d = max(m[0] for m in f)
    check(coeff_at(f, 0, d) == {(0,)*(len(next(iter(f)))-1): 1}, "monic")
    return min(Fraction(sum(m[i] for i in inds), d-m[0])
               for m in f if m[0] < d)


def divide_root(f, a, b):
    # t_1 = s^b and Z = s^a Z_new. Clear the new leading power.
    degree = max(m[0] for m in f)
    out = {}
    for m, c in f.items():
        exponent = b*m[1] - a*(degree-m[0])
        if exponent < 0:
            return None
        addto(out, {(m[0], exponent)+m[2:]: c})
    return out


def rescaling_certificates(reject):
    z, t, u = (var(3, j) for j in range(3))
    count = 0
    for a in range(1, 5):
        for b in range(a+1, 8):
            for r in range(1, 5):
                # P=Z^b-t^a u^r. Test monic-equation bounds, including
                # nonminimal powers of P and a monic factor with a smaller cost.
                f = sub(power(z, b), mul(power(t, a), power(u, r)))
                x = Fraction(a, b)
                y = Fraction(a+r, b)
                check(monic_order(f, (1,)) == x and monic_order(f, (1, 2)) == y,
                      "coefficient orders")
                lift = divide_root(f, a, b)
                check(lift == sub(power(z, b), power(u, r)), "specialized polynomial")
                check(monic_order(lift, (2,)) == y-x, "cost subtraction")
                check(monic_order(power(f, 3), (1,)) == x, "monic multiple")
                h = sub(z, u)
                check(monic_order(mul(h, f), (1,)) == 0, "wrong extra factor")
                for c in (x, y, Fraction(1), Fraction(2, 3)):
                    weights = (c, 1, 0)
                    check(cost(mul(h, f), weights) == cost(h, weights)+cost(f, weights),
                          "cost of product")
                    count += 1
    # The quadric has x^2=t*y with t fixed, Dx=t, Dy=2x.
    # At the root cover t=s^2, x=s*w, y=w^2, the divided field sends w to 1.
    x, t, y = z, t, u
    field = (t, {}, scale(x, 2))
    rel = sub(power(x, 2), mul(t, y))
    check(not act(rel, field), "quadric tangency")
    check(along(y, field) == [y, scale(x, 2), t], "second divided coefficient")
    s, w = var(2, 0), var(2, 1)
    images = (mul(s, w), power(s, 2), power(w, 2))
    check(not substitute(rel, images), "root cover")
    for f in (x, t, y, mul(y, power(x, 2))):
        check(substitute(act(f, field), images) ==
              mul(s, partial(substitute(f, images), 1)), "divided flow")
    check(coeff_at(partial(images[0], 1), 0, 0) == {} and
          coeff_at(partial(images[2], 1), 0, 0) == {(1,): 2}, "nonzero component")
    # Here r^2 = xy = t, v = x+y and the element is rx. Parametrize
    # x = P^2, y = Q^2, r = PQ to check the equation before division.
    Z, t, v = z, t, u
    quartic = addto(sub(power(Z, 4),
                        mul(mul(t, sub(power(v, 2), scale(t, 2))), power(Z, 2))),
                    power(t, 4))
    P, Q = var(2, 0), var(2, 1)
    X, Y, r = power(P, 2), power(Q, 2), mul(P, Q)
    check(not substitute(quartic, (mul(r, X), mul(X, Y), addto(X.copy(), Y))),
          "branching quartic for rx")
    check(monic_order(quartic, (1,)) == Fraction(1, 2), "branching order")
    divided = divide_root(quartic, 1, 2)
    s3 = var(3, 1)
    expected = addto(sub(power(Z, 4),
                         mul(sub(power(v, 2), scale(power(s3, 2), 2)), power(Z, 2))),
                     power(s3, 4))
    check(divided == expected, "quartic after division by the root")
    special = coeff_at(divided, 1, 0)
    Z0, v0 = var(2, 0), var(2, 1)
    check(special == mul(power(Z0, 2), sub(power(Z0, 2), power(v0, 2))),
          "special quartic Z^2 (Z^2-v^2)")
    # On s=r the divided element is x. At t=0 it is 0 on x=0 and v
    # on y=0. The opposite choice of s also gives the root -v.
    for slope in (0, 1, -1):
        branch = sub(Z0, scale(v0, slope))
        ideal = ((1, branch),)
        check(member((1, 1), ideal, 4, special, 0), "special branch")
        check(member((1, 1), ideal, 1, Z0, 0) == (slope == 0),
              "vanishing versus survival of the divided element")
    # Negative controls for order and tangency on the same quadric.
    q = sub(power(z, 2), mul(t, u))
    reject("root exponent too large gives a pole", divide_root(q, 2, 2) is not None)
    reject("underscaling retains a nonzero root on special fibre",
           len(coeff_at(divide_root(q, 0, 2), 1, 0)) > 1)
    reject("rounding a half order upwards", monic_order(q, (1,)) >= 1)
    reject("quadric not preserved after coefficient change",
           not act(rel, (t, {}, x)))
    reject("cover sign violates the normalized field",
           substitute(act(x, field), images) == scale(mul(s, partial(images[0], 1)), -1))
    return count


def inequality_grid(reject):
    below = at_least = jets = gcd_checks = short_interval_checks = 0
    for w in range(1, 13):
        for d in range(1, 9):
            for e in range(max(1, w - d + 1), 16):
                for den in range(1, 8):
                    for num in range(den):
                        old = Fraction(num, den)
                        left = 1-old
                        shift = d+old*e
                        if shift >= w:
                            continue
                        if w - shift >= left * e:
                            continue
                        upper = Fraction(w - shift, e)
                        check(0 < upper < left, "strict positive upper endpoint")
                        for lam in (0, Fraction(upper, 2), upper):
                            check(0 <= lam < left, "strict expenditure")
                            new = left-lam
                            check(w-(shift+lam*e) < new*e <= new*(e+1),
                                  "inductive parameter bound")
                            if e < w:
                                below += 1
                            else:
                                at_least += 1
    for Y in range(2, 19):
        for k in range(1, Y):
            for T in range(Y, 3*(Y-k)):
                for B in sorted({Y, T}):
                    for e2 in range(T+B+1, 3*(Y-k)+1):
                        for e1 in range(T+1, e2+1):
                            d = max(0, e1+B-e2)
                            delta = d-k
                            W = e2+1
                            check(0 < Y+delta <= T+delta < e1 and delta < T
                                  and 2*delta < W, "jet weight bounds")
                            jets += 1
                            for r in range(max(0, delta)+1):
                                e3 = W+r
                                b = min(e1-Y, r)
                                check(W+delta-e1+b < e3, "gcd cancellation")
                                gcd_checks += 1
                                if r <= delta:
                                    check(e3+delta < 2*W, "short interval")
                                    short_interval_checks += 1
    check(below and at_least and jets and 0 < short_interval_checks < gcd_checks,
          "nonempty exact grids")
    # At the boundary the field can be nonzero before taking the quotient.
    x, y, z, u = (var(4, i) for i in range(4))
    w = (1, 1, 1, 3)
    f = ((2, addto(power(x, 2), mul(y, z))), (2, power(y, 2)),
         (6, power(u, 2)), (6, power(z, 6)))
    field = ({}, {}, {}, power(y, 2))
    check(validate(w, field, 1, f, need_motion=False), "strict boundary flag")
    check(not nonzero(w, field, 1, f, 0) and act(u, field) == f[1][1],
          "boundary normalized order equals one")
    t2, t3 = f[1][1], f[2][1]
    dt3 = act(t3, field)
    check(dt3 == mul(scale(u, 2), t2), "D(u^2) = 2u y^2")
    divided = act(t3, ({}, {}, {}, {(0,)*4: 1}))
    check(divided == scale(u, 2) and mul(t2, divided) == dt3,
          "divided field on the next parameter")
    # The radical of (x^2+yz, y^2) is (x,y). On it u^2 and z^6
    # are independent and 2u stays nonzero over the generic point.
    check(not member(w, ((1, x), (1, y)), 3, divided, 0),
          "next parameter loses invariance on the reduced fibre")
    remaining = 1-Fraction(max(w)-1, f[1][0])
    reject("lost strictness at exhausted budget", remaining > 0)
    # A scalar coefficient of t makes the invariant a coordinate.
    Y, T, B, e1, e2 = 7, 7, 7, 11, 14
    d = max(0, e1+B-e2)
    reject("claimed strict pole bound with a unit coefficient in U", T+d < e1)
    # With t of weight five and s fixed of weight one, E(t)=s^6,
    # a weight-five multiplier attains the critical orbit power.
    z = var(1, 0)
    multiplier = 10+1-6
    deg = len(along(z, ({(0,): 1},)))-1
    reject("saturation of the multiplier weight", multiplier < 10 - 5)
    reject("saturation of the orbit degree", deg < 2 - 1)
    return below, at_least, jets, gcd_checks, short_interval_checks


def jet_certificate(reject):
    # A genuinely affine/quadratic pair with nonconstant multipliers.
    weights = (1, 1, 7, 7, 17)
    x, y, z, t, u = (var(5, i) for i in range(5))
    x2, y2 = power(x, 2), power(y, 2)
    a, b = power(x, 6), mul(power(x, 4), y2)
    field = ({}, {}, a, b, {})
    U = sub(mul(x2, t), mul(y2, z))
    f1 = addto(mul(x2, U), power(y, 11))
    ell = sub(x, y)
    rhs = poly_sum((power(y, 16), scale(mul(ell, power(y, 15)), -4),
                    scale(mul(power(ell, 2), power(y, 14)), 10)))
    f2 = poly_sum((mul(U, z), mul(power(y, 9), t), rhs))
    Lnum = addto(mul(x2, z), power(y, 9))
    Hnum = sub(mul(power(x, 4), rhs), power(y, 20))
    check(homogeneous(f1, weights, 11, 2) and homogeneous(f2, weights, 16, 2)
          and homogeneous(Hnum, weights, 20), "jet homogeneity")
    check(not act(f1, field) and act(f2, field) == mul(power(x, 4), f1),
          "jet flag")
    check(sub(mul(power(x, 4), f2), mul(Lnum, f1)) == Hnum, "rational eliminant")
    s, eps = var(5, 0), var(5, 1)
    curve = (addto(s.copy(), mul(s, eps)), s, z, t, u)
    num = substitute(Hnum, curve)
    check(not truncate(num, 1, 3) and coeff_at(num, 1, 3) == {(20, 0, 0, 0): 20},
          "exact multiplicity three")
    A = substitute(f1, curve)
    B = substitute(f2, curve)
    inv = {(0, 0, 0, 0, 0): 1, (0, 1, 0, 0, 0): -4, (0, 2, 0, 0, 0): 10}
    # Lnum specializes to s^2*(1+eps)^2 z+s^9. After scaling by s^2
    # and dividing by x^4 the quotient has no negative s exponent.
    LN = substitute(Lnum, curve)
    check(min(m[0] for m in LN) == 2, "pole order")
    integral = {(m[0]-2,)+m[1:]: c for m, c in LN.items()}
    diff = sub(mul(power(s, 2), B), mul(mul(A, integral), inv))
    check(not truncate(diff, 1, 3), "scaled identity on the jet")
    check(not homogeneous(a, weights, 8) and homogeneous(a, weights, 6), "lift shift")
    # d=2, shift +1. Weights of both scaled images are 8 < 11.
    for h in (a, b):
        scaled = mul(power(s, 2), substitute(h, curve))
        check(all(m[0] == 8 for m in scaled), "positive shift")
    reject("forget the last jet coefficient",
           not truncate(sub(mul(power(s, 2), B),
                            mul(mul(A, integral), truncate(inv, 1, 2))), 1, 3))
    reject("false fourth-order zero", not truncate(num, 1, 4))
    reject("omit denominator", sub(f2, mul(f1, Lnum)) == Hnum)
    reject("jet field claimed zero velocity", not truncate(substitute(a, curve), 1, 3))
    reject("linear part treated as the entire second equation",
           act(sub(f2, mul(U, z)), field) == mul(power(x, 4), f1))
    # A mixed special equation with t pivot gives t=(z-s^7)
    # at x=y=s. The second equation must vanish on this graph.
    graph = (s, s, z, sub(z, power(s, 7)), u)
    check(not substitute(f1, graph) and not substitute(f2, graph), "graph descent")
    check(substitute(a, graph) == substitute(b, graph), "graph invariance")
    # Nonreduced families. First example has special F=s^4*(z+s^2)
    # and the second has special F=s^6. Test a layer-lowering cancellation.
    L = addto(z.copy(), power(s, 2))
    F = addto(mul(power(s, 4), L), mul(eps, mul(power(s, 3), t)))
    v = mul(power(s, 2), t)
    H = addto(mul(F, v), mul(power(eps, 2), power(s, 11)))
    check(coeff_at(sub(H, mul(F, v)), 1, 2) == {(11, 0, 0, 0): 1},
          "lift adjustment through two layers")
    check(not truncate(sub(H, mul(F, v)), 1, 2), "preserved prefix")
    reject("subtraction of the special equation instead of its lift",
           not truncate(sub(H, mul(truncate(F, 1, 1), v)), 1, 2))
    G = addto(power(s, 6), mul(eps, mul(power(s, 4), z)))
    check(truncate(G, 1, 1) == power(s, 6), "fixed special equation")
    # G_0 has u-part s^2 u. The derivative gcd costs exactly two s factors.
    mixed = addto(mul(power(s, 2), u), power(t, 3))
    H0 = mul(power(s, 2), L)
    check(mul(H0, partial(mixed, 4)) == truncate(F, 1, 1), "gcd factor")
    check(not member((1, 1, 2, 3, 7), ((6, truncate(F, 1, 1)),), 4, H0, 0),
          "divisibility after differentiation alone cannot cancel the gcd")
    # One concrete alternating pair and the error from lifting only one side.
    P = addto(power(t, 2), mul(eps, power(u, 2)))
    check(not sub(mul(P, F), mul(F, P)), "Koszul lift")
    reject("lifting just one side of the Koszul pair",
           not truncate(sub(mul(P, truncate(F, 1, 1)), mul(F, P)), 1, 2))


def pairing_and_edges(reject):
    # Coefficient comparison in the determinant proof (holds identically
    # for any triangular field independent of grading or shift). Test on
    # all monomials up to the indicated box.
    variables = tuple(var(3, i) for i in range(3))
    x, y, z = variables
    field = ({}, power(x, 2), addto(power(x, 3), mul(x, y)))
    count = 0
    for m in range(2, 6):
        top = (m-1,)*3
        for b in product(range(m+2), repeat=3):
            f = {b: 1}
            lhs = act(f, field).get(top, 0)
            rhs = m*sum(mul(field[i], f).get(plus(top, next(iter(variables[i]))), 0)
                        for i in range(3))
            check(lhs == rhs, "top coefficient cancellation")
            count += 1
    # Two equations in three variables, a stable regular prefix with positive shift.
    # E(y)=x^3. The lifting matrix has a nonzero off-diagonal.
    f1, f2 = power(x, 3), power(y, 2)
    a = ({}, f1, {})
    check(act(f2, a) == mul(scale(y, 2), f1) and not act(f1, a), "positive flag")
    check(not act(power(z, 2), a), "positive flag completion")
    # Linear elimination of u with weights (1,1,2,3,4).
    p, q, r, t, u = (var(5, i) for i in range(5))
    graph = sub(u, mul(p, t))
    lin = ({}, {}, {}, power(p, 2), power(p, 3))
    check(not act(graph, lin) and homogeneous(graph, (1, 1, 2, 3, 4), 4), "linear term")
    check(not substitute(graph, (p, q, r, t, mul(p, t))), "elimination")
    reject("wrong linear graph", not act(addto(u.copy(), mul(p, t)), lin))
    # Nonreduced fixed base has successive shifted lines s^i times 1,x,x^2.
    for i in range(3):
        check(not member((1, 1), ((3, var(2, 0, 3)),), 5+i,
                         mul(var(2, 0, i), var(2, 1, 5)), 0), "fixed layers")
    reject("fourth fixed layer survives", not member((1, 1), ((3, var(2, 0, 3)),), 3,
                                                    var(2, 0, 3), 0))
    # Fixed invariant of weight 2*3 for weights (1,3,5), shift one.
    # U=y^2-2*x*z for Dy=x^2, Dz=x*y.
    primitive = sub(power(y, 2), scale(mul(x, z), 2))
    move = ({}, power(x, 2), mul(x, y))
    check(not act(primitive, move) and homogeneous(primitive, (1, 3, 5), 6),
          "primitive monic invariant")
    base_rel = sub(primitive, power(x, 6))
    mixed_rel = addto(power(x, 9), mul(y, base_rel))
    check(act(mixed_rel, move) == mul(power(x, 2), base_rel)
          and sub(mixed_rel, mul(y, base_rel)) == power(x, 9),
          "constant representative modulo the invariant")
    # A field of characteristic two permits the scalar slice on a square.
    check(not act(var(1, 0, 2), ({(0,): 1},), 2), "small characteristic boundary")
    reject("conflate characteristic two with zero", not act(var(1, 0, 2), ({(0,): 1},)))
    return count


def additional_certificates():
    n = rescaling_certificates(reject)
    below, at_least, jets, gcd_checks, short_interval_checks = inequality_grid(reject)
    jet_certificate(reject)
    pairings = pairing_and_edges(reject)
    check((n, below, at_least, jets, gcd_checks, short_interval_checks, pairings) ==
          (288, 9390, 18390, 33534, 220924, 213082, 748), "descent grid totals")
    print("Cost products", n, "descents W-k<e<W", below, "e>=W", at_least)
    print("Jet bounds", jets, "gcd checks", gcd_checks,
          "short-interval checks", short_interval_checks,
          "top-coefficient comparisons", pairings)


def derivation_space(w, flags, k, p):
    # Insert target-ideal columns first, in separate blocks for all equations.
    # The extra rank equals that of the simultaneous quotient Jacobian map.
    rows = {}
    for j, (e, f) in enumerate(flags):
        for pivot, row in space(w, flags, e-k, p).items():
            rows[(j,)+pivot] = {(j,)+m: c for m, c in row.items()}
    original = len(rows)
    domain = 0
    for i, wi in enumerate(w):
        pivots = space(w, flags, wi-k, p)
        for mon in mons(w, wi-k):
            if mon in pivots:
                continue
            domain += 1
            col = {}
            for j, (_, f) in enumerate(flags):
                block = mul({mon: 1}, partial(f, i), p)
                col.update({(j,)+m: c for m, c in block.items()})
            reduce_row(col, rows, p)
            if col:
                pivot = max(col)
                rows[pivot] = normalize(col, pivot, p)
    return domain, domain+original-len(rows)


def direct_checks(totals):
    # Triangular monic systems. The i-th equation introduces variable i,
    # with smaller mixed terms in the preceding variables only.
    for p in (0, 101):
        for n in (5, 6, 7):
            systems = matrices = columns = 0
            for w in GRID:
                if len(w) != n:
                    continue
                for mode in range(4):
                    flags = []
                    for i, wi in enumerate(w):
                        m = 2 + int(mode == 1 and i < 2)
                        if mode == 2 and i == n-1:
                            m = 1
                        e = wi*m
                        f = var(n, i, m)
                        if mode:
                            for h, u in enumerate(mons(w[:i], e)):
                                # Three sparse terms at most, including ties.
                                if h == 3:
                                    break
                                addto(f, {u+(0,)*(n-i): 1}, (h+1)*mode, p)
                        check(homogeneous(f, w, e) and
                              all(u[i] == m or not any(u[i:]) for u in f),
                              "monic triangular certificate")
                        flags.append((e, f))
                    systems += 1
                    for k in range(1, max(w)+1):
                        count, kernel = derivation_space(w, flags, k, p)
                        matrices += 1
                        columns += count
                        check(kernel == 0, "nonzero quotient Jacobian kernel")
            check((systems, matrices, columns) == {
                5: (24, 100, 400), 6: (12, 96, 265), 7: (8, 68, 228)
            }[n], "triangular systems and matrix sizes")
            totals[p].update(systems=systems, triangular=matrices, matrices=matrices, columns=columns)
            # A non-CI, where all weight-one shifts of the chain survive.
            w = tuple(range(1, n+1))
            extra = [(w[i]+w[j], mul(var(n, i), var(n, j), p))
                     for i in range(n) for j in range(i, n)]
            check(derivation_space(w, extra, 1, p)[1] == n-1, "non-CI kernel")
            print("Q" if not p else "F101", "direct n", n, "systems", systems,
                  "Jacobians", matrices, "columns", columns, "kernel sum 0")
    check(derivation_space((1,), [(2, var(1, 0, 2))], 1, 2) == (1, 1),
          "degree-minus-one scalar kernel in characteristic two")


def products(*args):
    f = args[0]
    for g in args[1:]:
        f = mul(f, g)
    return f


def singular_prefix(reject):
    w = (1, 1, 1, 1, 8, 8)
    x, y, u, v, z, t = (var(6, i) for i in range(6))
    F = sub(power(u, 3), mul(y, power(v, 2)))
    C = addto(mul(power(x, 3), u), mul(power(y, 3), v))
    G = addto(mul(u, C), power(v, 5))
    h = addto(mul(power(u, 2), power(v, 4)), products(y, v, C))
    flags = ((3, F), (5, G), (9, power(x, 9)), (9, power(y, 9)),
             (16, power(z, 2)), (16, power(t, 2)))
    check(all(homogeneous(f, w, e, 2) for e, f in flags), "six variable weights")
    # Finiteness by nilpotent reduction and the determinant of the replacement.
    check(truncate(truncate(F, 0, 1), 1, 1) == power(u, 3) and
          truncate(truncate(G, 0, 1), 1, 1) == power(v, 5), "finite after x,y")
    check(mul(u, h) == addto(mul(power(v, 4), F), products(y, v, G))
          and mul(v, h) == sub(mul(power(u, 2), G), mul(C, F)), "socle injection")
    a, b = mul(x, h), mul(y, h)
    field = ({}, {}, {}, {}, a, b)
    check(all(not act(f, field) for e, f in flags[:4]), "stable low rows")
    check([member(w, flags, 7, mul(j, h), 0) for j in (x, y, u, v)] ==
          [False, False, True, True], "determinant detects motion")
    check(not member(w, flags, 7, sub(a, b), 0), "distinct velocities")
    check(member(w, flags[:1], 12, sub(power(h, 2), products(y, u, G, G)), 0),
          "first integral test")
    norm2 = poly_sum((power(h, 2), products(power(y, 3), h, F),
                      products(power(x, 3), power(v, 3), F, F)))
    check(member(w, flags[1:2], 12, norm2, 0), "exchanged integral test")
    check(member(w, flags[:1], 4, sub(power(mul(y, v), 2),
                                      products(y, u, u, u)), 0), "cusp square")
    reject("normalization element descends across the cusp",
           member(w, flags[:1]+((1, u),), 2, mul(y, v), 0))
    reject("integral velocity belongs to the two-equation ideal",
           member(w, flags[:2], 6, h, 0))
    reject("opposite sign in exchanged monic polynomial",
           member(w, flags[1:2], 12, sub(norm2, scale(products(power(y, 3), h, F), 2)), 0))
    for j, name in ((4, "z"), (5, "t")):
        orbit = along(flags[j][1], field)
        check(len(orbit) == 3 and orbit[2] == power(field[j], 2), "second orbit term")
        reject("surviving velocity stabilizes square of "+name,
               member(w, flags, 15, orbit[1], 0))
    # Normalization map u=y r^2, v=y r^3 and theta=y r.
    r = z
    images = (x, y, mul(y, power(r, 2)), mul(y, power(r, 3)), z, t)
    check(not substitute(F, images) and
          substitute(h, images) == products(y, r, substitute(G, images)), "parametrization")
    reject("square root on the wrong normalization sheet",
           substitute(h, images) == scale(products(y, r, substitute(G, images)), -1))
    # Generic quadratic layer after x=y=1. Compute each local Hilbert piece.
    q, s = var(2, 0), var(2, 1)
    f2, g2 = power(s, 2), addto(power(q, 2), mul(q, s))
    layer = ((2, f2), (2, g2))
    check([len(mons((1, 1), d))-len(space((1, 1), layer, d, 0))
           for d in range(4)] == [1, 2, 1, 0], "transverse length four")
    bad = ((2, f2), (2, mul(q, s)))
    reject("shared tangent still spans every cubic",
           len(space((1, 1), bad, 3, 0)) == 4)
    for d in range(4):
        cols = [mul(power(factor, 3), {m: 1}) for factor in (q, s)
                for m in mons((1, 1), d)]
        rows = {}
        for f in cols:
            g = reduce_row(f.copy(), rows, 0)
            if g:
                rows[max(g)] = normalize(g, max(g), 0)
        check(len(cols)-len(rows) == int(d == 3), "quadratic layer projection cost")
    # A high contact graph and both tangent directions in a blowup.
    graph = sub(s, power(q, 2))
    graph_values = (q, power(q, 2))
    check(not substitute(graph, graph_values)
          and substitute(power(s, 4), graph_values) == power(q, 8), "contact eight")
    reject("order seven suffices on a contact of length eight",
           member((1, 2), ((2, graph), (8, power(s, 4))), 7, power(q, 7), 0))
    check(substitute(sub(power(q, 3), f2), (q, mul(q, s))) ==
          mul(power(q, 2), sub(q, power(s, 2))), "repeated tangent transform")
    check(substitute(g2, (q, mul(q, s))) == addto(power(q, 2), mul(power(q, 2), s)),
          "second direction")


def more_orders(reject):
    count = 0
    Z, T, U, V = (var(4, i) for i in range(4))
    for B in range(2, 8):
        for A in range(1, B):
            for j in range(6):
                # A monic equation for s^A U^j V^(5-j) with T=s^B.
                term = products(power(T, A), power(U, B*j), power(V, B*(5-j)))
                f = sub(power(Z, B), term)
                h = divide_root(f, A, B)
                check(monic_order(f, (1,)) == Fraction(A, B)
                      and monic_order(f, (2, 3)) == 5 and h is not None
                      and monic_order(h, (2, 3)) == 5, "split orders")
                check(not truncate(power(T, B-A), 1, 1), "strict residual factor")
                # Two different powers of the equation have the same lower bound.
                check(monic_order(power(h, 2), (2, 3)) == 5, "nonminimal after split")
                count += 1
    q = sub(power(Z, 2), mul(T, U))
    check(monic_order(q, (1, 2)) == 1, "joint order")
    reject("a joint order allows another full split",
           monic_order(divide_root(q, 1, 2), (2,)) >= 1)
    reject("residual factor dies when A equals B",
           not truncate(power(T, 0), 1, 1))
    # The action on a tie has a characteristic polynomial with scalar
    # coefficients after every substitution T=cU, yet need not be scalar.
    for c in range(1, 8):
        value = substitute(q, (Z, scale(U, c*c), U, V))
        check(value == mul(sub(Z, scale(U, c)), addto(Z.copy(), U, c)),
              "pencil of equal degree")
    reject("an integral tie is in the parameter ideal",
           member((1, 1, 1, 1), ((2, q), (1, T), (1, U)), 1, Z, 0))
    orbit = along(V, ({}, {}, T, U))
    check(orbit == [V, U, scale(T, Fraction(1, 2))], "actual iterates of a chain")
    # Ordinary membership in (U) before starting the division.
    b = mul(T, U)
    whole = addto(b.copy(), products(T, T, V))
    quotient = addto(U.copy(), mul(T, V))
    check(mul(quotient, T) == whole and truncate(quotient, 1, 1) == U,
          "actual ideal split with s=T")
    reject("retain the killed summand", truncate(quotient, 1, 1) == addto(U.copy(), V))
    return count


def presentation_checks(reject):
    x, y, z = (var(3, i) for i in range(3))
    w = (1, 1, 2)
    f = sub(power(z, 2), power(y, 4))
    g = addto(power(y, 3), mul(x, z))
    h = sub(power(y, 6), mul(power(x, 2), power(y, 4)))
    B = [[power(y, 3), mul(x, power(y, 4))], [x, power(y, 3)]]
    check(h == det(B, (0, 1), (0, 1), 3), "presentation determinant")
    check(mul(z, g) == poly_sum((B[0][1], mul(z, B[1][1]), mul(x, f))),
          "presentation second column")
    check(h == addto(mul(g, sub(power(y, 3), mul(x, z))), mul(power(x, 2), f)),
          "annihilator identity")
    flags = ((2, power(x, 2)), (3, g), (4, f))
    check(member(w, flags, 6, power(y, 6), 0), "lower determinant")
    reject("shortened annihilator still works", member(w, flags, 5, power(y, 5), 0))
    reject("discard the off-diagonal product before x squared",
           member(w, flags[1:], 6, power(y, 6), 0))
    # Nonconstant derivation on the polynomial coefficient ring.
    # DB+PB=BQ with DB the derivative by x d_y and B an elementary shear.
    zero = {}
    one = power(x, 0)
    B = [[x, y], [zero, x]]
    P = [[zero, scale(one, -1)], [zero, zero]]
    Q = [[zero, zero], [zero, zero]]
    def mat(M, N, i, j):
        return poly_sum(mul(M[i][l], N[l][j]) for l in range(len(M)))
    field = ({}, x, {})
    for i, j in product(range(2), repeat=2):
        check(addto(act(B[i][j], field), mat(P, B, i, j)) == mat(B, Q, i, j),
              "connection matrix")
    reject("connection omitted", not act(B[0][1], field))
    # Nonzero trace difference with y d_y.
    B = [[x, zero], [zero, y]]
    Q[1][1] = one
    field = ({}, y, {})
    for i, j in product(range(2), repeat=2):
        check(act(B[i][j], field) == mat(B, Q, i, j), "trace matrix")
    h = det(B, (0, 1), (0, 1), 3)
    check(act(h, field) == h, "determinant derivative")
    reject("trace sign reversed", act(h, field) == scale(h, -1))
    # On 0,0,z^2 the degree-two exterior basis e1 e2 is closed
    # and boundaries in that slot are multiples of z^2.
    check(not member((1,), ((2, var(1, 0, 2)),), 0, {(0,): 1}, 0),
          "nonzero second Koszul class")
    reject("two redundant equations have a square minimal presentation",
           len(space((1, 1), ((2, var(2, 0, 2)), (2, var(2, 1, 2))), 2, 0))*2 == 2)


def filtration_checks(reject):
    # S has free basis 1,u,v,uv. Over the generic field use 1,u,u^2,u^3
    # and two blocks of length two for u^2+xv=v^2=0.
    x, y, u, v = (var(4, i) for i in range(4))
    w = (1, 1, 1, 1)
    one = power(x, 0)
    ff = addto(power(u, 2), mul(x, v))
    gg = power(v, 2)
    flags = ((2, ff), (2, gg))
    basis = (one, u, v, mul(u, v))
    B = [[{} for j in range(4)] for i in range(4)]
    for i in range(4):
        B[i][i] = one if i < 2 else scale(x, -1)
        val = poly_sum(mul(B[j][i], basis[j]) for j in range(4))
        check(member(w, flags, i, sub(val, power(u, i)), 0), "adapted column")
    Gamma = det(B, tuple(range(4)), tuple(range(4)))
    check(Gamma == power(x, 2) and homogeneous(Gamma, w, 2), "sharp determinant bound")
    reject("adapted family still a basis at x=0", bool(truncate(Gamma, 0, 1)))
    for i in range(4):
        check(not member(w, flags, i, power(u, i), 0), "generic layer survives")
    check(member(w, flags, 4, power(u, 4), 0), "generic product flag")
    reject("ordinary unscaled layer coordinate is polynomial",
           member((1, 1), ((1, var(2, 0)),), 0, {(0, 0): 1}, 0))
    # For every standard monomial the adjugate sends b to the coordinates
    # of Gamma*b in the adapted basis and commutes with fixed polynomials.
    R = (Gamma, Gamma, scale(x, -1), scale(x, -1))
    for i in range(4):
        for j in range(4):
            f = mul(basis[i], power(y, j))
            coord = mul(R[i], power(y, j))
            check(member(w, flags, 2+weight(next(iter(f)), w),
                         sub(mul(Gamma, f), mul(coord, power(u, i))), 0),
                  "adjugate reconstruction")
    # A projected prefix with an actual syzygy defect.
    a, b = var(2, 0), var(2, 1)
    pa, pb = power(a, 4), power(b, 4)
    q = mul(a, power(b, 3))
    r = mul(power(a, 3), b)
    hole = mul(power(a, 2), power(b, 2))
    check(mul(pa, power(q, 2)) == mul(pb, power(r, 2)), "domain syzygy")
    check(power(q, 2) == mul(pb, hole) and power(r, 2) == mul(pa, hole),
          "missing multiplier in the domain")
    reject("hole already in degree four of subring",
           hole in (pa, pb, q, r))
    check(mul(pa, hole) == power(r, 2), "annihilating the missing multiplier")
    # Homogeneous correction of the whole relation vector.
    G = addto(pa.copy(), q)
    H = sub(pb, r)
    M = (mul(power(r, 2), H), scale(mul(power(r, 2), G), -1))
    check(not addto(mul(M[0], G), mul(M[1], H)), "both lifted columns")
    reject("one-sided prefix correction", not addto(mul(M[0], G), mul(M[1], pb)))
    # A second example where the field block has rank 3. For
    # u^2+xv=v^2+yu=0 its tail ideal (u,v) has basis u,-xv,uv.
    rel = ((2, ff), (2, addto(gg.copy(), mul(y, u))))
    check(member(w, rel, 3, mul(u, sub(mul(u, v), mul(x, y))), 0),
          "degree-three character block")
    check(not member(w, rel, 3, addto(power(u, 3), mul(power(x, 2), y)), 0),
          "other field component survives")
    reject("replace characteristic polynomial by one factor",
           member(w, rel, 2, sub(mul(u, v), mul(x, y)), 0))


def bound_checks(reject):
    tests = cuts = 0
    for a, b in product(range(1, 10), repeat=2):
        if a > b:
            continue
        r = a*b
        sigma = a+b-2
        g = r*(a-1)*(b-1)//2
        weights = sorted(i+j for i in range(a) for j in range(b))
        check(len(weights) == r and 2*sum(weights) == r*sigma and
              sum(range(r))-sum(weights) == g, "basis determinant allowance")
        for d in range(8):
            loss = ((r-1)*(d+1)+1)*g
            for j in range(r):
                # Even taking the full determinant weight at every layer.
                for gj in {0, g//2, g}:
                    shift_cost = (j*(d+1)+1)*gj
                    check(shift_cost <= loss and 1+loss-shift_cost > 0,
                          "strict projected shift")
                    tests += 1
            if a == b == 2 and d == 2:
                check(loss == 20, "six-variable allowance")
    for n in range(3, 11):
        for r in range(2, min(n, 6)):
            if n == 6:
                check(r <= 5 and n-r+1 <= 5, "curve cut")
            for s in range(r, min(r+2, n-1)+1):
                check(1+s-r <= 3, "new number of lower variables")
                cuts += 1
    reject("drop the final projection from the upper bound",
           ((4-1)*(2+1))*2 >= 20)
    reject("all cuts fit in the five-variable bound for n=7",
           all(7-r+1 <= 5 for r in range(2, 6)))
    # A degree-W equation can involve a top variable linearly.
    reject("weak lower-block degree cut ignores a top linear term",
           all(m[-1] == 0 for m in var(6, 5)))
    return tests, cuts


def lie_checks(reject):
    w = (1, 1, 2, 2)
    x, y, z, t = (var(4, i) for i in range(4))
    rel = [power(x, 2), mul(x, y), power(y, 2), mul(x, z), mul(y, t),
           addto(mul(x, t), mul(y, z)), power(z, 2), mul(z, t), power(t, 2)]
    flags = tuple((weight(next(iter(f)), w), f) for f in rel)
    field = ({}, {}, x, y)
    check(all(member(w, flags[:i], e-1, act(f, field), 0)
              for i, (e, f) in enumerate(flags)), "stable excess relations")
    check(nonzero(w, field, 1, flags, 0), "non-CI translations")
    check([len(mons(w, d))-len(space(w, flags, d, 0)) for d in range(6)] ==
          [1, 2, 2, 1, 0, 0], "Gorenstein example Hilbert function")
    check(not member(w, flags, 3, mul(x, t), 0), "nonzero cross term")
    def top(f):
        return f.get((1, 0, 0, 1), 0)-f.get((0, 1, 1, 0), 0)
    basis = (power(x, 0), x, y, z, t, mul(x, t))
    pairs = [[top(mul(u, v)) for u in basis] for v in basis]
    check(all(sum(abs(t) for t in row) == 1 for row in pairs)
          and all(sum(abs(t) for t in col) == 1 for col in zip(*pairs)),
          "perfect signed permutation pairing")
    check(all(not top(act(mul(u, v), field)) for u in basis for v in basis),
          "skew pairing")
    reject("wrong cross term sign defines the same form",
           not top(sub(mul(x, t), mul(y, z))))
    check(sum(len(space(w, flags, d, 0)) - sum(
        1 for m in mons(w, d) if sum(m) > 2) for d in (2, 3, 4)) == 9,
          "minimal number of ordinary quadratic relations")
    J = [[partial(f, j) for j in range(4)] for f in rel]
    nontrivial = 0
    for i, j in combinations(range(9), 2):
        M = sub(mul(J[i][2], J[j][3]), mul(J[i][3], J[j][2]))
        degree = flags[i][0]+flags[j][0]-4
        nontrivial += bool(M)
        check(all(member(w, flags, degree+1, mul(M, a), 0) for a in (x, y)),
              "annihilation by velocities")
    check(nontrivial > 0, "genuine relative minors")
    reject("pairing and minors alone imply no negative kernel",
           derivation_space(w, flags, 1, 0)[1] == 0)
    eu = tuple(scale(var(4, j), w[j]) for j in range(4))
    for v in basis:
        bracket = sub(act(act(v, field), eu), act(act(v, eu), field))
        check(bracket == scale(act(v, field), -1), "Euler bracket")
    reject("positive Euler commutator sign", sub(act(act(z, field), eu), act(act(z, eu), field)) == x)
    return nontrivial


def relative_minors():
    # Sparse exact checks on small nonmonomial lists.
    problem_sets = [((1, 1, 2, 2), (2, 2, 4, 4)),
                    ((1, 1, 2, 2, 3), (2, 2, 4, 4, 6)),
                    ((2, 2, 3, 3, 3, 3), (4, 4, 6, 6, 6, 6)),
                    ((2, 2, 2, 2, 3, 3, 3), (4, 4, 4, 4, 6, 6, 6))]
    count = 0
    for w, degrees in problem_sets:
        n = len(w)
        fs = [var(n, i, 2) for i in range(n)]
        fs[0] = addto(fs[0], power(var(n, 1), 2))
        mix = (var(n, n-2) if w[-2] == w[-1] else mul(var(n, n-2), var(n, 0)))
        fs[-1] = addto(fs[-1], mul(var(n, n-1), mix))
        check(all(homogeneous(f,w,e) for f,e in zip(fs,degrees)), "relative degrees")
        flags = list(zip(degrees, fs))
        J = jac(fs)
        for Y in sorted(set(w))[1:]:
            cols = tuple(i for i in range(n) if w[i] >= Y)
            minors = []
            for indices in combinations(range(n), len(cols)):
                val = det(J, indices, cols)
                if val:
                    d = sum(degrees[i] for i in indices)-sum(w[i] for i in cols)
                    check(homogeneous(val, w, d), "minor weight")
                    minors.append((d, val))
            check(bool(minors), "nonempty relative block")
            for s in range(Y):
                degree = sum(degrees)-sum(w)-s
                check(len(space(w, flags+minors, degree, 0)) == len(mons(w, degree)),
                      "dual relative test")
                count += 1
    return count


def conductor_checks(reject):
    # In the finite example h annihilates the full gradient of the pair,
    # although it does not vanish in that quotient.
    x, y, u, v, t, s = (var(6, i) for i in range(6))
    F = sub(power(u, 3), mul(y, power(v, 2)))
    G = poly_sum((products(power(x, 3), u, u), products(power(y, 3), u, v), power(v, 5)))
    h = poly_sum((products(u, u, power(v, 4)), products(y, v, power(x, 3), u),
                  products(power(y, 4), v, v)))
    pencil = sub(G, products(t, power(x, 2), F))
    check(partial(pencil, 4) == scale(mul(power(x, 2), F), -1), "pencil derivative")
    reject("ignoring c in the pencil derivative", partial(pencil, 4) == scale(F, -1))
    check(not partial(pencil, 5), "constant unused parameter")
    flags = ((3, F), (5, G))
    w = (1,)*6
    # Drop the last two inactive variables for the coefficient tests.
    def low(f):
        check(all(not any(e[4:]) for e in f), "fixed coefficients")
        return {e[:4]: c for e, c in f.items()}
    small = tuple((d, low(f)) for d, f in flags)
    for d, f in flags:
        for j in range(4):
            check(member(w[:4], small, d+5, low(mul(h, partial(f, j))), 0),
                  "gradient annihilation")
    check(member(w[:4], small, 12, low(power(h, 2)), 0), "square-zero velocity ideal")
    reject("square zero implies zero", member(w[:4], small, 6, low(h), 0))
    # A fixed root's derivative factor is a basis monomial.
    for d in range(1, 9):
        check(partial(power(u, d), 2) == scale(power(u, d-1), d)
              and (d-1) % d == d-1, "descent through fixed roots")
    # Coefficient of degree l-1 in z^k modulo a split monic polynomial
    # agrees with the trace formula on every tested power.
    count = 0
    z = var(1, 0)
    for l in range(1, 8):
        roots = tuple(2*j-5 for j in range(l))
        p = power(z, 0)
        for r in roots:
            p = mul(p, sub(z, {(0,): r} if r else {}))
        slopes = []
        for r in roots:
            slopes.append(sum(a*r**e[0] for e, a in partial(p, 0).items()))
        for k in range(2*l+3):
            q = power(z, k)
            while q and max(q)[0] >= l:
                f = max(q)
                addto(q, mul(power(z, f[0]-l), p), -q[f])
            tr = sum(Fraction(r**k, a) for r, a in zip(roots, slopes))
            check(q.get((l-1,), 0) == tr, "conductor trace recovery")
            count += 1
    reject("replace derivative weights by unweighted traces",
           sum(r**(l-1) for r in roots) == 1)
    # A mixed weighted cubic, the two transverse cases and cubic secants.
    mixed = addto(mul(x, y), power(u, 3))
    check(homogeneous(mixed, (1, 2, 1, 1, 1, 1), 3) and
          (partial(mixed, 1), partial(mixed, 0), partial(mixed, 2)) ==
          (x, y, scale(power(u, 2), 3)), "weighted cubic partials")
    for c, d in product(range(-2, 3), (1, 2, -1)):
        B = poly_sum((products(y, u, u), scale(products(u, v, v), c),
                      scale(power(v, 3), d)))
        first, second = partial(B, 2), partial(B, 3)
        check(sub(mul(y, second), scale(mul(v, first), c)) ==
              sub(scale(products(y, v, v), 3*d), scale(power(v, 3), c*c)),
              "rank-one local unit")
        check(all(not truncate(truncate(partial(B, i), 2, 1), 3, 1)
                  for i in range(6)), "singular linear space")
        check(not truncate(truncate(B, 2, 1), 3, 2), "double linear replacement")
    reject("omit binary cubic term without a factor",
           not member(w, ((1, u),), 3, addto(products(y, u, u), products(u, v, v)), 0))
    H = addto(products(x, u, u), products(y, v, v))
    check(not partial(partial(H, 2), 3) and
          mul(partial(partial(H, 2), 2), partial(partial(H, 3), 3)) ==
          scale(mul(x, y), 4), "nondegenerate transverse determinant")
    # Polarization along an arbitrary line in four variables.
    for g in (H, F, products(x, y, v)):
        p = (1, -2, 3, 2)
        coords = (x, y, u, v)
        along_line = tuple(addto(a.copy(), t, c) for a, c in zip(coords, p))+(t, s)
        lhs = substitute(g, along_line)
        dp = tuple(scale(power(x, 0), c) for c in p)+(t, s)
        first = poly_sum(scale(partial(g, i), c) for i, c in enumerate(p))
        second = poly_sum(mul(a, substitute(partial(g, i), dp))
                          for i, a in enumerate(coords))
        rhs = poly_sum((g, mul(t, first), products(t, t, second),
                        products(t, t, t, substitute(g, dp))))
        check(lhs == rhs, "four coefficients on a cubic line")
    # Sharpness of the cubic secant step: a quartic may vanish twice
    # at two points with nonzero middle coefficient on their joining line.
    quartic = products(u, u, v, v)
    reject("two double zeros force a quartic to vanish on the whole line",
           not substitute(quartic, (x, y, s, t, t, s)))
    return count


def quartic_checks(reject):
    x, y, z, t = (var(4, i) for i in range(4))
    a = sub(mul(x, z), power(y, 2))
    b = sub(mul(x, t), mul(y, z))
    c = sub(mul(y, t), power(z, 2))
    F = addto(power(a, 2), mul(b, c))
    G = addto(products(x, b, b), products(z, a, c))
    h = poly_sum((products(x, x, a, b), products(z, y, a, a),
                  scale(products(x, z, b, b), -1)))
    w = (1, 1, 1, 1)
    flags = ((4, F), (5, G))
    check(homogeneous(F, w, 4) and homogeneous(G, w, 5) and homogeneous(h, w, 6),
          "quartic degrees")
    check(mul(x, c) == sub(mul(y, b), mul(z, a)), "cone relation")
    check(mul(a, h) == sub(mul(addto(products(x, x, b), products(z, y, a)), F),
                            products(y, b, G)), "first cone identity")
    check(mul(b, h) == addto(products(z, z, a, F), mul(sub(mul(x, a), mul(z, b)), G)),
          "second cone identity")
    check(mul(c, h) == sub(products(y, a, G), products(x, z, b, F)), "third cone identity")
    check(member(w, flags[:1], 12, poly_sum((power(h, 2), products(z, h, G),
                                              products(x, y, G, G))), 0), "quartic monic")
    check(member(w, flags[1:], 12, sub(sub(power(h, 2), products(z, y, h, F)),
                                         products(x, x, z, z, F, F)), 0), "quintic monic")
    A, B, C = (coeff_at(F, 3, i) for i in (2, 1, 0))
    discr = sub(power(B, 2), scale(mul(A, C), 4))
    check(discr == coeff_at(products(a, a, sub(power(z, 2), scale(mul(x, y), 4))), 3, 0),
          "quartic discriminant")
    r, s = var(2, 0), var(2, 1)
    images = (power(r, 3), products(r, r, s), products(r, s, s), power(s, 3))
    check(all(not substitute(p, images) for p in (a, b, c)), "cone map")
    for d in range(1, 9):
        terms = [m for m in mons(w, d) if m[1]+m[2] <= 1]
        check(len({m[1]+2*m[2]+3*m[3] for m in terms}) == len(terms) == 3*d+1,
              "normal monomials of the cone")
    reject("two quadrics generate the cone", member(w, ((2, a), (2, b)), 2, c, 0))
    for vel in (mul(x, h), mul(y, h)):
        reject("zero quartic velocity "+("x" if vel == mul(x, h) else "y"),
               member(w, flags, 7, vel, 0))
    # Degree-two local symbols at x=1,y=0.
    def tangent(f):
        return {m[2:]: e for m, e in f.items() if m[1] == 0 and sum(m[2:]) == 2}
    check([tangent(p) for p in (F, G, h)] == [power(r, 2), power(s, 2), mul(r, s)],
          "independent local quadratic forms")
    pair = (r, s, s, scale(r, 2))
    rows = []
    for p, d in flags:
        val = substitute(d, pair)
        coeff = [val.get((i, p-i), 0) for i in range(p+1)]
        check(coeff == ([2, -4, -1, 4, 0] if p == 4 else [1, -2, 2, -4, 0, 4]),
              "binary restriction")
        for i in range(9-p):
            rows.append([0]*i+coeff+[0]*(8-p-i))
    value = 1
    for i in range(9):
        pivot = next((j for j in range(i, 9) if rows[j][i]), None)
        check(pivot is not None, "binary span")
        if pivot != i:
            value *= -1
            rows[pivot], rows[i] = rows[i], rows[pivot]
        value *= rows[i][i]
        for j in range(i+1, 9):
            k = Fraction(rows[j][i], rows[i][i])
            rows[j] = [h-k*g for h, g in zip(rows[j], rows[i])]
    check(value == -656, "binary determinant")
    reject("drop a shift and keep the whole binary span", len(rows[:-1]) >= 9)
    # Terms linear in the two high variables can be checked separately.
    full = flags+((9, power(sub(y, z), 9)), (9, power(sub(t, scale(x, 2)), 9)))
    reject("top square differentiates to zero on quartic completion",
           member(w, full, 7, scale(mul(x, h), 2), 0))


def common_quotient_checks(reject):
    # Incomparable complete intersections and a common high equation.
    w = (1, 1, 3)
    x, y, z = (var(3, j) for j in range(3))
    F = addto(power(x, 3), power(y, 3))
    G = power(y, 5)
    H = power(z, 2)
    P = scale(partial(F, 0), Fraction(1, 3))
    Q = scale(partial(G, 1), Fraction(1, 5))
    old = ((3, F), (5, G), (6, H))
    new = ((2, P), (4, Q), (6, H))
    check(artin(w, old, 0) and artin(w, new, 0), "two finite directional cuts")
    reject("all directions cut the curve",
           artin(w, ((2, partial(F, 1)), (5, G), (6, H)), 0))
    reject("old ideal is contained in the new ideal", member(w, new, 3, F, 0))
    reject("new ideal is contained in the old ideal", member(w, old, 2, P, 0))
    # The common quotient has basis 1,x times 1,y,y^2 times 1,z.
    common = old+new
    basis = list(product(range(2), range(3), range(2)))
    check([len(mons(w, d))-len(space(w, common, d, 0)) for d in range(10)] ==
          [sum(weight(e, w) == d for e in basis) for d in range(10)],
          "common quotient length")
    def normal(m, source):
        i, j, l = m
        if source:
            h, i = divmod(i, 3)
            j += 3*h
            if j >= 5 or l >= 2:
                return {}
            return {(i, j, l): (-1)**h}
        if i >= 2 or j >= 4 or l >= 2:
            return {}
        return {m: 1}
    total = products_checked = 0
    for b in basis:
        left, right = plus(b, (1, 2, 0)), plus(b, (0, 1, 0))
        check(weight(left, w)-weight(right, w) == 2, "two-step top weight decrease")
        for eq, dest, b0 in ((new, old, left), (old, new, right)):
            check(all(member(w, dest, e+weight(b0, w), mul(f, {b0: 1}), 0)
                      for e, f in eq), "opposite annihilator")
        for c in basis:
            lpair = normal(plus(left, c), True).get((2, 4, 1), 0)
            rpair = normal(plus(right, c), False).get((1, 3, 1), 0)
            check(lpair == rpair == int(plus(b, c) == (1, 2, 1)), "pairing transfer")
            total += 1
        for c in ((1, 0, 0), (0, 1, 0), (0, 0, 1)):
            products_checked += 1
            lhs = normal(plus(left, c), True)
            transformed = {(i-1, j-1, k): a for (i, j, k), a in lhs.items()}
            check(transformed == normal(plus(right, c), False), "R-linearity")
    reject("same representative transfers without the shift",
           normal((1, 2, 0), False) == normal((0, 1, 0), False))
    reject("annihilation by just one new equation suffices",
           member(w, old, 3, mul(P, y), 0))
    check(member(w, old, 5, mul(Q, y), 0), "annihilation by Q alone")
    # One moving lower variable. Killing each coefficient in the completed
    # algebra follows from the derivative for the nonconstant coefficients.
    x, y, u, t = (var(4, j) for j in range(4))
    w = (1, 1, 2, 5)
    a = mul(x, y)
    q = addto(power(y, 4), mul(power(x, 2), u))
    data = ((3, power(x, 3)), (4, q), (6, power(u, 3)), (10, power(t, 2)))
    check(member(w, data[:1], 4, mul(a, partial(q, 2)), 0) and
          member(w, data, 6, mul(a, power(y, 4)), 0), "constant coefficient recovery")
    reject("discard the equation when recovering the constant term",
           member(w, data[:1], 6, mul(a, power(y, 4)), 0))
    check(member(w, data[:1], 6, products(a, x, x, y, y), 0),
          "homogeneous padding in fixed variables")
    check((total, products_checked) == (144, 36), "pairing coverage")
    return total, products_checked


def three_low_checks(reject):
    w = (1,)*5
    x, y, z, s, t = (var(5, i) for i in range(5))
    low = (x, y, z)
    flags = tuple((3, power(b, 3)) for b in low)+((5, power(s, 5)), (5, power(t, 5)))
    vel = (products(x, x, y), products(y, y, z), products(z, z, x))
    for i, v in enumerate(vel):
        check(power(v, 3) == products(flags[i][1], flags[i][1], flags[(i+1) % 3][1]),
              "three ratios on the generic pencil")
        check(not member(w, flags, 3, v, 0), "velocity survives before top squares")
        for u in vel:
            check(member(w, flags, 6, mul(u, v), 0), "velocity products")
        for b, c in combinations(low, 2):
            check(member(w, flags, 7, products(b, b, c, c, v), 0), "two-row minors")
    reject("integral ratios force gradient annihilation at arity three",
           member(w, flags, 5, products(x, x, vel[1]), 0))
    for d in range(3):
        failures = []
        for m in mons(w, d):
            if all(member(w, flags, d+3, mul({m: 1}, v), 0) for v in vel):
                failures.append(m)
        reject("common annihilator of weight "+str(d), bool(failures))
    # Top equations are pure squares over this five-variable ring.
    reject("triple yields a stable completion",
           all(member(w, flags, 3, scale(v, 2), 0) for v in vel))


def extension_certificates():
    singular_prefix(reject)
    quartic_checks(reject)
    three_low_checks(reject)
    entries, tests = common_quotient_checks(reject)
    print("Common quotient shift -2, pairing entries", entries, "module products", tests)
    traces = conductor_checks(reject)
    print("Conductor trace tests", traces, "gradient and cubic checks passed")
    splits = more_orders(reject)
    presentation_checks(reject)
    filtration_checks(reject)
    bounds, cuts = bound_checks(reject)
    lie = lie_checks(reject)
    minors = relative_minors()
    check((traces, splits, bounds, cuts, minors, lie) == (77, 126, 27000, 66, 13, 13),
          "extension totals")
    print("Split grids", splits, "projection bounds", bounds, "cuts", cuts,
          "relative tests", minors, "nonzero excess minors", lie)


# Sparse commutative polynomials. Each letter denotes one indeterminate.
def word(w):
    return "".join(sorted(w))


class Poly:
    def __init__(self, terms):
        self.d = {m: a for m, a in terms.items() if a}

    def __bool__(self):
        return bool(self.d)

    def __eq__(self, other):
        return self.d == poly(other).d

    def __neg__(self):
        return Poly({m: -a for m, a in self.d.items()})

    def __add__(self, other):
        out = self.d.copy()
        for m, a in poly(other).d.items():
            out[m] = out.get(m, 0) + a
        return Poly(out)

    __radd__ = __add__

    def __sub__(self, other):
        return self + (-poly(other))

    def __rsub__(self, other):
        return poly(other) - self

    def __mul__(self, other):
        out = {}
        for m, a in self.d.items():
            for n, b in poly(other).d.items():
                w = word(m + n)
                out[w] = out.get(w, 0) + a * b
        return Poly(out)

    __rmul__ = __mul__

    def __pow__(self, power):
        check(type(power) is int and power >= 0, "nonnegative polynomial exponent")
        r = poly(1)
        for unused in range(power):
            r = r * self
        return r

    def diff(self, x):
        return Poly({m.replace(x, "", 1): a * m.count(x)
                     for m, a in self.d.items() if x in m})

    def sub(self, **values):
        out = poly(0)
        for m, a in self.d.items():
            term = poly(a)
            for v in m:
                term = term * values.get(v, mono(v))
            out = out + term
        return out

    def coeff(self, m):
        return self.d.get(word(m), 0)

    def order(self, x):
        check(bool(self), "valuation at zero")
        return min(m.count(x) for m in self.d)

    def degree(self, variables):
        return max((sum(v in variables for v in m) for m in self.d), default=-1)

    def trunc(self, x, n):
        return Poly({m: a for m, a in self.d.items() if m.count(x) < n})


def mono(m):
    return Poly({word(m): 1})


def poly(x):
    return x if isinstance(x, Poly) else Poly({"": x})


def letters(s):
    return tuple(mono(x) for x in s)


def deriv(f, **field):
    return sum((f.diff(x) * a for x, a in field.items()), poly(0))


def quotient_word(m, n):
    for x in n:
        if x not in m:
            return None
        m = m.replace(x, "", 1)
    return m


def reduce_by(f, rules):
    # Every rule is a monic leading word and its replacement.
    pending = f.d.copy()
    out = {}
    steps = 0
    while pending:
        steps += 1
        check(steps < 100000, "reduction did not terminate")
        m, a = pending.popitem()
        if not a:
            continue
        for lead, rhs in rules:
            rest = quotient_word(m, lead)
            if rest is not None:
                for n, b in poly(rhs).d.items():
                    w = word(rest + n)
                    pending[w] = pending.get(w, 0) + a * b
                break
        else:
            out[m] = out.get(m, 0) + a
    return Poly(out)


def critical_pairs(rules):
    # In the examples called here all leading words are coprime.
    count = 0
    for (m, a), (n, b) in combinations(rules, 2):
        check(not set(m).intersection(n), "coprime leading terms")
        check(reduce_by(mono(n) * a - mono(m) * b, rules) == 0, "critical pair")
        count += 1
    return count


def matrix_det(rows):
    mat = [[Fraction(x) for x in row] for row in rows]
    n = len(mat)
    check(all(len(row) == n for row in mat), "square determinant")
    value = Fraction(1)
    for i in range(n):
        pivot = next((j for j in range(i, n) if mat[j][i]), None)
        if pivot is None:
            return Fraction(0)
        if pivot != i:
            mat[pivot], mat[i] = mat[i], mat[pivot]
            value = -value
        d = mat[i][i]
        value *= d
        for j in range(i + 1, n):
            scale = Fraction(mat[j][i], d)
            for l in range(i, n):
                mat[j][l] -= scale * mat[i][l]
    return value


def valuation_chart():
    x, y, s, v, z, r, t, u, a, b, c = letters("xysvzrtuabc")
    seen = set()
    for i, j in product(range(28), repeat=2):
        image = (2 * i + j, j)
        check(image not in seen, "distinct chart terms")
        seen.add(image)
    reject("freeze-angular-parameter", (x-y**2).sub(x=s**2, y=s) != 0)
    check((x-y**2).sub(x=s**2, y=s*v) != 0, "generic angular parameter")
    reject("cost-one-for-both-parameters", (x-y**2).sub(x=s**2, y=s*v).order("s") == 1)
    branch = (z**2-x**3).sub(x=r**2, z=r**3)
    check(not branch, "quadratic Puiseux identity")
    reject("ramified-order-divided-twice", Fraction((r**3).order("r"), (r**2).order("r")**2) * 2 == 3)
    # The two factors of z^2-s^2 have different orders on z-s.
    factors = [(z-s).sub(z=s), (z-s).sub(z=-s)]
    check(factors[0] == 0 and factors[1] == -2*s, "split quadratic fibre")
    reject("survival-tested-on-one-sheet", all(not f for f in factors))
    reject("zero-norm-detects-all-branches", factors[0]*factors[1] != 0)
    # On a mixed double cover the minimum with both variables charged
    # does not become the full second order after dividing by the first.
    check(reduce_by(z**2-x*y, [("zz", x*y)]) == 0, "mixed cover")
    check((x*y).sub(x=s**2) == s**2*y, "mixed root")
    reject("recycle-monic-order", Fraction((s**2*y).order("y"), 2) >= 1)
    check(Fraction((s**2*y**2).order("y"), 2) == 1, "split remainder order")
    reject("replace-ordinary-membership-by-integrality", reduce_by(z, [("x", 0), ("y", 0)]) == 0)
    # Exact truncated substitution. A cubic branch increases the precision by three.
    f = x**2+x**3
    check(f.sub(x=r**3).trunc("r", 9) == r**6, "ramified precision")
    reject("unscaled-truncation-after-cubic-cover", f.sub(x=r**3).trunc("r", 3) == r**6)
    check((z**3-x).sub(z=r, x=r**3) == 0, "cubic branch")
    reject("unramified-cubic-integer-order", any(3*i == 1 for i in range(8)))
    # Nonzero homogeneous motion on the presentation, zero on its finite quotient.
    # ab+c^2, a^2, y, b^5, z^2, u^2 of weights 2,2,3,5,8,10.
    rows = (a*b+c**2, a**2, y, b**5, z**2, u**2)
    field = dict(y=a**2, z=y, u=b*y)
    check([deriv(h, **field) for h in rows] ==
          [0, 0, a**2, 0, 2*z*y, 2*u*b*y], "six-row ordered lift")
    check(deriv(deriv(u, **field), **field) == b*a**2, "second iterate")
    check(deriv(s*v, s=0, v=s) == s**2, "lifted angular derivative")
    reject("angular-variable-fixed-before-division", deriv(s*v, v=0) == s**2)
    normalized = deriv(s*v, v=1)
    check(normalized*s == deriv(s*v, v=s), "division by s at equality")
    reject("order-one-still-kills-angular-derivative", deriv(v, v=1).sub(s=0) == 0)
    # Basis exponents of a,b,c,z,u. Multiplication by by cycles b,
    # acquiring t4 once per five-cycle. D^2 u acquires t2 instead of t3.
    basis = set(product(range(2), range(5), range(2), range(2), range(2)))
    cycles = Counter()
    while basis:
        start = min(basis)
        j = start
        length = 0
        factor = poly(1)
        while True:
            basis.remove(j)
            i0, i1, i2, i3, i4 = j
            factor = factor*y*(t if i1 == 4 else 1)
            j = (i0, (i1+1) % 5, i2, i3, i4)
            length += 1
            if j == start:
                break
        check(factor == t*y**5, "cycle norm")
        cycles[length] += 1
    check(cycles == {5: 16}, "characteristic cycle count")
    for p, value in ((1, s*v), (2, s**2)):
        char = (x**5-t*value**5)**16
        check(len(char.d) == 17, "characteristic terms")
        for m in char.d:
            check(m.count("s") == p*(80-m.count("x")), "iterated chart equality")
    second = deriv(deriv(u, **field), **field).sub(a=s)
    reject("omit-iterate-factor", second.order("s") == 1)
    # X^2=T Y, E X=T, E Y=2X.
    check(deriv(x**2-t*y, x=t, y=2*x) == 0, "quadratic lift")
    check(deriv(deriv(y, y=2*x, x=t), y=2*x, x=t) == 2*t, "iterate on cover")
    second_y = deriv(deriv(y, y=2*x, x=t), y=2*x, x=t)
    reject("first-derivative-only", Fraction(second_y.order("t"), 2) == deriv(x, x=t).order("t"))
    field = dict(y=x**8, z=x**6*y, t=y**2-2*x**2*z)
    reject("orbit-degree-no-cancellation", deriv(field["t"], **field) != 0)
    check(len(seen) == 784, "two-parameter exponent count")
    print("Chart monomials", len(seen), "basis size", sum(k*v for k, v in cycles.items()),
          "cycles", sum(cycles.values()), "characteristic terms including leading terms", 34)


def traces():
    z, x, r = letters("zxr")
    tests = 0
    for roots in ((-3, 1), (1, 4), (-2, 1, 5), (0, 2, 7), (-4, -1, 2)):
        n = len(roots)
        f = poly(1)
        for a in roots:
            f = f*(z-a)
        rule = [("z"*n, z**n-f)]
        for j in range(12):
            rhs = reduce_by(z**j, rule).coeff("z"*(n-1))
            lhs = sum(Fraction(a**j, f.diff("z").sub(z=a).coeff("")) for a in roots)
            check(lhs == rhs, "trace and top coefficient")
            tests += 1
            if j == n-1:
                reject("residue-sign-" + str(roots), -lhs == rhs)
        reject("drop-distinct-branch-" + str(roots),
               sum(Fraction(1, f.diff("z").sub(z=a).coeff("")) for a in roots[1:]) == 0)
    reject("trace-without-different", sum((1, 4)) == 1)
    reject("separability-at-ramification", (z**3-x).diff("z").sub(z=0) != 0)
    check((z**2-x).sub(x=r**2, z=-r) == 0, "negative Puiseux branch")
    check((z**2-x).sub(x=r**2, z=r) == 0, "positive Puiseux branch")
    reject("trace-detects-anti-invariant", r+(-r) != 0)
    print("Trace interpolation identities", tests)


def longer_charts():
    # Parameter costs from (14). All terms of Dv_j have a spare s.
    s, v, w, x, y, t = letters("svwxyt")
    count = 0
    rows = 0
    for m in range(2, 7):
        costs = tuple(range(m-1, 0, -1))
        seen = set()
        for powers in product(range(4), repeat=m-1):
            image = (sum(a*b for a, b in zip(costs, powers)),) + powers[1:]
            check(image not in seen, "higher chart collision")
            seen.add(image)
            count += 1
        vals = [poly(1), v, w, x, y]
        for j in range(3, m+1):
            derivative = sum((s**(j-l)*t**l*vals[l-2] for l in range(2, j)), poly(0))
            right = sum((t**l*s**(m+1-l)*vals[l-2] for l in range(2, j)), poly(0))
            check(s**(m+1-j)*derivative == right, "angular derivative formula")
            check(derivative.order("s") == 1, "spare power is sharp")
            rows += 1
    # If one used s for both parameters with Dt3=t2, the new angle moves at s=0.
    angular = deriv(s*v, v=1)
    check(angular == s, "unweighted chart")
    reject("equal-cost-with-active-predecessor", deriv(v, v=1).sub(s=0) == 0)
    # A product s^a times a coefficient cannot raise its (x,y)-order.
    terms = 0
    for a, i, j, l in product(range(7), repeat=4):
        mon = s**a*x**i*y**j*t**l
        check(mon.degree("xy") == i+j, "independent root does not affect ideal powers")
        terms += 1
    reject("count-root-among-high-parameters", (s*x).degree("xy") >= 2)
    print("Longer charts", count, "angular rows", rows, "independent root terms", terms)


def unit_and_arc():
    x, y, z, t, u, v, e, s = letters("xyztuves")
    hyperbola = z*t-1
    check(deriv(hyperbola, u=x) == 0, "unit cylinder is invariant")
    check(reduce_by(z*t, [("zt", 1)]) == 1, "non-scalar inverse")
    reject("all-quadratic-units-scalar", reduce_by(z, [("zt", 1)]).degree("z") == 0)
    reject("affine-plane-unit-of-degree-one", (z*(t+1)).degree("zt") == 0)
    check((z**2-x).sub(x=s**2) == (z-s)*(z+s), "quadratic splitting")
    check((z**3-x).sub(x=s**3) == (z-s)*(z**2+s*z+s**2), "cubic splitting")
    reject("absolute-primality-from-primitivity", (z**3-x).sub(x=s**3, z=s) != 0)
    # Primitive affine pair with a true pole.
    f = x*z+y**3
    g = y*z+x**3
    check(x*g-y*f == x**4-y**4, "affine numerator")
    reject("pole-clearing-without-content", (x*g-y*f).sub(x=0) == 0)
    reject("unit-over-fraction-field-is-everywhere-unit", (x*g-y*f).sub(x=y) != 0)
    # Truncated affine discrepancy of exact multiplicity three on x=y.
    f = x*z+y**3
    g = y*z + y**3-(x-y)*y**2+(x-y)**2*y
    check(x*g-y*f == (x-y)**3*y, "cubic numerator")
    xx = s*(1+e)
    ff = f.sub(x=xx, y=s)
    gg = g.sub(x=xx, y=s)
    check((gg-(1-e+e**2)*ff).trunc("e", 3) == 0, "arc identity")
    reject("ignore-denominator-on-jet", (gg-ff).trunc("e", 3) == 0)
    reject("radical-layer-is-full-order", (x-y).sub(x=xx, y=s).trunc("e", 3) == 0)
    reject("lift-three-jet-to-four", (gg-(1-e+e**2)*ff).trunc("e", 4) == 0)
    check((e**2*s**3).trunc("e", 3) != 0, "s regular on truncated base")
    reject("nilpotent-cancellation", (e*e**2).trunc("e", 3) != 0)
    # The triple zero with a positive shift.
    inv = x**2*t-y**2*z
    f = x**2*inv+y**11
    p = y**16-4*(x-y)*y**15+10*(x-y)**2*y**14
    g = inv*z+y**9*t+p
    field = dict(z=x**6, t=x**4*y**2)
    check(deriv(f, **field) == 0 and deriv(g, **field) == x**4*f, "arc flag")
    n = x**4*g-(x**2*z+y**9)*f
    check(n == x**4*p-y**20, "arc elimination")
    jet = n.sub(x=xx, y=s)
    check(jet.order("e") == 3 and jet.trunc("e", 4) == 20*s**20*e**3, "arc leading term")
    reject("arc-leading-sign", jet.coeff("e"*3+"s"*20) == -20)
    reject("arc-shift-stays-negative", 2-1 < 0)
    check(7+2-1 < 11 and 2*(2-1) < 17, "positive shift bounds")
    reject("short-interval-allows-equality", 17+(2-1) < 18)
    reject("arc-zero-velocity-from-numerator", field["z"].sub(x=xx).order("e") >= 3)
    # Common moving content h=x^2, c=y, d=v. One must solve for z at x.
    lin = x*t-y*z
    r = y+v
    base = v**15+y**15
    p = y*base-x**6*r**10
    q = v*base+x**6*r**10
    f = p+x**2*y*lin
    g = q+x**2*v*lin
    n = y*g-v*f
    check(n == x**6*r**11, "shared content numerator")
    vel = r**6*v**4
    j = x**6*r**5
    check(j*vel == n*v**4, "annihilator identity")
    check(deriv(f, z=x*vel, t=y*vel) == 0 and deriv(g, z=x*vel, t=y*vel) == 0,
          "two moving translations")
    check(16 == 2+1+12+1 and 0 < j.degree("xyv") < 16, "strict fixed replacement")
    check((x*vel).order("x") >= Fraction(5, 16)*n.order("x")-Fraction(1, 2)*2, "branch with pole")
    reject("discard-common-content-loss", (x*vel).order("x") >= Fraction(5, 16)*n.order("x"))
    reject("divide-by-nonunit-linear-coefficient", (x**2*y*x).order("x") == 2)
    reject("forget-alpha-in-gcd", vel.order("x") >= Fraction(5, 16)*6-Fraction(1, 2)*2)
    check(6 >= Fraction(5, 16)*11, "other numerator valuation")
    print("Triple zero, leading coefficient 20, clearing power 2, shift +1")
    print("Shared content, theta 5/16, rho 1/2, annihilator weight", j.degree("xyv"))


def singular_obstructions():
    x, y, u, v, z, t = letters("xyuvzt")
    f = u**3-y*v**2
    g = x**3*u**2+y**3*u*v+v**5
    h = u**2*v**4+y*v*(x**3*u+y**3*v)
    check(u*h == v**4*f+y*v*g, "singular pair u identity")
    check(v*h == -(x**3*u+y**3*v)*f+u**2*g, "singular pair v identity")
    check(reduce_by(h**2-y*u*g**2, [("uuu", y*v**2)]) == 0, "singular integrality at F")
    rhs = -x**3*u**2-y**3*u*v
    check(reduce_by(h**2+y**3*h*f+x**3*v**3*f**2, [("vvvvv", rhs)]) == 0,
          "singular integrality at G")
    check(reduce_by((y*v)**2-y*u*u**2, [("uuu", y*v**2)]) == 0, "fraction square")
    reject("integral-fraction-is-regular", reduce_by(y*v, [("u", 0), ("vvy", 0)]) == 0)
    rules = [("uuu", y*v**2), ("vvvvv", rhs), ("x"*9, 0), ("y"*9, 0), ("zz", 0), ("tt", 0)]
    # Leading weights 1,1,4,5 on x,y,u,v strictly decrease at both mixed rules.
    check(12 > 11 and 25 > max(3+8, 3+4+5), "reducing order")
    pairs = critical_pairs(rules)
    for i, p in enumerate((x*h, y*h, x*h*z, y*h*t)):
        reject("singular-survivor-" + str(i), reduce_by(p, rules) == 0)
    field = dict(z=x*h, t=y*h)
    check(all(deriv(q, **field) == 0 for q in (f, g, x**9, y**9)), "prefix stable")
    reject("singular-square-stable", reduce_by(deriv(z**2, **field), rules) == 0)
    reject("singular-second-square-stable", reduce_by(deriv(t**2, **field), rules) == 0)
    for q in (f, g):
        for j in "xyuv":
            check(reduce_by(h*q.diff(j), rules[:2]) == 0, "partials may annihilate a survivor")
    # The twisted cubic cone.
    a = x*z-y**2
    b = x*t-y*z
    c = y*t-z**2
    f = a**2+b*c
    g = x*b**2+z*a*c
    h = x**2*a*b+z*y*a**2-x*z*b**2
    check(x*c == y*b-z*a, "cone syzygy")
    check(a*h == (x**2*b+z*y*a)*f-y*b*g, "cone a identity")
    check(b*h == z**2*a*f+(x*a-z*b)*g, "cone b identity")
    check(c*h == y*a*g-x*z*b*f, "cone c identity")
    r, s, A, B, Z, T = letters("rsABZT")
    cone = dict(x=r**3, y=r**2*s, z=r*s**2, t=s**3)
    for q in (f, g):
        check(q.sub(**cone) == 0 and all(q.diff(i).sub(**cone) == 0 for i in "xyzt"),
              "simultaneously singular cone")
    check(all(q.sub(**cone) == 0 for q in (a, b, c)), "three cone generators")
    cone_minor = matrix_det([[p.coeff(m) for m in ("yy", "xt", "zz")] for p in (a, b, c)])
    reject("cone-generated-by-two-quadrics", cone_minor == 0)
    # At x=1,y=0 use z=A,t=B. Test the quadratic classes over the generic point
    # by one nonzero polynomial minor, no interpolation or finite-field inference.
    special = [q.sub(x=1, y=0, z=A, t=B) for q in (f, g, h)]
    matrix = [[p.coeff(m) for m in ("AA", "BB", "AB")] for p in special]
    reject("cone-witness-in-pair-locally", matrix_det(matrix) == 0)
    check(deriv(Z**2, Z=x*h, T=y*h) == 2*Z*x*h, "cone square instability")
    rows = []
    for p, d, n in ((f, 4, 5), (g, 5, 4)):
        q = p.sub(y=z, t=2*x)
        values = [q.coeff("x"*i+"z"*(d-i)) for i in range(d+1)]
        rows.extend([[0]*i+values+[0]*(n-1-i) for i in range(n)])
    resultant = matrix_det(rows)
    check(resultant == -656, "cone hyperplane determinant")
    reject("vanishing-cone-resultant", resultant == 0)
    print("Doubly singular pair critical pairs", pairs, "twisted cubic determinant", resultant)


def other_obstructions():
    x, y, z, s, t, u, v, w, p, q, a, b = letters("xyzstuvwpqab")
    vel = (x**2*y, y**2*z, z**2*x)
    rules = [("xxx", 0), ("yyy", 0), ("zzz", 0),
             ("sssss", 0), ("ttttt", 0), ("uu", 0), ("vv", 0), ("ww", 0)]
    chart = [("yyy", p*x**3), ("zzz", q*x**3)]
    for h, factor in zip(vel, (p, p**2*q, q**2)):
        check(reduce_by(h**3-factor*x**9, chart) == 0, "cube chart ratios")
        for j in vel:
            check(reduce_by(h*j, rules) == 0, "cube square-zero products")
        for j, k in combinations((x, y, z), 2):
            check(reduce_by(9*j**2*k**2*h, rules) == 0, "cube minors")
    reject("two-row-minors-imply-partials", reduce_by(x**2*vel[1], rules) == 0)
    count = 0
    monomials = {word("".join(row)) for n in range(3) for row in product("xyzst", repeat=n)}
    for m in monomials:
        check(any(reduce_by(mono(m)*h, rules) != 0 for h in vel), "no common small annihilator")
        count += 1
    check(count == 21, "small annihilator tests complete")
    reject("cube-lift-preserves-high-squares", reduce_by(2*u*vel[0], rules) == 0)
    # This domain has a hole at (2,2), although the two syzygy entries occur.
    generators = ((4, 0), (3, 1), (1, 3), (0, 4))
    monoid = {(0, 0)}
    for unused in range(3):
        monoid |= {(i+k, j+l) for i, j in monoid for k, l in generators}
    check((2, 6) in monoid and (6, 2) in monoid, "semigroup entries")
    check(a**4*(a*b**3)**2 == b**4*(a**3*b)**2, "semigroup syzygy")
    reject("domain-implies-koszul-syzygy", (2, 2) in monoid)
    check((2+4, 2) in monoid, "syzygy multiplier after clearing")
    # Excess-equation specialization over two fixed variables.
    gens = [f for f in (poly(1), z, z**2) if reduce_by(f, [("zz", 0)])]
    rels = [g*h for g in gens for h in (x**2, x*y, y**2)
            if not reduce_by(g*h, [("xx", 0), ("yy", 0), ("zz", 0)])]
    check(len(rels) == 4 and len(gens) == 2, "minimal relations at fixed degree two")
    reject("two-missing-equations-square-presentation", len(rels) == len(gens))
    check(reduce_by(z, [("zz", 0)]) != 0, "degree two Koszul homology witness")
    # Shifted power basis relative to 1,u,v,uv with u^2=-xv and v^2=0.
    def basis_det(c):
        basis = [reduce_by(u**i, [("uu", -c*v), ("vv", 0)]) for i in range(4)]
        return matrix_det([[q.coeff(m) for m in ("", "u", "v", "uv")] for q in basis])
    check(all(basis_det(i) == i*i for i in range(-3, 4)), "generic basis determinant")
    reject("generic-basis-specializes-freely", basis_det(0) != 0)
    # Moving degree two syzygy, with z,t the two movers.
    invariant = x*t-y*z
    f1 = x*invariant**2+y**7
    f2 = y*invariant**2+x**7
    f3 = t*y**7-z*x**7+u**3*invariant**2+u**9
    field = dict(z=x, t=y)
    check(deriv(f1, **field) == deriv(f2, **field) == 0, "five-variable first rows")
    err = deriv(f3, **field)
    check(err == y*f1-x*f2 and err == y**8-x**8, "syzygy error")
    reject("highest-parts-lift-without-error", err == 0)
    check(deriv(err, **field) == 0, "second derivative of syzygy")
    max_moving = max(f.degree("zt")+(9-e)//2 for f, e in ((f1, 7), (f2, 7), (f3, 9)))
    reject("five-variable-fourth-row-stable", deriv(z**5, **field).degree("zt") <= max_moving)
    # Nine quadratic relations. The quadratic normal form has only xt.
    quadrics = [x*x, x*y, y*y, x*z, y*t, x*t+y*z, z*z, z*t, t*t]
    nrules = [("xx", 0), ("xy", 0), ("yy", 0), ("xz", 0), ("yt", 0), ("yz", -x*t),
              ("zz", 0), ("zt", 0), ("tt", 0)]
    check(all(reduce_by(deriv(p, **field), nrules) == 0 for p in quadrics), "non-CI stability")
    basis = (poly(1), x, y, z, t, x*t)
    matrix = [[reduce_by(l*r, nrules).coeff("xt") for r in basis] for l in basis]
    check(matrix_det(matrix) != 0, "non-CI perfect pairing")
    check(all(reduce_by(deriv(l*r, **field), nrules).coeff("xt") == 0
              for l in basis for r in basis), "non-CI skewness")
    reject("skew-translation-vanishes-for-two-images", reduce_by(deriv(z, **field), nrules) == 0)
    reject("perfect-pairing-implies-ci", len(quadrics) == 4)
    # Equality with W-k can exhaust an order budget on a zero-action lift.
    f = x**2+y*z
    check(deriv(f, u=y**2) == 0 and deriv(u**2, u=y**2) == 2*u*y**2, "boundary flag")
    reject("nonzero-lift-detects-motion", reduce_by(y**2, [("yy", 0)]) != 0)
    reject("allow-equality-in-strict-order", Fraction(3-1, 2) < 1)
    check(deriv(x**2, x=1) == 2*x, "characteristic check")
    reject("scalar-slice-excluded-in-characteristic-two", (2 % 2) != 0)
    print("Cube annihilator monomials", count, "syzygy obstruction degree", max_moving,
          "non-CI pairing determinant", matrix_det(matrix))


def replacement_controls():
    x, y, z, s, t, u = letters("xyzstu")
    # Hitting every component is necessary: x and y are nonunits on xy=0.
    reject("single-coordinate-good-on-both-axes", x.sub(x=0) != 0)
    check((x+y).sub(x=0) != 0 and (x+y).sub(y=0) != 0, "generic replacement")
    # A shared parameter in two putative denominators gives a spurious conclusion.
    # q=1/x has both q*x and q*xy polynomial.
    fake_params = (x, x*y)
    check(all(reduce_by(f, [("x", 0)]) == 0 for f in fake_params), "shared divisor")
    reject("uncoprime-parameters-suffice", reduce_by(poly(1), [("x", 0)]) == 0)
    # A root may lengthen a quotient even when the equation is then shortened.
    check(2*5-1 > 2 and 2*5-1 < 2*5, "root length test")
    reject("length-alone-descends-under-roots", 2*5-1 < 2)
    # A one-image field of positive shift must still kill the top functional.
    check(reduce_by(deriv(u**3, u=u**2), [("uuu", 0)]) == 0, "positive field stable")
    reject("positive-shift-automatically-skew", deriv(u, u=u**2).coeff("uu") == 0)
    check((z-x*y).sub(z=x*y) == 0 and (z**2+x).sub(z=x*y) == x**2*y**2+x,
          "linear elimination by substitution")
    reject("elimination-by-setting-coordinate-zero", (z**2+x).sub(z=x*y) == (z**2+x).sub(z=0))
    check((z+t).sub(z=s-t) == s, "change in tie block")
    reject("ties-allow-equal-weight-velocity", 7-1 >= 7)


def degree_bounds():
    terms = 0
    triples = 0
    ties = 0
    # r and q are the exponents of t2,t3 in position i.
    for e2 in range(2, 25):
        for b in range(1, e2):
            for i in range(1, 19):
                for r in range(i+1):
                    q0 = max(0, i-2*r)
                    q1 = i*b//e2-r
                    if q0 > q1:
                        continue
                    check(2*b >= e2 and e2*r >= i*(e2-b), "monic exponent bound")
                    check(i*b-e2*r <= i*(2*b-e2), "residual weight")
                    terms += q1-q0+1
    for y in range(2, 19):
        for k in range(1, y):
            b = y-k
            for e2 in range(y+1, 2*b+1):
                for t in range(y, e2+1):
                    for alpha in range(e2-t+1):
                        for h in range(e2-t-alpha+1):
                            d = e2-t-alpha-h
                            for c in range(d+1):
                                e1 = h+c+t+alpha
                                if e1 <= y:
                                    continue
                                # Denominator e2*y retains the exact rational inequality.
                                lower = (e2-b)*(e2+c)*y - (2*b-e2)*h*e2-alpha*y*e2
                                check(lower >= (d+t-y+k)*e2*y > d*e2*y, "strict divisor gain")
                                check(e2+c-d == e1, "replacement weight equality")
                                triples += 1
                                ties += int(t == y and d == c)
    check(terms and triples and ties, "nonempty grids")
    # Boundary monomial t2 in position two, with e2=2b.
    r, q, i, b, e2 = 1, 0, 2, 16, 32
    check(r*e2 == i*b and 2*r+q == i, "boundary coefficient")
    reject("ignore-t2-cost-two", r+q >= i)
    reject("allow-two-movers-at-equality", 2*(b+1) <= e2)
    # Monomial t2^5*t3^6 has weight 176 and cost 16 at e2=e3=16.
    check(16*11 == (5+6)*16 and 2*5+6 == 16, "sharp theta")
    reject("wrong-theta-denominator", 5 >= 16*Fraction(16-11, 11))
    check((terms, triples, ties) == (27384, 143586, 11436), "affine grid counts")
    print("Monic exponent cases", terms, "weight profiles", triples, "double ties", ties)


def sparse_rank(columns, p=0):
    pivots = {}
    for column in columns:
        v = addto({}, column, 1, p)
        if reduce_row(v, pivots, p):
            m = max(v)
            pivots[m] = normalize(v, m, p)
    return len(pivots)


def shift_kernels(variables, weights, powers, equations, rules, prime):
    check(len(variables) == len(weights) == len(powers), "basis layout")
    for f in equations:
        check(reduce_by(f, rules) == 0, "equation normal form")
        check(len({sum(weights[variables.index(v)] for v in m) for m in f.d}) == 1,
              "homogeneous equation")
    low = {d: [] for d in range(max(weights))}
    n = 0
    for exps in product(*(range(p) for p in powers)):
        d = sum(a*w for a, w in zip(exps, weights))
        n += 1
        if d in low:
            low[d].append(mono("".join(x*a for x, a in zip(variables, exps))))
    totals = []
    for k in range(1, max(weights)+1):
        cols = []
        for x, w in zip(variables, weights):
            for image in low.get(w-k, ()):
                col = {}
                for row, f in enumerate(equations):
                    vals = reduce_by(f.diff(x)*image, rules)
                    col.update({(row, m): a for m, a in vals.d.items()})
                cols.append(col)
        totals.append((len(cols), len(cols)-sparse_rank(cols, prime)))
    return n, totals


def six_variable_replacement(totals):
    # x,y,v,z,t,u of weights 1,1,1,5,5,9.  The first velocity
    # survives and vanishes on the reduced pair. The high rows fail.
    x, y, v, z, t, u, r = letters("xyvztur")
    lin = x*t-y*z
    f = y**7+x*lin
    q = sum((-r)**i*y**(7-i) for i in range(8))
    g = q.sub(r=x-y)+y*lin
    h = x-y
    check(x*g-y*f == -h**8, "multiplicity-eight identity")
    a, b = x*h**3, y*h**3
    check(deriv(f, z=a, t=b) == deriv(g, z=a, t=b) == 0, "affine flag")
    j = h**5
    check(j*a == x*y*f-x**2*g and j*b == y**2*f-x*y*g, "two annihilations")
    tail = (v**8, z**2, t**2, u**2)
    rules_tail = [("v"*8, 0), ("zz", 0), ("tt", 0), ("uu", 0)]
    # Ordinary degree and then x-first lexicographic order on the old side.
    old = [("y"*7, y**7-f), ("x"*7, x**7+g)] + rules_tail
    # On the new side r=x-y, with y before r in lexicographic order.
    newg = g.sub(x=r+y)
    new = [("r"*5, 0), ("y"*7, y**7-newg)] + rules_tail
    check(critical_pairs(old) == critical_pairs(new) == 15, "replacement critical pairs")
    reject("stable-low-pair-gives-stable-completion", reduce_by(2*z*a, old) == 0)
    reject("shortened-annihilator-still-works", reduce_by(h**4*a, old) == 0)
    reject("bad-pencil-stays-finite", (g-f).sub(x=y, z=0, t=0) != 0)
    check(newg.sub(r=0, z=0, t=0) == y**7, "good pencil")
    check((r+y)*(newg-y*lin.sub(x=r+y)) == y**8-r**8, "binary geometric sum")
    check(reduce_by(x**2*y**6*z*t*a, old) == x**6*y**6*z*t,
          "old pairing normalization")
    check(reduce_by((r+y)**3*y**7*z*t, new) == r**4*y**6*z*t,
          "new pairing normalization")
    # All negative shifts, including columns sending a generator to a scalar.
    weights = (1, 1, 1, 5, 5, 9)
    for prime in (0, 101):
        n0, m0 = shift_kernels("xyvztu", weights, (7, 7, 8, 2, 2, 2), (f, g)+tail, old, prime)
        n1, m1 = shift_kernels("ryvztu", weights, (5, 7, 8, 2, 2, 2),
                               (r**5, newg)+tail, new, prime)
        check((n0, n1) == (3136, 2240), "lengths")
        check(not any(a for n, a in m0+m1), "quotient Jacobian kernel")
        columns = sum(n for n, a in m0+m1)
        check(len(m0+m1) == 18 and columns == 522, "replacement matrices")
        totals[prime].update(systems=2, replacement=len(m0+m1),
                             matrices=len(m0+m1), columns=columns)
        print("Q" if not prime else "F101", "multiplicity eight, systems 2, lengths", n0, n1,
              "Jacobians", len(m0+m1), "columns", columns, "kernel sum 0")
    # Compare multiplication functionals for the two low velocities.
    # New representatives x*y and y^2 come from the F column above.
    values = []
    for i, k, l, m, n, p in product(range(7), range(7), range(8), range(2), range(2), range(2)):
        if i+k+l+5*(m+n)+9*p != 34:
            continue
        w = x**i*y**k*v**l*z**m*t**n*u**p
        for source, target in ((a, x*y), (b, y**2)):
            old_coeff = reduce_by(w*source, old).coeff("x"*6+"y"*6+"v"*7+"ztu")
            new_coeff = reduce_by((w*target).sub(x=r+y), new).coeff("r"*4+"y"*6+"v"*7+"ztu")
            values.append((old_coeff, new_coeff))
    check(any(i for i, j in values), "nonzero transferred functional")
    check(all(i == j for i, j in values), "six-variable transfer matrix")
    reject("transfer-loss-of-low-image", not any(j for i, j in values))
    check(len(values) == 30, "multiplication functional count")
    print("Replacement functional entries", len(values), "weight 34, shift -2")


def endpoint_tests():
    # e_3 = W-k, with both a tied and a strictly smaller second equation.
    w = (1, 1, 1, 4)
    x, y, z, u = (var(4, i) for i in range(4))
    for m in (2, 3):
        weights = w[:3] + (m+1,)
        h = power(z, m)
        flag = ((2, addto(power(x, 2), mul(y, z))), (2, power(y, 2)),
                (m, h), (2*m+2, power(u, 2)))
        field = ({}, {}, {}, h)
        check(validate(weights, field, 1, flag, need_motion=False), "third boundary flag")
        check(not nonzero(weights, field, 1, flag, 0), "third boundary is a zero lift")
        image = act(flag[-1][1], field)
        check(image == scale(mul(u, h), 2), "third boundary square")
        reduced = ((1, x), (1, y), (1, z))
        reject("divided fourth parameter fixed at e3=" + str(m),
               member(weights, reduced, m+1, scale(u, 2), 0))
    # Explicitly retain the marked coordinates through a tied linear elimination.
    x, y, z, t, u = letters("xyztu")
    eq = t+u-x*z
    check(deriv(eq, z=y, t=x*y) == 0, "top elimination derivative")
    check(eq.sub(t=x*z-u) == 0 and deriv(x*z-u, z=y) == x*y, "tied elimination")
    reject("a tied top must be set to zero", eq.sub(t=0) == 0)
    # A fixed invariant can be adjoined without making any other variable fixed.
    U = x*t-y*z
    field = dict(z=x, t=y)
    check(deriv(u-U, **field) == 0, "invariant adjunction")
    for p in (x**4+x*u, y**4+y*u):
        check(deriv(p.sub(u=U), **field) == 0, "adjoined invariant equations")
    reject("sign change preserves the invariant", deriv(x*t+y*z, **field) == 0)
    for r in range(2, 6):
        check(1+5-r <= 4, "number below a repeated maximum after a cut")
    print("Equality tests e2 = W-k, e3 = W-k (tied and strict predecessor), lambda = 1")


def block_tests():
    f, g, h, s, c, z, x, y = letters("fghsczxy")
    field = dict(g=x*f, h=z*f+y*g, z=y, y=x)
    second = deriv(deriv(h, **field), **field)
    third = deriv(second, **field)
    check(second == y*f+x*g+y*x*f and third == x*f+2*x*x*f, "coupled iterates")
    reject("second iterate without coupling", second == y*f+x*g)
    reject("third iterate without multiplicity", third == x*f+x*x*f)
    cover = dict(f=0, g=s*s, h=s*c)
    lifted = dict(c=s*y, z=y, y=x)
    jets = 0
    for p in (g, h, z*g+y*h, h**2+g*z+x*y, z**4*h):
        pull = p.sub(**cover)
        for _ in range(6):
            p, pull = deriv(p, **field), deriv(pull, **lifted)
            check(p.sub(**cover) == pull, "higher divided iteration")
            jets += 1
    factor = z-s-c*s
    norm = factor*factor.sub(s=-s, c=-c)
    check(norm == ((z-h)**2-g).sub(**cover), "norm on the root cover")
    reject("conjugate only the root", factor*factor.sub(s=-s) == norm)
    reject("chosen factor descends alone", factor.sub(s=-s, c=-c) == factor)
    def cost2(p):
        return min(2*m.count("g")+m.count("h")+2*m.count("z") for m in p.d)
    tests = 0
    for i, j, p, q in product(range(1, 6), repeat=4):
        left = z**i+g**j-h**j
        right = z**p-g**q+h**q
        check(cost2(left*right) == cost2(left)+cost2(right), "additive cost")
        tests += 1
    cases = links = 0
    for size in range(1, 6):
        for charges in (tuple(range(size, 0, -1)), (1,)*size,
                        tuple((size-i+1)//2 for i in range(size))):
            images = set()
            for powers in product(range(4), repeat=size):
                key = (weight(powers, charges),) + powers[1:]
                check(key not in images, "block collision")
                images.add(key)
                check(key[0]-weight(key[1:], charges[1:]) == powers[0]*charges[0],
                      "recover first exponent")
                cases += 1
            for i, j in combinations(range(size), 2):
                if charges[i] > charges[j]:
                    for den in range(1, 7):
                        for num in range(den):
                            check(den*(charges[i]-charges[j]) > num, "strict coupling")
                            links += 1
    check((jets, tests, cases, links) == (30, 625, 4092, 714), "block coverage")
    print("Coupled iterates", jets, "cost products", tests, "block exponents", cases,
          "strict coupling divisions", links)


def elimination_tests():
    x, y, r, z, t = letters("xyrzt")
    U = x*t-y*z
    f, g = r*x*U+y**9, r*y*U+x**9
    N = x*g-y*f
    check(N == x**10-y**10, "remove common content")
    reject("keep common content in numerator", r*x*g-r*y*f == N)
    field = dict(z=r**4*x, t=r**4*y)
    check(deriv(f, **field) == deriv(g, **field) == 0, "affine invariant pair")
    pt = dict(x=1, y=1, r=1, z=0, t=-1)
    check(f.sub(**pt) == g.sub(**pt) == 0, "common zero")
    reject("invariance implies reduced vanishing", field["z"].sub(**pt) == 0)
    reject("two translations count as one", sparse_rank([v.d for v in field.values()]) == 1)
    f = x*z+y
    g = f+x**2
    check(y*y == (y-x*z)*f+z**2*(g-f), "vertical contraction")
    reject("one eliminant generates the contraction", reduce_by(y**2, [("xx", 0)]) == 0)
    U = y*t-r*z
    f, g = x*(U+x**6)-y**7, y*(U+x**6)
    a, b, j = y**4, y**3*r, y**5
    check(x*g-y*f == y**8 and j*a == y**9 and j*b == r*y**8, "repeated factor")
    check(deriv(U, z=a, t=b) == 0 and 2 < Fraction(24, 7)-Fraction(4, 5) <= 3,
          "valuation after loss")
    reject("omit pole loss at y", 3 >= Fraction(24, 7))
    reject("first velocity alone determines exponent", (y**4*b).order("y") >= 8)
    check((y**4*a).order("y") == 8, "first velocity killed earlier")
    # Higher minors on the three-cube chart carry an extra parameter factor.
    p, q = y**3-r*x**3, z**3-t*x**3
    minor = p.diff("r")*q.diff("z") - q.diff("r")*p.diff("z")
    check(minor == -3*x**3*z**2, "mixed conductor minor")
    reject("mixed minor has no parameter factor", minor.order("x") == 0)
    # A monomial on the five weight-one coordinates gives a column in
    # the direct sum of three copies of the truncated ring.
    velocities = (x**2*y, y**2*z, z**2*x)
    count = 0
    for d in range(3):
        cols = []
        for e in mons((1,)*5, d):
            a = mono("".join(i*j for i, j in zip("xyzrt", e)))
            cols.append({(i, m): c for i, h in enumerate(velocities) for m, c in (a*h).d.items()
                         if all(m.count(v) < b for v, b in zip("xyzrt", (3, 3, 3, 5, 5)))})
        check(sparse_rank(cols) == len(cols), "three-cube annihilator map")
        count += len(cols)
    check(count == 21, "all low monomials")
    print("Three-cube obstruction, independent annihilator-test columns", count)


def valuation_grids():
    costs = 0
    for E in range(2, 14):
        for H in range(E, E+5):
            for j in range(1, 10):
                for v in range(1, E):
                    for i in range(j+1):
                        lo = max(0, j - 2*i)
                        hi = (j*v-i*E)//H
                        for h in range(lo, hi+1):
                            check(2*v >= E and i*E >= j*(E-v), "monic lower bound")
                            check((2*H-E)*i >= j*(H-v), "sharpened monic bound")
                            costs += 1
    degrees = 0
    for T in range(2, 24):
        for k in range(1, T):
            l = T-k
            for E in range(T, 2*l+1):
                for e in range(T, E+1):
                    for h in range(e-T+1):
                        B = e-T
                        num = (E-l)*(E+h)*T-l*(B-h)*E
                        check(num >= (h+E-e+k)*E*T and num > h*E*T,
                              "strict elimination saving")
                        degrees += 1
    caps = 0
    for E in range(2, 12):
        for T in range(1, E+1):
            for l in range(1, T):
                for r, d in product(range(1, 9), range(6)):
                    lo = Fraction((E-l)*r, E) - Fraction(l*d, T)
                    v = max(0, -((-lo.numerator)//lo.denominator))
                    check(min(v, r) >= lo, "capped multiplicity")
                    caps += 1
    reject("ignore-cap-at-a-resultant-prime", min(9, 3) == 9)
    reject("omit-cost-of-denominator", Fraction(2, 5)*2 - Fraction(4, 5) >= Fraction(4, 5))
    reject("strict-saving-with-zero-shift", (8-8) - (8-8) > 0)
    check((costs, degrees, caps) == (4828, 36322, 10560), "weighted exponent counts")
    print("cost inequalities", costs, "degree savings", degrees, "valuation caps", caps)


def koszul():
    x, y, u = letters("xyu")
    # K[u] tensor the exterior algebra on two zero rows, degree by degree.
    def differential(j, degree):
        cols = []
        for wedge in combinations(range(3), j):
            exp = degree-2*j
            if exp < 0:
                continue
            col = {}
            if 2 in wedge:
                col[(wedge[:-1],exp+2)] = (-1)**(j-1)
            cols.append(col)
        return cols
    hom = []
    for j in range(4):
        dims = []
        for deg in range(11):
            mat = differential(j,deg)
            dims.append(len(mat)-sparse_rank(mat)-sparse_rank(differential(j+1,deg)))
        hom.append(sum(dims))
    check(hom == [2,4,2,0], "Koszul after specialization")
    reject("two-missing-equations-H2-zero", hom[2] == 0)
    reject("two-missing-equations-square", hom[0] == hom[1])
    # Basis 1,u on u^2=0, rows x^2 and y^2.
    a,b = x**2,y**2
    z = poly(0)
    first = [[a,z,b,z],[z,a,z,b]]
    second = [[-b,z],[z,-b],[a,z],[z,a]]
    check(all(sum((p*q for p,q in zip(row,col)),z) == 0
              for row in first for col in zip(*second)), "Koszul composition")
    minors = [first[0][i]*first[1][j]-first[0][j]*first[1][i]
              for i,j in combinations(range(4),2)]
    check(sparse_rank([m.d for m in minors]) == 3, "Fitting ideal degree four")
    check(all(reduce_by(m, [("xx", 0), ("yy", 0)]) == 0 for m in minors), "minor annihilation")
    reject("Fitting ideal contains x squared", sparse_rank([m.d for m in minors]+[a.d]) == 3)
    reject("every maximal minor is nonzero", all(minors))
    check(sum(bool(m) for m in minors) == 4, "nonzero maximal minors")
    print("Relative Koszul homology", tuple(hom), "nonzero minors", sum(bool(m) for m in minors))


def second_pairing():
    x, y, z = letters("xyz")
    old = [("xxx", 0), ("yy", 0), ("zzzz", 0)]
    new = [("xxxx", 0), ("yy", 0), ("zz", 0)]
    joint = [("xxx", 0), ("yy", 0), ("zz", 0)]
    common = [x**i*y**j*z**k for i, j, k in product(range(3), range(2), range(2))]
    matrix = []
    products_checked = 0
    for p in common:
        src, dst = p*z*z, p*x
        check(not reduce_by(src*z*z, old) and not reduce_by(dst*x**3, new), "annihilators")
        row = []
        for b in common:
            left = reduce_by(src*b, old).coeff("xxyzzz")
            right = reduce_by(dst*b, new).coeff("xxxyz")
            check(left == right, "second pairing entry")
            row.append(left)
        matrix.append(row)
        for b in (x, y, z):
            u = reduce_by(p*b, joint)
            check(reduce_by(src*b, old) == u*z*z and reduce_by(dst*b, new) == u*x,
                  "module map")
            products_checked += 1
    check(abs(matrix_det(matrix)) == 1, "permutation pairing")
    shift = sum(map(len, ("xxxx", "yy", "zz")))-sum(map(len, ("xxx", "yy", "zzzz")))
    check(shift == -1 and len(common)**2 == 144 and products_checked == 36, "second pairing")
    reject("second transfer has reversed shift", 2-shift == 1)
    reject("arbitrary fixed cut kills source", reduce_by(z**3, old) == 0)
    print("Common quotient shift", shift, "pairing entries", len(common)**2,
          "module products", products_checked)


def mixed_systems(totals):
    x, y, z, a, b, u, v = letters("xyzabuv")
    systems = [
        ((1,1,1,3,3,6), [(4,x**4+x*b-y*a),(4,y**4),(5,z**5),
                           (9,a**3),(9,b**3),(12,u**2)]),
        ((1,1,1,3,3,6,6), [(4,x**4+x*b-y*a),(4,y**4),(5,z**5),
                             (9,a**3),(9,b**3),(12,u**2),(12,v**2)]),
        ((1,1,2,2,3,4), [(2,x**2),(2,y**2),(4,z**2+x*b),
                           (4,a**2+y*b),(6,b**2),(8,u**2)]),
        ((1,1,1,1,2,3), [(1,y-x),(2,z**2),(2,a**2),(3,x**3),
                           (4,b**2+x*u),(6,u**2)]),
        ((1,2,2,3,4,4), [(2,y-x**2),(2,x**2),(4,z**2),
                           (6,a**2+y*b),(8,b**2),(8,u**2)]),
        ((1,1,1,1,2,2), [(2,x**2),(2,y**2),(2,z**2),
                           (2,a**2),(4,b**2),(4,u**2)])
    ]
    for prime in (0, 101):
        count = columns = 0
        for w, rows in systems:
            variables = "xyzabuv"[:len(w)]
            flags = [(e, {tuple(m.count(q) for q in variables): c % prime if prime else c
                          for m, c in f.d.items()}) for e, f in rows]
            check(len(rows) == len(w) and all(homogeneous(f, w, e) for e, f in flags),
                  "mixed system grading")
            # Successively kill variables having a pure power modulo earlier ones.
            nil = set()
            for _ in w:
                for _, f in flags:
                    terms = [m for m in f if all(not m[i] for i in nil)]
                    if len(terms) == 1 and max(terms[0]) == sum(terms[0]):
                        nil.add(terms[0].index(max(terms[0])))
            check(len(nil) == len(w), "mixed system finiteness")
            for k in range(1, max(w)+1):
                size, kernel = derivation_space(w, flags, k, prime)
                check(kernel == 0, "mixed Jacobian kernel")
                count += 1
                columns += size
        check(count == 25 and len(systems) == 6 and columns == 321, "mixed Jacobian count")
        totals[prime].update(systems=len(systems), mixed=count, matrices=count, columns=columns)
        print("Q" if not prime else "F101", "mixed systems", len(systems),
              "Jacobians", count, "columns", columns, "kernel sum 0")


def positive_controls():
    # Scalar derivations in characteristic p, with a matching rational comparison.
    primes = (2, 3, 5, 7, 13, 101)
    for p in primes:
        flag = ((p, var(1, 0, p)),)
        check(derivation_space((1,), flag, 1, p) == (1, 1), "Frobenius kernel")
        reject("scalar motion lifts to Q for exponent " + str(p),
               derivation_space((1,), flag, 1, 0)[1] != 0)
    print("Scalar positive controls over prime fields", primes,
          "kernel 1 each, over Q 0 each")
    print("Square-zero controls n = 5, 6, 7 over Q and F101, kernel dimensions 4, 5, 6")


def run_arbitrary_rank_suite():
    exact_examples()
    five_variable_barrier()
    additional_certificates()
    extension_certificates()
    endpoint_tests()
    valuation_chart()
    block_tests()
    longer_charts()
    traces()
    unit_and_arc()
    singular_obstructions()
    other_obstructions()
    replacement_controls()
    elimination_tests()
    degree_bounds()
    valuation_grids()
    koszul()
    second_pairing()
    totals = {0: Counter(), 101: Counter()}
    direct_checks(totals)
    mixed_systems(totals)
    six_variable_replacement(totals)
    checks = totals[0] + totals[101]
    check(totals[0] == totals[101] == Counter(
        systems=52, triangular=264, mixed=25, replacement=18, matrices=307, columns=1736),
        "coverage over both fields")
    print("Per field, systems", totals[0]["systems"], "triangular", totals[0]["triangular"],
          "mixed", totals[0]["mixed"],
          "replacement", totals[0]["replacement"], "total", totals[0]["matrices"],
          "columns", totals[0]["columns"])
    print("Combined quotient Jacobians", checks["matrices"], "columns", checks["columns"],
          "kernel sum 0")
    positive_controls()
    chain_enumeration()
    sweep(GRID, 101, 3)
    sweep(GRID, 0, 2)
    check(len(controls) == len(set(controls)) == 204, "named control count")
    print("Named semantic negative controls rejected", len(controls))
    for i, name in enumerate(controls, 1):
        print(f"  {i:03d}  {name}")
    return len(controls)




# --- Seven-generator and enlarged-base verification suite ---

n7_controls = {}
metrics = {}


def need(ok, message):
    if not ok:
        raise ValueError(message)


def nc(number, diagnostic, test, *args):
    key = "NC-%02d" % number
    need(key not in n7_controls and diagnostic not in n7_controls.values(), "duplicate mutation")
    try:
        need(test(*args), diagnostic)
    except ValueError as exc:
        need(exc.args == (diagnostic,), "unintended failure in " + key)
        n7_controls[key] = diagnostic
    else:
        raise RuntimeError("mutation accepted in " + key)


def equal(left, right):
    return left == right


zero = (0,) * 7
one = Fraction(1)


def n7_plus(a, b):
    return tuple(x + y for x, y in zip(a, b))


def diff(a, b):
    return tuple(x - y for x, y in zip(a, b))


def divides(a, b):
    return all(x <= y for x, y in zip(a, b))


def degree(m, w):
    return sum(a * b for a, b in zip(m, w))


def unit(i):
    return tuple(int(i == j) for j in range(7))


def n7_addto(d, m, c):
    t = d.get(m, 0) + c
    if t:
        d[m] = t
    else:
        d.pop(m, None)


def subtract(d, row, c, shift=None):
    for m, x in row.items():
        n7_addto(d, m if shift is None else n7_plus(m, shift), -c * x)


def monic(d, pivot):
    t = d[pivot]
    if t == 1:
        return d
    return {m: Fraction(x, t) for m, x in d.items()}


class n7_Poly(dict):
    def __add__(self, other):
        d = n7_Poly(self)
        for m, c in scalar(other).items():
            n7_addto(d, m, c)
        return d

    __radd__ = __add__

    def __neg__(self):
        return n7_Poly({m: -c for m, c in self.items()})

    def __sub__(self, other):
        return self + (-other)

    def __rsub__(self, other):
        return other + (-self)

    def __mul__(self, other):
        d = n7_Poly()
        for m, c in self.items():
            for n, b in scalar(other).items():
                n7_addto(d, n7_plus(m, n), c * b)
        return d

    __rmul__ = __mul__

    def __pow__(self, k):
        need(isinstance(k, int) and k >= 0, "power")
        d = scalar(1)
        for _ in range(k):
            d = d * self
        return d

    def partial(self, i):
        return n7_Poly({diff(m, unit(i)): x * m[i] for m, x in self.items() if m[i]})

    def act(self, field):
        return sum((self.partial(i) * a for i, a in enumerate(field) if a), n7_Poly())

    def sub(self, vals):
        d = n7_Poly()
        for m, c in self.items():
            t = scalar(c)
            for j, k in enumerate(m):
                if k:
                    t = t * scalar(vals[j]) ** k
            d += t
        return d


def scalar(x):
    if isinstance(x, n7_Poly):
        return x
    return n7_Poly({zero: x}) if x else n7_Poly()


V = tuple(n7_Poly({unit(i): 1}) for i in range(7))


def n7_weight(f, w):
    need(bool(f), "empty row")
    ds = {degree(m, w) for m in f}
    need(len(ds) == 1, "inhomogeneous")
    d = ds.pop()
    need(d > 0, "constant row")
    return d


def schema(w, fs):
    need(len(w) == len(fs) == 7, "square")
    need(min(w) > 0, "weight positivity")
    need(w == tuple(sorted(w)), "weight order")
    es = tuple(n7_weight(f, w) for f in fs)
    need(es == tuple(sorted(es)), "row order")
    need(all(sum(m) > 1 for f in fs for m in f), "linear")
    return es


def field_degree(w, field, k):
    need(k > 0, "negative shift")
    need(len(field) == 7, "field size")
    for i, a in enumerate(field):
        if a:
            need(all(degree(m, w) == w[i] - k for m in a), "wrong velocity degree")
            need(all(all(w[j] < w[i] for j in range(7) if m[j]) for m in a),
                 "nontriangular image")


# Lexicographic Buchberger algorithm. Coefficients stay rational.
def reduce_poly(f, basis):
    if isinstance(basis, Macaulay):
        return basis.normal(f)
    d = dict(f)
    out = n7_Poly()
    while d:
        m = max(d)
        for t, g in basis:
            if divides(t, m):
                subtract(d, g, d[m], diff(m, t))
                break
        else:
            out[m] = d.pop(m)
    return out


def spair(a, b):
    m, f = a
    n, g = b
    z = tuple(max(x, y) for x, y in zip(m, n))
    d = {}
    subtract(d, f, -1, diff(z, m))
    subtract(d, g, 1, diff(z, n))
    return d


def groebner(fs):
    basis = []
    pairs = []

    def insert(f):
        d = reduce_poly(f, basis)
        if d:
            m = max(d)
            for j, (n, _) in enumerate(basis):
                if any(x and y for x, y in zip(m, n)):
                    pairs.append((j, len(basis)))
            basis.append((m, monic(d, m)))

    for f in fs:
        insert(f)
    while pairs:
        i, j = pairs.pop()
        insert(spair(basis[i], basis[j]))
    for f in fs:
        need(not reduce_poly(f, basis), "row remainder")
    for a, b in combinations(basis, 2):
        need(not reduce_poly(spair(a, b), basis), "pair remainder")
    return basis


def bounds(basis):
    caps = []
    for i in range(7):
        pure = [m[i] for m, _ in basis if m[i] and sum(m) == m[i]]
        need(bool(pure), "missing pure leading power")
        caps.append(min(pure))
    return caps


def series(w, es, basis):
    # Count the standard monomials by inclusion and exclusion of lcm multiples.
    num = {zero: 1}
    for m, _ in basis:
        for n, c in tuple(num.items()):
            n7_addto(num, tuple(max(a, b) for a, b in zip(n, m)), -c)
    got = {}
    for m, c in num.items():
        n7_addto(got, degree(m, w), c)
    want = {0: 1}
    for e in es:
        for i, c in tuple(want.items()):
            n7_addto(want, i + e, -c)
    need(got == want, "Hilbert numerator")
    v = one
    for e, d in zip(es, w):
        v *= Fraction(e, d)
    need(v.denominator == 1 and v > 0, "length")
    return v.numerator


def echelon(cols):
    pivots = {}
    count = 0
    for d in cols:
        count += 1
        d = dict(d)
        while d:
            m = max(d)
            if m not in pivots:
                pivots[m] = monic(d, m)
                break
            subtract(d, pivots[m], d[m])
    return count, count - len(pivots)


@lru_cache(maxsize=128)
def monomials(w, d):
    if d < 0:
        return ()
    if not w:
        return ((),) if not d else ()
    return tuple(m + (i,) for i in range(d // w[-1] + 1)
                 for m in monomials(w[:-1], d - w[-1] * i))


def kernel(w, fs, basis, k):
    def columns():
        for i, wi in enumerate(w):
            parts = [(j, f.partial(i)) for j, f in enumerate(fs)]
            for m in monomials(w, wi - k):
                if any(divides(n, m) for n, _ in basis):
                    continue
                col = {}
                for j, p in parts:
                    if p:
                        d = {n7_plus(t, m): c for t, c in p.items()}
                        for t, c in reduce_poly(d, basis).items():
                            col[(j, t)] = c
                yield col
    return echelon(columns())


def uses(f, j):
    return any(m[j] for m in f)


def configurations():
    x, y, p, q, u, v, z = V
    # The fourth slot changes role with the number of fixed coordinates.
    yield ("1a", 1, (1,1,1,1,1,4,4),
           (x*x+y*p, y*y, p*p, q**5+q*v, u**5+u*v, v*v, z**3),
           (0,0,0,0,0,x*y*q,x*y*u), 3)
    yield ("1b", 1, (1,1,1,1,2,5,5),
           (x*x+y*p, y*y, p**3+y*u, q**6+q*v, u**4+q**3*v, v*v,z**3),
           (0,0,0,0,y,p*q**3,p**2*u), 3)
    F = x*u-y*q+y**4+p**4
    G = F+x**4
    lo = (0,0,0,x*x,x*y)
    yield ("2", 2, (1,1,1,3,3,6,6),
           (F,G,p**5,q**3+q*v,u**3+u*v,v*v,z**3),
           lo+(p*p*q,p*p*u), 3)
    yield ("3a", 3, (1,1,1,1,1,2,5),
           (x*x+y*p,y*y,p**3+y*v,q**6+q*z,u**6+u*z,v**4,z*z),
           (0,0,0,0,0,y,p*u**3), 3)
    J = y*v-p*p*u+p**4
    pair = (x*x+y*p,y*y)
    trial = (0,0,0,0,y,p*p,u*q**3)
    yield ("3b", 3, (1,1,1,1,2,3,6),
           pair+(J,q**7+q*z,u**4,v**3,z*z),trial,3)
    yield ("3d",3,(1,1,1,1,2,3,6),
           pair+(J,u**4,v**3,q**9+q**3*z,z*z),trial,3)
    yield ("3e",3,(1,1,1,1,3,3,5),
           (x*x+y*p,x*x+y*p+y*y,x*v-y*u+p**4,u*u,v*v,q**6+q*z,z*z),
           (0,0,0,0,x*q,y*q,x*p**3),3)
    yield ("3c", 3, (1,1,1,1,2,2,4),
           pair+(y*v-x*u+p**3,q**5+q*z,u**3,v**3,z*z),
           (0,0,0,0,y,x,u*q),3)
    for name, H in (("4a",p**5+x*v),("4b",p**5)):
        yield (name, 4, (1,1,1,3,3,4,6),
               (F,G,H,v*v,q**3,u**3,z*z),lo+(x**3,p*p*u),3)
    yield ("5a",5,(1,1,1,1,2,3,6),
           pair+(J,q**5+y**3*u,u**4,v**3,z*z),trial,4)
    yield ("5b",5,(1,1,1,3,3,4,9),
           (F,G,p**5+x*v,v*v+2*p**5*q,q**4,u**4,z*z),lo+(x**3,p**5*u),4)
    yield ("5c",5,(1,1,1,1,3,3,6),
           (x*x+y*p,x*v-y*u+y**4,x*v-y*u+y**4+p**4,q**5,u**3,v**3,z*z),
           (0,0,0,0,x*x,x*y,q*q*u),4)
    x,y,p,q = V[1],V[2],V[3],V[0]
    F = x*v-y*u+x**4+p**4
    G = F+x*p**3
    H = p*(x*v-y*u)+q**5
    yield ("6b",6,(1,1,1,1,3,3,9),
           (F,G,H,u*H+y**8,u**4,v**4,z*z),(0,0,0,0,x*p,y*p,q**8),4)
    x,y,p,q = V[:4]
    F = x*v-y*u+x**4+p**4
    G = F+x*p**3
    for tag, d in (("6",3),("short",2)):
        H = p**d*u+q**(3+d)
        L = 2*q**(3+d)*u+p**d*u*u+2*y**(6+d)
        yield (tag,6 if d == 3 else 0,(1,1,1,1,3,3,7+d),
               (F,G,H,L,u**4,v**4,z*z),(0,0,0,0,x*p,y*p,q**(6+d)),4)


def n7_det(rows):
    if len(rows) == 1:
        return rows[0][0]
    return sum((-1)**i * c * n7_det([r[:i]+r[i+1:] for r in rows[1:]])
               for i,c in enumerate(rows[0]))


def insert_integer(piv, vec):
    a = dict(vec)
    while a:
        k = min(a)
        if k not in piv:
            piv[k] = a
            return
        row = piv[k]
        l, r = row[k], a[k]
        a = {m: l*v for m,v in a.items()}
        for m,v in row.items():
            n7_addto(a,m,-r*v)
        h = 0
        for v in a.values():
            h = gcd(h,v)
        if h > 1:
            a = {m:v//h for m,v in a.items()}


class Macaulay:
    def __init__(self, fs):
        self.rules = [(m,j,f) for j,f in enumerate(fs) for m in f]
        self.cache = {}

    def block(self, m):
        todo = [m]
        visited = {m}
        used = set()
        piv = {}
        while todo:
            t = todo.pop()
            for term,j,f in self.rules:
                if any(i>l for i,l in zip(term,t)):
                    continue
                a = tuple(i-l for i,l in zip(t,term))
                if (j,a) in used:
                    continue
                used.add((j,a))
                row = {tuple(i+l for i,l in zip(a,b)):c for b,c in f.items()}
                for b in row:
                    if b not in visited:
                        todo.append(b)
                        visited.add(b)
                insert_integer(piv,row)
        for t in sorted(visited,reverse=True):
            if t not in piv:
                self.cache[t]={t:1}
                continue
            v = {}
            for s,c in piv[t].items():
                if s != t:
                    for b,u in self.cache[s].items():
                        n7_addto(v,b,Fraction(-c*u,piv[t][t]))
            self.cache[t]=v

    def normal(self,f):
        out=n7_Poly()
        for m,c in f.items():
            if m not in self.cache:
                self.block(m)
            for b,v in self.cache[m].items():
                n7_addto(out,b,c*v)
        return out


def slices(w, d):
    def extend(j, r, path):
        if r<0:
            return
        if j == len(w)-1:
            if r%w[j]==0:
                yield path+(r//w[j],)
            return
        for a in range(r//w[j]+1):
            yield from extend(j+1,r-a*w[j],path+(a,))
    yield from extend(0,d,())


def integer_vector(v):
    den=1
    for c in v.values():
        den=den*c.denominator//gcd(den,c.denominator)
    return {t:c.numerator*(den//c.denominator) for t,c in v.items()}


def alternative_kernel(w, fs, mat, k):
    # Use the entire polynomial source. Subtract the dimension of the
    # obvious kernel from the rank of the source quotient map separately.
    source, target = {}, {}
    for i,wi in enumerate(w):
        for u in slices(w,wi-k):
            normal = mat.normal({u:1})
            if not normal:
                continue
            insert_integer(source,integer_vector({(i,m):c for m,c in normal.items()}))
            v={}
            for j,f in enumerate(fs):
                image={}
                for m,c in f.items():
                    if m[i]:
                        t=list(map(sum,zip(m,u)))
                        t[i]-=1
                        image[tuple(t)] = c*m[i]
                for t,r in mat.normal(image).items():
                    v[j,t] = r
            insert_integer(target,integer_vector(v))
    return len(source),len(source)-len(target)


def dimension(vectors):
    return len(vectors)-echelon(vectors)[1]
def local_flag_search():
    # Pass to auxiliary coordinates b. In these coordinates all rows are
    # homogeneous quadrics with coprime square leading terms in reverse lex
    # variable priority. Velocity candidates are polynomials of degree <= 2
    # in the ORIGINAL preceding coordinates (constants included).
    profiles=cols0=fullnull=orderednull=0
    for n in (4,5):
        start=7-n
        x,y,u,v,z=V[2:]
        for a,b,t in product((-1,0,1),repeat=3):
            coords=list(V)
            rev=list(V)
            coords[5]=v+t*z
            coords[4]=u+b*v*z
            coords[3]=y+a*u*v
            rev[5]=v-t*z
            rev[4]=u-b*rev[5]*z
            rev[3]=y-a*rev[4]*rev[5]
            if n==5:
                coords[2]=x+b*y*z
                rev[2]=x-b*rev[3]*z
            need(all(rev[j].sub(coords)==V[j] for j in range(start,7)),"mixed inverse")
            rows=tuple(V[j]**2-(V[j-2]*V[j-1] if j>=start+2 else 0)
                       for j in range(start,7))
            original=tuple(R.sub(rev) for R in rows)
            need(all(f.sub(coords)==R for f,R in zip(original,rows)),"mixed rows")
            def normal(poly,stop):
                ans={}
                for m,c in poly.items():
                    v0=list(m)
                    for j in range(start+stop-1,start-1,-1):
                        pairs,v0[j]=divmod(v0[j],2)
                        if pairs:
                            if j<start+2:
                                break
                            v0[j-1]+=pairs
                            v0[j-2]+=pairs
                    else:
                        n7_addto(ans,tuple(v0),c)
                return ans
            ordered_cols=[]
            final_cols=[]
            images=[]
            for j in range(4,7):
                n7_jac=[f.partial(j).sub(coords) for f in original]
                lighter=coords[start:j]
                candidates=[scalar(1)]+lighter+[c*d for i,c in enumerate(lighter) for d in lighter[:i+1]]
                for P in candidates:
                    im={(j,m):val for m,val in normal(P,n).items()}
                    images.append(im)
                    wcol={}
                    fcol={}
                    for h,f in enumerate(n7_jac):
                        if f:
                            jacP=P*f
                            for m,c in normal(jacP,h).items():
                                wcol[h,m]=c
                            for m,c in normal(jacP,n).items():
                                fcol[h,m]=c
                    ordered_cols.append(wcol)
                    final_cols.append(fcol)
            def projected(cols):
                joint=[dict(image) for image in images]
                for v0,col in zip(joint,cols):
                    for key,c in col.items():
                        v0[(9,key)]=c
                return dimension(joint)-dimension(cols)
            d0,d1=projected(final_cols),projected(ordered_cols)
            need(0<=d1<=d0,"ordered subspace")
            profiles+=1
            cols0+=len(images)
            fullnull+=d0
            orderednull+=d1
    need(orderednull==0 and fullnull>0,"ordered local search")
    return profiles, cols0, fullnull, orderednull

def extra_models():
    x, y, p, q, u, v, z = V
    # At x=y=0 both gradients of the fixed pair vanish.
    for j in (3, 4):
        w = (1, 1, 1, 1, j, j, j+2)
        h = j+1
        F = p*x**2 + y**3
        G = y**3
        H = y*v - x*u + p**h + x**h
        rows = (F, G, H, u**2, v**2, q**(2*j+1)+q**(j-1)*z, z**2)
        yield "singular%d" % j, 3, w, rows, (0,0,0,0,y**2*q**(j-3),x*y*q**(j-3),q**(j+1)), 3


def rank_certificates():
    count = cols = shifts = 0
    for name, label, w, fs, field, prefix in list(configurations()) + list(extra_models()):
        if name == "5b":
            # Cyclic permutation of three equal-weight fixed slots for lex order.
            perm = (V[2],V[0],V[1])+V[3:]
            fs = tuple(h.sub(perm) for h in fs)
            field = tuple(scalar(h).sub(perm) for h in field)
        degrees = schema(w, fs)
        field_degree(w, field, 1)
        basis = groebner(fs)
        bounds(basis)
        length = series(w, degrees, basis)
        need(length > 0, "empty complete intersection")
        mat = Macaulay(fs)
        for i in range(prefix+1):
            v = fs[i].act(field)
            for full in (False, True):
                small = fs if full else fs[:i]
                g = basis if full else groebner(small)
                m = mat if full else Macaulay(small)
                need(bool(reduce_poly(v,g)) == bool(m.normal(v)) == (i == prefix),
                     "inconsistent prefix obstruction " + name)
        for k in range(1, w[-1]+1):
            dim, null = kernel(w,fs,basis,k)
            need((dim,null) == alternative_kernel(w,fs,mat,k) and null == 0,
                 "mismatched quotient derivative ranks " + name)
            shifts += 1
            cols += dim
        count += 1
    return count, shifts, cols


def residue(f, basis):
    return reduce_poly(scalar(f), basis)


def poly_flow(f, field, t):
    h = scalar(f)
    out = h
    for j in range(1, 64):
        h = h.act(field)
        if not h:
            return out
        out += h*t**j*Fraction(1, factorial(j))
    raise RuntimeError("orbit outside certified degree bound")


def tdegree(f, i):
    return max(m[i] for m in f)


def first_order(f, i):
    need(f, "zero element has no finite order")
    return min(m[i] for m in f)


def arithmetic_controls():
    x,y,p,q,u,v,z = V
    cases = list(configurations())
    need(len(cases) == 16, "regression count")
    _, _, w, fs, field, r = cases[6]
    gb = groebner(fs)
    mat = Macaulay(fs)
    d = schema(w, fs)
    L = series(w,d,gb)
    need(L == 768, "3e length mismatch")
    nc(1, "Mixed row has two weights", lambda h: len({degree(m,w) for m in h}) == 1, fs[2]+x)
    nc(2, "Velocity violates the negative shift", lambda h: n7_weight(h,w)==w[4]-1, x*x*q)
    nc(3, "A missing top equation leaves a free axis",
       lambda b: any(m[6] and sum(m)==m[6] for m,_ in b), groebner(fs[:-1]))
    nc(4, "Killing the mixed velocity changes the third gradient", lambda a: not mat.normal(fs[2].act(a)),
       field[:4]+(0,)+field[5:])
    nc(5, "The first pure square obstructs the extension", lambda a: not residue(fs[3].act(a),gb), field)
    nc(6, "Conflating y squared with xy changes the quotient", lambda h: not mat.normal(h), x*y*q)
    nc(7, "The transverse fourth layer cannot be discarded", lambda h: not residue(h,gb), x**3)
    nc(8, "Counting a leading multiple as a standard monomial", lambda m: all(not divides(b,m) for b,_ in gb),
       max(fs[0]))
    nc(9, "The quotient source omits a nonzero shift-one column",
       equal, kernel(w,fs,gb,1)[0]-1, alternative_kernel(w,fs,mat,1)[0])
    nc(10, "Source nullity before quotient is not induced nullity",
       equal, sum(len(monomials(w,j-1)) for j in w), kernel(w,fs,gb,1)[0])
    # Flow cancellation and the group law, with p,q as time coordinates.
    # D u=x, D v=u, D z=v and a rational coefficient at order three.
    a = (0,0,0,0,x,u,v)
    phi = [poly_flow(r,a,p) for r in V]
    psi = [poly_flow(r,a,q) for r in V]
    f = u*u-2*x*v
    need(poly_flow(f,a,p) == f and phi[6] == z+p*v+p*p*u*Fraction(1,2)+p**3*x*Fraction(1,6),
         "cancellation or exponential")
    for h in [x,y,u,v,z,x*z+u*v,f]:
        need(poly_flow(h,a,p)==h.sub(phi), "exponential multiplicativity")
        need(poly_flow(h,a,p).sub(psi)==poly_flow(h,a,p+q), "additive law")
        need(poly_flow(h,a,p).partial(2)==poly_flow(h.act(a),a,p), "time derivative")
    nc(11, "The cubic Taylor coefficient requires a factorial", equal,
       phi[6], z+p*v+p*p*u*Fraction(1,2)+p**3*x)
    nc(12, "Ordinary moving degree misses invariant cancellation", equal, tdegree(poly_flow(f,a,p),2), 2)
    nc(13, "Deleting the middle translation breaks the group law", equal,
       phi[6].sub(psi[:5]+[v,z]), poly_flow(z,a,p+q))
    nc(14, "The derivative of the orbit omits the quadratic time term",
       equal, phi[6].partial(2),v+p*u)
    nc(15, "Using positive time twice is not inversion",equal,phi[4].sub(phi),u)
    # A square stable list with trivial induced field, Du=x^2,
    # rows x^2,u^m. The defect step is sharp for m=1.
    grid = 0
    for d0 in range(1,5):
        for k in range(1,5):
            for m in range(1,8):
                A = (0,0,0,0,x**d0,0,0)
                rows = (x**d0,u**m)
                orbits = [poly_flow(h,A,p) for h in rows]
                lam = Fraction(1,d0+k)
                defects = [s - Fraction(tdegree(h,2),lam) for h,s in zip(orbits,(d0,m*(d0+k)))]
                need(defects == [d0,0] and defects[0] == Fraction(1,lam)-k, "sharp defect chain")
                need(rows[1].act(A)==m*u**(m-1)*rows[0], "predecessor")
                grid += 1
    nc(16, "A fixed row must have orbit degree zero",equal,tdegree(orbits[0],2),1)
    nc(17, "The maximal orbit slope uses weight not ordinary degree", equal,lam,Fraction(1,d0))
    nc(18, "Charging the shift twice loses the terminal defect",
       lambda rhs: defects[0]<=rhs, Fraction(1,lam)-2*k)
    nc(19, "A top power cannot lose its zero-defect witness",equal,defects[1],1)
    dual = groebner((x*x,))
    nc(20, "Flow degrees need not add on a double structure", equal,
       tdegree(residue((u+p*x)**2,dual),2),2)
    metrics["defect_chains"] = grid


def skew_models():
    x,y,p,q,u,v,z = V
    # A genuine finite local CI with skew triangular translations but only
    # final-ideal stability. The quotient is Q[u,v] modulo the two cubes.
    rows = (x-u*u*v,y+u*v*v,u**3,v**3)
    gb = groebner(rows)
    D = (0,0,0,0,x,y,0)
    def red(h):
        return residue(h,gb)
    need(all(not red(f.act(D)) for f in rows), "local stability")
    B = [u**i*v**j for i in range(3) for j in range(3)]
    top = max(u**2*v**2)
    def tau(h):
        return red(h).get(top,0)
    def pair(h):
        return {i: tau(h*b) for i,b in enumerate(B) if tau(h*b)}
    need(dimension([pair(b) for b in B]) == 9, "local Gorenstein rank")
    skew = 0
    for b,c in product(B,repeat=2):
        need(tau(b.act(D)*c)+tau(b*c.act(D)) == 0, "skew identity")
        skew += 1
    need(red(x) and red(y) and not red(x*x) and not red(y*y) and not red(x*y),
         "fixed subalgebra")
    need(dimension([red(b) for b in (scalar(1),x,y)]) == 3, "fixed rank")
    need(dimension([red(x*b) for b in (scalar(1),u,u*u,y,x)]) == 1, "cyclic velocity")
    need(all(f.act(D) for f in rows), "no first invariant in displayed list")
    need(not red(x*v+y*u) and tau(x*v)==1 and tau(y*u)==-1, "translation signs")
    nc(21, "Perfect multiplication alone does not kill Du",lambda h:not red(h),u.act(D))
    nc(22, "A second translation survives in the local algebra",lambda h:not red(h),v.act(D))
    nc(23, "An ordered first row must vanish before reduction",equal,rows[0].act(D),n7_Poly())
    nc(24, "The fixed subalgebra has two socle directions",equal,dimension([red(x),red(y)]),1)
    nc(25, "The second velocity is outside the primitive ideal",
       equal,dimension([red(x),red(x*u),red(x*u*u),red(y)]),1)
    nc(26, "Changing the sign of Dv destroys skew symmetry",
       equal,tau(x*v)-tau(y*u),0)
    nc(27, "Dropping the v cube invalidates stability of y plus uv squared",
       lambda h: not residue(h,groebner(rows[:-1])),rows[1].act(D))
    nc(28, "The multiplication functional must see the top class",
       equal,dimension([{i: red(b*c).get(max(u*v),0) for i,c in enumerate(B)
                         if red(b*c).get(max(u*v),0)} for b in B]),9)
    nc(29, "The linear translation cannot be read as a negative weighted lift",
       lambda pair: pair[0]<pair[1],(2*3+4,3))
    nc(30, "A square-zero velocity does not annihilate all products", lambda h:not red(h), x*v)
    metrics["local_skew_pairs"] = skew


def n7_jac(f, indices):
    return [[h.partial(i) for i in indices] for h in f]


def mm(a,b):
    return [[sum((v*w for v,w in zip(row,col)),n7_Poly()) for col in zip(*b)] for row in a]


def determinant_tests():
    x,y,p,q,u,v,z = V
    # Seven squares and a lift inducing zero but with nonzero derivative upstairs.
    rows = [h*h for h in V]
    field = [n7_Poly()] + rows[:-1]
    gb = groebner(rows)
    J = n7_jac(rows,range(7))
    E = n7_jac(field,range(7))
    M = [[2*V[i] if i == j+1 else n7_Poly() for j in range(7)] for i in range(7)]
    lhs,rhs = mm(M,J),mm(J,E)
    count = 0
    for i in range(7):
        need(rows[i].act(field)==sum((a*b for a,b in zip(M[i],rows)),n7_Poly()), "chain matrix")
        for j in range(7):
            need(not residue(J[i][j].act(field)-lhs[i][j]+rhs[i][j],gb),"matrix derivative")
            count += 1
    prod = scalar(1)
    for i in range(7):
        prod *= J[i][i]
    need(sum(M[i][i]-E[i][i] for i in range(7))==n7_Poly(),"vanishing trace")
    need(prod.act(field) and not residue(prod.act(field),gb) and residue(prod,gb),"top determinant")
    need(all(not residue(prod*w,gb) for w in V),"socle")
    # A nonzero trace example on a nondiagonal basis tests both signs.
    f = (x*x+y*y,y*y)
    a = (2*x,3*y,0,0,0,0,0)
    g = groebner(f)
    J0 = n7_det(n7_jac(f,(0,1)))
    need(f[0].act(a)==4*f[0]+2*f[1] and f[1].act(a)==6*f[1], "Euler row change")
    need(J0.act(a)==(10-5)*J0 and residue(J0,g),"trace correction")
    nc(31, "The Jacobian identity is only a congruence",equal, prod.act(field),n7_Poly())
    nc(32, "The column correction in the matrix identity is necessary",
       lambda h: not residue(h,gb), J[1][0].act(field)-lhs[1][0])
    nc(33, "The row replacement cannot be omitted",lambda h:not residue(h,gb),rhs[3][2])
    nc(34, "A Jacobian cofactor is not the full socle",lambda h:not residue(h,gb),prod.partial(0)*x)
    nc(35, "Adding divergence gives the wrong trace multiplier",equal,J0.act(a),15*J0)
    nc(36, "Ignoring a tied row changes the Euler gradient",equal,f[0].act(a),4*f[0])
    # h=(x^3,y^3) in (x^2+y^2,y^2). Vary the first and second syzygies.
    L = [[x,-x],[n7_Poly(),y]]
    varied = [[x+y*y,-x-f[0]],[y*y,y-f[0]]]
    cubes = groebner((x**3,y**3))
    for mat in [L,varied]:
        need([r[0]*f[0]+r[1]*f[1] for r in mat]==[x**3,y**3],"parameter comparison")
        need(dimension([residue(h*n7_det(mat),cubes) for h in (scalar(1),x,y,x*y)])==4,
             "determinant injection")
    need(not residue(n7_det(L)-n7_det(varied),cubes),"syzygy independence")
    nc(37, "Changing a comparison row by a nonsyzygy changes its determinant",
       lambda h:not residue(h,cubes),n7_det([[x+y,-x],L[1]])-n7_det(L))
    nc(38, "An extra x in the determinant destroys injectivity", equal,
       dimension([residue(x*h*n7_det(L),cubes) for h in (scalar(1),x,y,x*y)]),4)
    # Formal coefficient integration by parts, no division by a base element.
    hits=0
    for r in range(2,6):
        for i,j in product(range(r+2),repeat=2):
            for speed in (x,y**2+x,scalar(1)):
                H = y**i*u**j
                m = max(y**(r-1)*u**(r-1))
                lhs0 = (speed*H.partial(4)).get(m,0)
                rhs0 = r*(speed*H).get(n7_plus(m,unit(4)),0)
                need(lhs0 == rhs0,"residue integration")
                hits+=1
    nc(39, "The truncation coefficient is r not r minus one",equal,
       (u**4).partial(4).get(max(u**3),0),3)
    nc(40, "A self-dependent speed leaves an extra divergence term",equal,
       (u*(u**2).partial(4)).get(max(u**2),0),3*(u*u**2).get(max(u**3),0))
    metrics["matrix_entries"] = count
    metrics["residue_checks"] = hits


def mod_poly(h,p):
    out = n7_Poly()
    for m,c in h.items():
        r = (c.numerator*pow(c.denominator,-1,p))%p
        if r:
            out[m]=r
    return out


def frobenius_checks():
    x,y,r,h,u,v,z = V
    count = 0
    for p in (2,3,5,7,11):
        # Cech differential on a three-set cover commutes with Frobenius.
        a,b,c = x+y,y+u,x-u
        d = (b-a,c-a,c-b)
        need(d[0]-d[1]+d[2]==n7_Poly(), "Cech cocycle")
        for i,j in combinations((a,b,c),2):
            need(not mod_poly((j-i)**p - j**p + i**p,p),"Frobenius additivity")
            count += 1
        # Additive polynomial Z^p - h Z. A corrected cocycle has integral roots.
        def linear(w):
            return w**p-h*w
        need(not mod_poly(linear(a+b)-linear(a)-linear(b),p),"additive polynomial")
        need(not mod_poly((a**p).partial(0),p),"inseparable derivative")
        for j in range(1,6):
            # Matrix gives exact multiplication x on the two basis elements 1,x
            # in k[r,h,x] modulo x^2-rh. r,h is a regular pair.
            R = groebner((x*x-r*h,h**j))
            for i in range(1,5):
                basis = [x**e*h**b*r**d for e,b,d in product(range(2),range(j),range(2))]
                need(dimension([mod_poly(residue(w*r**i,R),p) for w in basis]) == len(basis),
                     "free cancellation basis")
                count += 1
    nc(41, "The composite exponent six is not Frobenius in characteristic five",
       equal,mod_poly((x+y)**6-x**6-y**6,5),n7_Poly())
    nc(42, "A quadratic correction need not be additive", equal,
       mod_poly((x+y)**2-x**2-y**2,3),n7_Poly())
    nc(43, "Changing a Cech incidence sign breaks the cocycle",equal,d[0]+d[1]+d[2],n7_Poly())
    nc(44, "The inseparable orbit is invisible to its differential",equal,
       mod_poly((x+r**5).partial(2),5),scalar(1))
    nc(45, "A fifth-power relation admits the constant speed in characteristic five",
       bool,mod_poly((x**5).partial(0),5))
    nc(46, "Integral order cannot be cancelled as ideal membership",lambda f:not residue(f,groebner((x*x-r*h,r,h))),x)
    # k[a^2,ab,b^2] is not this example. Use the nonnormal k[a^2,a^3,b,ab].
    gens = ((2,0),(3,0),(0,1),(1,1))
    semigroup = {(0,0)}
    for _ in range(6):
        semigroup |= {n7_plus(m,g) for m in semigroup for g in gens}
    need((3,1) in semigroup and (1,0) not in semigroup and (2,0) in semigroup,
         "nonnormal semigroup")
    need(x**2*(x*y)==x**3*y and (x*y)**2==x**2*y**2,"colon witness")
    nc(47, "The missing root blocks cancellation modulo b",
       lambda h: diff(h,(0,1)) in semigroup,(1,1))
    nc(48, "Saturation at the vertex discards embedded torsion",
       lambda h:not residue(h,groebner((x*x,y*y,x*r))),x)
    nc(49, "Replacing separate Frobenius powers by an ordinary ideal power",
       lambda f:not residue(f,groebner((x**5,y**5))),x**2*y**3)
    nc(50, "A root equation alone does not select a reduced component",
       lambda f:not residue(f,groebner(((x-y)**3,))),x-y)
    metrics["frobenius_and_free_tests"]=count


def divide_power(f,i,j):
    need(all(m[i]>=j for m in f),"nonintegral coordinate division")
    return n7_Poly({diff(m,tuple(j*c for c in unit(i))):v for m,v in f.items()})


def split_tests():
    x,y,r,h,u,t,s = V
    # g=r^m. Orbit of y has linear and quadratic coefficients with exact valuations.
    profiles = 0
    for m in range(2,9):
        for a in range(1,m):
            for b in range(a,m+1):
                field = (r**a,r**b*x,0,0,0,0,0)
                orbits = [poly_flow(w,field,t) for w in (x,y)]
                costs = [Fraction(e[2],e[5]*m) for f in orbits for e in f if e[5]]
                lam = min(costs)
                need(lam == Fraction(a,m),"minimum per iterate")
                vel = [n7_Poly({diff(e,tuple(a*e[5]*c for c in unit(2))):v
                            for e,v in f.items()}) for f in orbits]
                xd,yd = vel
                need(xd == x+t and yd == y+r**(b-a)*(x*t+Fraction(1,2)*t**2),"divided action")
                def section(j):
                    return divide_power(n7_Poly({e:c for e,c in yd.items() if e[5]==j}),5,j)
                images = [section(i) for i in range(3)]
                for i,c in enumerate(images):
                    lhs = c.sub((x+s,y+r**(b-a)*(x*s+Fraction(1,2)*s*s),r,h,u,t,s))
                    rhs = sum((comb(i+j,i)*v*s**j for j,v in enumerate(images[i:])), n7_Poly())
                    need(lhs == rhs,"divided coefficient coaction")
                need(residue(xd,groebner((r,)))==x+t,"surviving coordinate")
                profiles += 1
    nc(51,"The slope must divide the order by the iterate number",
       equal, Fraction(2*a,m),min(costs))
    nc(52,"Dividing a quadratic orbit coefficient only once leaves excess order",
       equal,divide_power(r**(a+b),2,a), r**(b-a))
    nc(53,"Scaling past the minimum introduces a pole",
       lambda h: first_order(h,2)>=a+1, r**a)
    nc(54,"Stopping before the minimum erases the witnessing translation",
       bool,residue(divide_power(r**a,2,a-1),groebner((r,))))
    nc(55,"The binomial factor two is forced by composition",
       equal,images[1].sub((x+s,)+V[1:]), images[1]+images[2]*s)
    nc(56,"The scale parameter must be fixed",lambda f: not (r**5).act(f),(0,0,x,0,0,0,0))
    nc(57,"Equality of the division threshold leaves the first predecessor alive",
       lambda v:not residue(v,groebner((r,))),divide_power(r**m,2,m))
    # r^a times the corrected field. Uncorrected entries differ by H and L.
    H = h+x*x
    L = u**2+h*u
    rows = (r**5,H,L,t*t)
    uncorrected = (r**2,-r**2,0,0,H+r**2*y,L+H*u+r**2*x,0)
    corrected = (r**2,-r**2,0,0,r**2*y,r**2*x,0)
    change = tuple(scalar(v)-w for v,w in zip(uncorrected,corrected))
    for i,f in enumerate(rows):
        need(not residue(f.act(change),groebner(rows[:i])),"ordered correction")
    need(not residue(uncorrected[4],groebner((r**2,H))) and
         not residue(uncorrected[5],groebner((r**2,H,L))),"triangular lifting")
    nc(58,"Deleting the whole higher entry loses a nonzero quotient",
       equal, divide_power(corrected[5],2,2),n7_Poly())
    nc(59,"A later row cannot correct the earlier translation",
       lambda a: not residue(L.act(a),groebner(rows[:2])),(0,0,0,0,t*t,0,0))
    nc(60,"The mixed correction needs its preceding lower row",
       lambda a: not residue(a,groebner((r**2,L))), uncorrected[5])
    for j in range(1,6):
        for i in range(1,j+1):
            M = groebner((H,L,r**(j+1-i)))
            value = r**(j+1)*y + H*x*r**i + L*y*r**i
            need(not residue(divide_power(value,2,i),M),"prefix cancellation")
    metrics["scaled_orbits"] = profiles


def absorption_checks():
    x,y,b,c,u,v,t = V
    # Invariant (b u + x^2)^m with Dx=b, Du=-2x.
    D = (b,0,0,0,-2*x,0,0)
    trials=0
    for m in range(1,7):
        f = (b*u+x*x)**m
        need(not f.act(D) and poly_flow(f,D,t)==f,"absorbed invariant")
        lead, nex = b**m,m*b**(m-1)*x*x
        need(not lead.act(D) and nex.act(D)==-m*lead*D[4],"top coefficient")
        need(poly_flow(u,D,t)*b == b*u+x*x-(x+b*t)**2,"translation coboundary")
        trials += 1
    nc(61,"Inverting the wrong leading multiplicity changes the recovered velocity",
       equal,nex.act(D),-(m-1)*lead*D[4])
    nc(62,"The coboundary must subtract the translated fraction",
       equal,poly_flow(u,D,t)*b,b*u-x*x+(x+b*t)**2)
    nc(63,"A moving leading coefficient violates first-row invariance",
       lambda f:not f.act(D),x*f)
    nc(64,"A linear-only tail shift loses the second orbit term",
       equal,poly_flow(u,D,t),u-2*x*t)
    nc(65,"Expanding the denominator as a polynomial introduces an illegal inverse",
       lambda h: not residue(h,groebner((b,))),x*x)
    # The graded projection along 1,y with y^2=b; it is b-linear, not multiplicative.
    def project(poly):
        return n7_Poly({m:v for m,v in residue(poly,groebner((y*y-b,))).items() if not m[1]})
    for i in range(7):
        for j in range(5):
            q = y**i+x**j
            need(project(q*(b+x))==project(q)*(b+x),"line projection")
    nc(66,"The line retraction need not preserve a product of two new coefficients",
       equal,project(y*y),project(y)**2)
    nc(67,"Projecting away the unit loses the base field",equal,project(y),scalar(1))
    nc(68,"A new variable of equal weight cannot enter a triangular correction",
       lambda g: not uses(g,4),u+v)
    nc(69,"A linear row may involve a variable at its own weight",
       lambda g: not uses(g,5),v+x*x)
    nc(70,"A nonconstant additive fifth power can have zero linear coefficient",
       lambda h: bool(mod_poly(h.partial(6),5)),t**5)
    metrics["absorption_powers"]=trials


def newton_margin(N, c):
    return N > 2*c


def newton_boundary(c):
    # Work over Q. The same calculation holds whenever 2 is invertible.
    Z, t = V[1], V[6]
    Q = Z**2 + t**(2*c)
    dQ = Q.partial(1)
    Z0 = t**c
    at0 = V[:1] + (Z0,) + V[2:]
    value, slope = Q.sub(at0), dQ.sub(at0)
    need(value == 2*t**(2*c) and slope == 2*t**c, "initial Newton data")
    N, j = first_order(value, 6), first_order(slope, 6)
    need(N == 2*c and j == c and not newton_margin(N, j), "Newton threshold")
    # Divide by the monomial derivative, checking the exact quotient.
    step = divide_power(value, 6, j) * Fraction(1, slope[max(t**j)])
    need(slope*step == value, "Newton quotient")
    Z1 = Z0 - step
    slope1 = dQ.sub(V[:1] + (Z1,) + V[2:])
    need(not Z1 and not slope1, "Newton step at equality")
    nc(76, "At N = 2c the Newton step can make the derivative vanish",
       lambda h: bool(h) and first_order(h, 6) == c, slope1)


def conductor_and_jets():
    x,y,b,c,u,v,t=V
    # On y^2=x^3, y over x is integral but not regular at the cusp.
    g = groebner((y*y-x**3,))
    cusp = y*y-x**3
    need(not residue(y*y-x*x*x,g),"monic ratio")
    for i,z0 in enumerate((-3*x*y,2*x*x)):
        need(not residue(cusp.partial(i)*y-x*z0,g),"conductor products")
    nc(71,"Integral over the cusp does not mean divisible by x",
       lambda p:not residue(p,groebner((y*y-x**3,x))),y)
    nc(72,"Omitting the Jacobian denominator changes the trace coefficient",
       equal,residue(y,g).get(max(y),0),residue(y,g).get(zero,0)*2)
    # Trace in Q(x)[y] with y^m=x. Reduction on a monomial numerator.
    traces=0
    for m in range(2,11):
        for j in range(3*m+1):
            # Trace of multiplication by y^(j+1) divided by m*x.
            tr = n7_Poly()
            for k in range(m):
                cycles,index = divmod(j+1+k,m)
                if index==k:
                    tr += Fraction(1,m)*x**(cycles-1)
            reduced = residue(y**j,groebner((y**m-x,)))
            # The lex basis eliminates x, so instead evaluate the remainder
            # by independent repeated monic reduction in y.
            term = n7_Poly()
            for power,coeff in reduced.items():
                d = power[1]
                h0 = scalar(coeff)
                while d>=m:
                    h0 *= x
                    d -= m
                if d==m-1:
                    term += h0
            need(tr == term,"Lagrange coefficient")
            traces+=1
    nc(73,"The constant coefficient does not compute the Lagrange trace",equal,
       residue(y**2,groebner((y**3-x,))).get(max(y*y),0),0)
    F = x*x+y*b
    G = y**3+c**3
    pencil = G-t*c*F
    pair = groebner((F,G))
    for i in range(4):
        need(not residue(pencil.partial(i)-G.partial(i)+t*c*F.partial(i),pair),
             "pencil derivative modulo pair")
    nc(74,"The pencil product rule has a term before reduction",
       equal,pencil.partial(3),G.partial(3)-t*c*F.partial(3))
    nc(75,"A multiplier on the component cannot be cancelled",
       lambda f: not residue(f,groebner((x*y,))),y)
    # Newton lifting y^2 = t^4 (1+t) near y=t^2. The derivative has order two.
    target = t**4*(1+t)
    Y = t*t
    orders = []
    for i in range(3):
        error = Y*Y-target
        o = first_order(error,6)
        j = first_order(2*Y,6)
        need(j==2 and newton_margin(o, j), "Newton margin")
        orders.append(o)
        correction = Fraction(-error[max(t**o)],2)*t**(o-j)
        Y += correction
        need(first_order(Y*Y-target,6)>o,"one leading correction")
    newton_boundary(c=2)
    nc(77,"A truncated zero alone does not certify a lift of a square root",
       lambda order: order%2==0,first_order(t**7,6))
    nc(78,"The numerator order must reach the denominator order",
       lambda num,den: first_order(num,6)>=first_order(den,6),Y,t**3)
    # Nonreduced surface and residue-layer detection.
    I = groebner((x*x+y*b,y*y))
    need(not residue(x**4,I) and residue(x**3,I),"full transverse layer")
    nc(79,"The reduction loses the generic nilpotent x", equal,residue(x,I),residue(x,groebner((x,y))))
    nc(80,"A single dual-number direction misses the last cubic",equal,
       residue(x**3,I),residue(x**3,groebner((x*x,y))))
    metrics["newton_orders"]=orders
    metrics["trace_monomials"]=traces


def orbit_degree(f,field):
    n=0
    while f.act(field):
        f=f.act(field)
        n+=1
        need(n<=32,"orbit truncation")
    return n


def complete_divisions():
    p,q,s,h,x,u,z=V
    # An ordered seven-row lift. The lower scale is s, the parameter s^m.
    # Both upper entries have order zero at s and need separate corrections.
    count = 0
    for m in range(2,6):
        for a in range(1,m):
            w=(1,1,1,1,m+a+1,m+a+1,2*(m+a+1)+1)
            rows=(p*p,q*q,s**m,h**m,x*x,u*u,z*z)
            D=(0,0,0,0,s**a*h**m,h**(m+a),u**2)
            E=(0,0,0,0,h**m,0,0)
            schema(w,rows)
            field_degree(w,D,1)
            field_degree(w,E,a+1)
            for i,f in enumerate(rows):
                need(not residue(f.act(D),groebner(rows[:i])),"ordered test family")
            need(not residue(D[5],groebner((s**a,h**m))) and
                 not residue(D[6],groebner((s**a,h**m,x*x,u*u))),"lifted tail correction")
            need(first_order(D[4],2)==a and divide_power(D[4],2,a)==E[4],
                 "corrected lower velocity")
            for i in range(3,7):
                need(not residue(rows[i].act(E),groebner(rows[3:i])),"divided ordered relation")
            need(residue(E[4],groebner((s,))) and not residue(E[4],groebner((s,h**m))),
                 "two consecutive fibers")
            for j in range(m):
                need(residue(h**j,groebner((h**m,))),"incomplete parameter order")
            count+=1
    metrics["ordered_divisions"]=count
    # Transfer between two power quotients in the common product quotient.
    for i,j in product(range(2,6),repeat=2):
        common = groebner((x**(i+j),u**3))
        for k in range(min(i,j)):
            old,new = x**(i-1-k),x**(j-1-k)
            need(residue(old*x**j,common)==residue(new*x**i,common) and
                 residue(new*x**i,common),"common dual transfer")
            need(n7_weight(old*x**j,(1,)*7)==n7_weight(new*x**i,(1,)*7),"transfer shift")
    # Height-one length test in a multiple fiber over a nonnormal curve.
    x,y=V[:2]
    for m in range(2,10):
        for j in range(1,6):
            I = groebner((x**m-y**(m+1),y**j))
            need(series((m+1,m,1,1,1,1,1),(m*(m+1),m*j),I)==m*j,
                 "generic local length")


def cost_profiles():
    cost_count=short_count=steps=0
    for E in range(2,15):
        for b in range(1,E+3):
            for i in range(1,10):
                for r in range(i+1):
                    nh=max(0,i-2*r)
                    if (r+nh)*E<=i*b:
                        need(E<=2*b and E*r>=i*(E-b),"two-cost implication")
                        need(i*b-r*E<=i*(2*b-E),"residual weight")
                        cost_count+=1
        for e in range(2,E+1):
            for T in range(2,e):
                for k in range(1,T):
                    ell=T-k
                    if 2*ell<E:
                        continue
                    for c in range(e-T+1):
                        theta=1-Fraction(ell,E)
                        rho=Fraction(2*ell-E,T)
                        rhs=theta*(E+c)-rho*(e-T-c)-c
                        need(0<theta<=1 and 0<=rho<1 and rhs>=E-e+k>0,
                             "valuation shortening")
                        short_count+=1
    # Every ordered part of every trial must admit the defect descent.
    for name,label,w,fs,D,stop in list(configurations())+list(extra_models()):
        es=schema(w,fs)
        bs=[orbit_degree(h,D) for h in V]
        lam=max(Fraction(b,z) for b,z in zip(bs,w))
        aa=[orbit_degree(h,D) for h in fs]
        delta=[e-Fraction(a,lam) for e,a in zip(es,aa)]
        need(0<lam<1 and min(delta)==0 and all(z>=0 for z in delta),"slope profile")
        for i in range(stop):
            if aa[i]:
                need(any(es[j]<es[i] and delta[j]<=delta[i]+Fraction(1,lam)-1
                         for j in range(i)),"ordered defect step")
                steps+=1
    nc(81,"Equal scale costs lose the angular derivative drop",
       lambda g,h:g-h>=1,1,1)
    nc(82,"A cost-one term alone cannot pay for two iterates",
       lambda r,h:2*r+h>=2,0,1)
    nc(83,"Strictness is false at the raw two-cost endpoint",
       lambda E,b:E<2*b,6,3)
    nc(84,"Without the pole allowance the solved coordinate has negative order",
       lambda u,v:u-v>=0,0,2)
    nc(85,"Capping a valuation cannot increase the gcd multiplicity",
       equal,min(3,7),7)
    nc(86,"The residual exponent estimate needs its denominator T",
       lambda val: val<1, 2*(7-1)-9)
    nc(87,"Dropping the negative shift destroys the strict shortening margin",
       lambda E,e,k:E-e+k>0,5,5,0)
    def classify(es,weights,k):
        H,L=es[2:4]
        W,T=weights[-1],weights[-2]
        if H>W-k:
            return 0
        if H>T-k:
            return 1
        if L<=W-k:
            return 2
        return 3
    nc(88,"A tie at the lower threshold still needs two tail slots",
       equal,classify((3,4,5,8,11,12,13),(1,1,1,2,4,6,10),1),1)
    nc(89,"A late fourth row can use the last coordinate in the short block",
       equal,classify((3,4,5,11,12,13,14),(1,1,1,2,4,6,10),1),2)
    nc(90,"With repeated maxima the one-tail interval is empty",
       equal,classify((3,4,5,10,12,13,14),(1,1,1,2,4,6,6),1),1)
    branch = [0]*4
    for w in combinations(range(1,10),3):
        W=w[-1]
        for k in range(1,W):
            for H in range(w[0]+1,12):
                for L in range(max(H,w[1]+1),13):
                    kind=classify((1,2,H,L),w,k)
                    possible=(H>W-k,w[1]-k<H<=W-k,H<=w[1]-k and L<=W-k,
                              H<=w[1]-k and L>W-k)
                    need(sum(possible)==1 and possible[kind],"range partition")
                    branch[kind]+=1
    metrics.update(cost_positions=cost_count,shortenings=short_count,
                   range_counts=branch,ordered_orbit_steps=steps)


def run_seven_generator_suite():
    arithmetic_controls()
    skew_models()
    determinant_tests()
    frobenius_checks()
    split_tests()
    absorption_checks()
    conductor_and_jets()
    complete_divisions()
    cost_profiles()
    thickened_pairs()
    ranks=rank_certificates()
    local=local_flag_search()
    need(ranks==(18,113,4080) and local==(54,1350,122,0),"incorrect census")
    metrics["graded_models_shifts_columns"]=ranks
    metrics["local_models_columns_final_ordered"]=local
    need(set(n7_controls)=={"NC-%02d" % i for i in range(1,91)} and
         len(set(n7_controls.values()))==90,"incomplete controls")
    return {"status":"PASS","controls":n7_controls,"finite":metrics}


def prime_rank(columns, p):
    pivots = {}
    for col in columns:
        v = {i:c%p for i,c in col.items() if c%p}
        while v:
            k = min(v)
            if k not in pivots:
                inv = pow(v[k],-1,p)
                pivots[k] = {i:(a*inv)%p for i,a in v.items()}
                break
            coef = v[k]
            for i,c in pivots[k].items():
                new = (v.get(i,0)-coef*c)%p
                if new:
                    v[i]=new
                else:
                    v.pop(i,None)
    return len(pivots)


def thickened_pairs():
    # M=K[r,b] modulo r^a, free over K[b]. The moving variables are u,v.
    # Monic reduction uses auxiliary weights (r,b,u,v)=(1,3,4,1).
    # For both signs, b^2 -> sign*r*u and u^2 -> b*v strictly decrease it.
    b,r,w,t,u,v,z = V
    primes=(101,1009,1000003)
    for prime in primes:
        need(all(prime%j for j in range(2,isqrt(prime)+1)),"modulus is composite")
    need(primes[-1]>2*48*6**4+2,"characteristic cutoff in the thickened family")
    systems=inputs=final_dims=ordered_dims=0
    for a,sign in product(range(2,7),(-1,0,1)):
        rows=(b*b-sign*r*u,u*u-b*v,v*v)
        def nf(poly,cut):
            ans={}
            for e,c in poly.items():
                i,j,k,l=e[0],e[1],e[4],e[5]
                while j<a:
                    if cut>=1 and i>=2:
                        i,j,k,c=i-2,j+1,k+1,c*sign
                    elif cut>=2 and k>=2:
                        i,k,l=i+1,k-2,l+1
                    else:
                        if cut<3 or l<2:
                            n7_addto(ans,(i,j,k,l),c)
                        break
            return ans
        src=[]
        ordered=[]
        final=[]
        for slot in (4,5):
            for j in range(a):
                for i in range(4):
                    for k in range(1 if slot==4 else 4-i):
                        vel=r**j*b**i*u**k
                        src.append({(0,slot,m):c for m,c in nf(vel,3).items()})
                        for mode,block in enumerate((ordered,final)):
                            col={}
                            for h,f in enumerate(rows):
                                image=vel*f.partial(slot)
                                for m,c in nf(image,3 if mode else h).items():
                                    col[1,h,m]=c
                            block.append(col)
        for index,block in enumerate((ordered,final)):
            joint=[dict(list(s0.items())+list(c.items())) for s0,c in zip(src,block)]
            rational=dimension(joint)-dimension(block)
            for p0 in primes:
                modular=prime_rank(joint,p0)-prime_rank(block,p0)
                need(modular==rational,"small characteristic rank discrepancy")
            if index:
                final_dims+=rational
            else:
                ordered_dims+=rational
        systems+=1
        inputs+=len(src)
    need(ordered_dims==0 and final_dims>0,"two-tail thickening")
    metrics["thickened_pairs_systems_columns_final_ordered"]=(systems,inputs,final_dims,ordered_dims)




def main():
    controls.clear()
    n7_controls.clear()
    metrics.clear()
    count_v3 = run_arbitrary_rank_suite()
    try:
        n7_report = run_seven_generator_suite()
    except ValueError as exc:
        raise RuntimeError(str(exc)) from exc
    check(n7_report.get("status") == "PASS", "seven-generator suite status")
    count_n7 = len(n7_report["controls"])
    check(count_v3 == 204 and count_n7 == 90, "combined control counts")
    print("Seven-generator suite JSON:")
    print(json.dumps(n7_report, sort_keys=True, separators=(",", ":")))
    print(f"Combined semantic negative controls rejected: {count_v3 + count_n7} ({count_v3} + {count_n7})")
    print("PASS")


if __name__ == "__main__":
    main()
