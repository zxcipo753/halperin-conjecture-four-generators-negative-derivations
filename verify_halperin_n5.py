"""Exact examples and bounded searches for weighted complete intersections.

All inputs are built in. The universal vanishing results are proved algebraically.
"""
from collections import Counter
from fractions import Fraction
from functools import lru_cache
from itertools import combinations, permutations, product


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
    # Section 2.3 eliminates ordinary linear terms in a minimal presentation.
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
        (4, 5, 6, 7, 9, 10))


def sweep(ws, p, width):
    for n in (5, 6):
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
    rejected = []
    def reject(label, predicate):
        check(not predicate, "mutation escaped: " + label)
        rejected.append(label)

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
    check(len(set(rejected)) == len(rejected) >= 20, "negative control count")
    print("Jacobian minors", minors, "and Hilbert, socle, affine and order certificates verified")
    print("Semantic negative controls rejected", len(rejected))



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
    labels = set()

    def reject(reason, passes):
        check(not passes and reason not in labels, reason)
        labels.add(reason)

    n = rescaling_certificates(reject)
    below, at_least, jets, gcd_checks, short_interval_checks = inequality_grid(reject)
    jet_certificate(reject)
    pairings = pairing_and_edges(reject)
    check(len(labels) >= 15, "specialization controls")
    print("Cost products", n, "descents W-k<e<W", below, "e>=W", at_least)
    print("Jet bounds", jets, "gcd checks", gcd_checks,
          "short-interval checks", short_interval_checks,
          "top-coefficient comparisons", pairings)
    print("Additional semantic controls rejected", len(labels))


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


def direct_checks():
    # Triangular monic systems. The i-th equation introduces variable i,
    # with smaller mixed terms in the preceding variables only.
    for p in (0, 101):
        for n in (5, 6):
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
            # A non-CI, where all weight-one shifts of the chain survive.
            w = tuple(range(1, n+1))
            extra = [(w[i]+w[j], mul(var(n, i), var(n, j), p))
                     for i in range(n) for j in range(i, n)]
            check(derivation_space(w, extra, 1, p)[1] == n-1, "non-CI kernel")
            print("Q" if not p else "F101", "direct n", n, "systems", systems,
                  "Jacobians", matrices, "columns", columns, "kernel sum 0")
    check(derivation_space((1,), [(2, var(1, 0, 2))], 1, 2) == (1, 1),
          "degree-minus-one scalar kernel in characteristic two")


if __name__ == "__main__":
    exact_examples()
    five_variable_barrier()
    additional_certificates()
    direct_checks()
    chain_enumeration()
    sweep(GRID, 101, 3)
    sweep(GRID, 0, 2)
    print("PASS")
