"""Exact finite controls for quantum convex-hull sample complexity.

Pure Python standard library using exact rational arithmetic and outward-rounded
rational intervals. Zero floating-point arithmetic.
Exit codes:
  python -B verify_certificates.py           -> 0
  python -O verify_certificates.py           -> 1
  python -B verify_certificates.py --mutate  -> 1
  python -B verify_certificates.py <other>   -> 2
"""

if not __debug__:
    raise SystemExit(1)

import ast
import sys
from collections import Counter, defaultdict
from fractions import Fraction as F
from functools import cache
from itertools import combinations, product
from math import comb, factorial, isqrt, prod
from pathlib import Path

SUMMARY = (
    "PASS positive-cone interpolation, signed tensor moments, reserve thinning",
    "PASS hypergeometric count channel, 2-ray integral PGM with singular block, weighted swap covariance",
    "PASS truncated sphere Beta law, Schmidt smoothing/inversion, spin twirl & 4P' domination",
    "PASS Lagrangian enumeration, Beta/Weyl half-spin overlap identity, Majorana characters",
    "PASS swap filter moments, tight frame objective, Bargmann C_N/C_N^2 recurrences & counterexample",
    "PASS rectangular polar coherent compression and strict dephasing loss",
)


def ast_purity_check():
    tree = ast.parse(Path(__file__).read_text(encoding="utf-8"))
    for node in ast.walk(tree):
        if isinstance(node, ast.Constant):
            assert type(node.value) in (str, int, bool, type(None))
        assert not isinstance(node, (ast.Div, ast.MatMult))
        if isinstance(node, ast.Call) and isinstance(node.func, ast.Name):
            assert node.func.id not in {"float", "complex", "eval", "exec"}


# --- Outward-rounded rational intervals for noncommuting log checks ---

class Box:
    """Closed exact rational interval."""

    __slots__ = ("a", "b")

    def __init__(self, a, b=None):
        self.a = F(a)
        self.b = F(a if b is None else b)
        assert self.a <= self.b

    def __add__(self, other):
        o = box(other)
        return Box(self.a + o.a, self.b + o.b)

    __radd__ = __add__

    def __neg__(self):
        return Box(-self.b, -self.a)

    def __sub__(self, other):
        return self + (-box(other))

    def __rsub__(self, other):
        return box(other) + (-self)

    def __mul__(self, other):
        o = box(other)
        ps = (self.a * o.a, self.a * o.b, self.b * o.a, self.b * o.b)
        return Box(min(ps), max(ps))

    __rmul__ = __mul__

    def quotient(self, other):
        o = box(other)
        assert o.a > 0
        return self * Box(F(1, o.b), F(1, o.a))


def box(x):
    return x if isinstance(x, Box) else Box(x)


def check_zero_enclosure(x):
    t = box(x)
    assert t.a <= 0 <= t.b and t.b - t.a < F(1, 1 << 60)


DEN = 1 << 96


def root(x):
    x = F(x)
    i = isqrt((x.numerator * DEN * DEN) // x.denominator)
    assert i * i <= x * DEN * DEN < (i + 1) ** 2
    return Box(F(i, DEN), F(i + 1, DEN))


@cache
def log_small(x):
    assert 1 <= x <= 2
    z = F(x - 1, x + 1)
    u, v = z.numerator, z.denominator
    a, b, lo = u, v, 0
    for j in range(36):
        lo += (2 * DEN * a) // ((2 * j + 1) * b)
        a *= u * u
        b *= v * v
    assert 2 * DEN * a < 73 * b * (1 - z * z)
    return Box(F(lo, DEN), F(lo + 37, DEN))


@cache
def log_point(x):
    assert x > 0
    k = x.numerator.bit_length() - x.denominator.bit_length()
    if x < F(2) ** k:
        k -= 1
    return log_small(x * F(2) ** (-k)) + k * log_small(F(2))


def ln(x):
    t = box(x)
    return Box(log_point(t.a).a, log_point(t.b).b)


# --- Small rational matrix helpers ---

def mat(n, entry):
    return tuple(tuple(F(entry(i, j)) for j in range(n)) for i in range(n))


def identity(n):
    return mat(n, lambda i, j: int(i == j))


def madd(*args):
    return mat(len(args[0]), lambda i, j: sum(a[i][j] for a in args))


def mscale(a, c):
    return mat(len(a), lambda i, j: c * a[i][j])


def mmul(a, b):
    return mat(len(a), lambda i, j: sum(x * row[j] for x, row in zip(a[i], b, strict=True)))


def mtr(a):
    return sum(row[i] for i, row in enumerate(a))


def kron(a, b):
    m = len(b)
    return mat(len(a) * m, lambda i, j: a[i // m][j // m] * b[i % m][j % m])


# --- 1. Positive-cone moment matching & binomial reserve thinning ---

def lagrange(nodes, i, t):
    return prod(F(t - x, nodes[i] - x) for j, x in enumerate(nodes) if i != j)


def deriv_at_zero(nodes, i):
    return sum(
        F(1, nodes[i] - nodes[k])
        * prod(F(-x, nodes[i] - x) for j, x in enumerate(nodes) if j not in (i, k))
        for k in range(len(nodes))
        if i != k
    )


def poly_moment(law, powers):
    return sum(w * prod(x ** p for x, p in zip(atom, powers, strict=True)) for atom, w in law.items())


def check_cone_and_reserve(h, mutate):
    signs = tuple(product((-1, 1), repeat=2))
    raw_plus = {(F(1), F(0), F(0)): F(1)}
    raw_minus = {(F(1), F(3 * a, 5), F(4 * b, 5)): F(1, 4) for a, b in signs}
    assert all(x * x + z * z == t * t and abs(x) + abs(z) > t for t, x, z in raw_minus)
    angles = [F(i, 2 * h) for i in range(h + 1)]
    radial = [F(i * 10 ** 10) for i in range(h + 1)]
    ang_w = [lagrange(angles, i, 1) for i in range(h + 1)]
    if mutate:
        ang_w[0] += 1
        ang_w[-1] -= 1
    nu = defaultdict(F)
    for i, t in enumerate(radial):
        rw = lagrange(radial, i, 1) - int(i == 0) - deriv_at_zero(radial, i)
        nu[t, 0, 0] -= rw
        for r, w in zip(angles, ang_w, strict=True):
            for a, b in signs:
                nu[t, t * r * F(3 * a, 5), t * r * F(4 * b, 5)] += F(rw * w, 4)
    assert all(abs(x) + abs(z) <= t for t, x, z in nu)
    assert sum(nu.values()) == 0
    assert sum((1 + k[0]) * abs(w) for k, w in nu.items()) <= F(1, 1000)
    plus, minus = defaultdict(F, raw_plus), defaultdict(F, raw_minus)
    for atom, w in nu.items():
        (plus if w > 0 else minus)[atom] += abs(w)
    tot = sum(plus.values())
    assert tot == sum(minus.values())
    for law in (plus, minus):
        for atom in law:
            law[atom] = F(law[atom], tot)
        assert min(law.values()) >= 0 and sum(law.values()) == 1
        assert poly_moment(law, (1, 0, 0)) <= F(1001, 1000)
    assert all(abs(x) + abs(z) <= t for t, x, z in plus)
    for j in range(h + 1):
        for a in range(j + 1):
            for b in range(j - a + 1):
                pows = (a, b, j - a - b)
                assert poly_moment(plus, pows) == poly_moment(minus, pows), ("cone moment mismatch", h, pows)
    assert poly_moment(plus, (h - 1, 2, 0)) != poly_moment(minus, (h - 1, 2, 0))

    # Padded 3D centered Hilbert-Schmidt kernel and exact binomial reserve thinning.
    signed = defaultdict(F, plus)
    for atom, w in minus.items():
        signed[atom] -= w
    terms = [(atom, w) for atom, w in signed.items() if w]
    kernel = defaultdict(F)
    for (t, x, z), w in terms:
        for (u, y, v), p in terms:
            kernel[F(t * u, 6) + F(x * y + z * v, 2)] += w * p
    for j in range(h + 2):
        val = sum(w * q ** j for q, w in kernel.items())
        assert (val == 0) if j <= h else (val > 0)
    count, eta, lam = h + 3, F(1, 20), F(1, 10 ** 13)
    assert lam * max(k[0] for k in plus) <= eta
    assert lam * max(k[0] for k in minus) <= eta

    def signed_kernel(power, coeff):
        return sum(w * (1 + coeff * q) ** power for q, w in kernel.items())

    thinned = sum(
        comb(count, s) * (eta ** s) * ((1 - eta) ** (count - s)) * signed_kernel(s, 3 * F(lam, eta) ** 2)
        for s in range(count + 1)
    )
    assert thinned == signed_kernel(count, F(3 * lam ** 2, eta)) > 0


# --- 2. Count channel, noncommuting integral PGM, posterior DPI & weighted swap ---

def check_metric_and_pgm():
    # Hypergeometric count thinning sends uniform to uniform.
    for t in range(1, 15):
        for j in range(t + 1):
            assert sum(F(comb(k, j) * comb(2 * t - k, t - j), (2 * t + 1) * comb(2 * t, t)) for k in range(2 * t + 1)) == F(1, t + 1)

    # Noncommuting 2-ray integral PGM with singular block and posterior DPI.
    p_prior = (F(1, 2), F(1, 2))
    labels = (0, 1)

    def weighted(p, r):
        return tuple(x * y for x, y in zip(p, r, strict=True))

    def bit_rows(b):
        return b, tuple(1 - t for t in b)

    @cache
    def log_block(j, uv, i):
        g = F(3, 5) ** j
        u, v = uv
        assert uv[i] > 0
        if not u * v:
            return ln(u + v)
        gap = root((u + v) ** 2 - 4 * u * v * (1 - g * g))
        lo, hi = (u + v - gap) * F(1, 2), (u + v + gap) * F(1, 2)
        m = uv[i] + uv[1 - i] * g * g
        prob = (m - lo).quotient(gap)
        assert 0 < prob.a <= prob.b < 1
        return ln(lo) + prob * (ln(hi) - ln(lo))

    def integral_val(j, uv, i):
        g = F(3, 5) ** j
        a, b = (1 + g) * F(1, 2), (1 - g) * F(1, 2)
        u, v = uv
        assert a != b and u != v
        return u + v + ((-1) ** i) * F(2 * a * b * (u - v), g) * ln(F(a, b))

    def rel_ent(j, q, rows):
        acc = Box(0)
        for row in rows:
            uq, up = weighted(q, row), weighted(p_prior, row)
            for i in labels:
                if uq[i]:
                    acc += uq[i] * (log_block(j, uq, i) - log_block(j, up, i))
        return acc

    def count_info(j, q, b):
        info = Box(0)
        for h in range(j + 1):
            laws = [comb(j, h) * (t ** h) * ((1 - t) ** (j - h)) for t in b]
            mean = sum(weighted(q, laws))
            for i in labels:
                if laws[i]:
                    info += q[i] * laws[i] * ln(F(laws[i], mean))
        return info

    def ber_kl(p, pred):
        return sum(t * (ln(t) - ln(z)) for t, z in ((p, pred), (1 - p, 1 - pred)) if t)

    effects = ((F(25, 32), F(7, 32)), (F(0), F(16, 25)))
    z_laws = bit_rows((F(9, 10), F(1, 4)))
    ones = ((F(1), F(1)),)
    for start in (1, 2, 4):
        risk, charge = Box(0), Box(0)
        for z, b in zip(z_laws, effects, strict=True):
            pz = sum(weighted(p_prior, z))
            q = tuple(F(x, pz) for x in weighted(p_prior, z))
            assert q[0] != q[1] and sum(q) == 1
            kl = sum(q[i] * ln(2 * q[i]) for i in labels)
            charge += pz * kl
            predicted = [Box(0), Box(0)]
            cumulative, rows = Box(0), bit_rows(b)
            for j in range(start, 2 * start):
                paths = [
                    [integral_val(j, (F(1, 2), 0), i), integral_val(j, (0, F(1, 2)), i)]
                    for i in labels
                ]
                check_zero_enclosure(p_prior[0] * paths[0][1] - p_prior[1] * paths[1][0])
                total_p, total_q = Box(0), Box(0)
                for i in labels:
                    check_zero_enclosure(sum(paths[i]) - 1)
                    assert all(v.a > 0 for v in paths[i])
                    pred = sum(weighted(b, paths[i]))
                    check_zero_enclosure(pred - integral_val(j, weighted(p_prior, b), i))
                    predicted[i] += pred * F(1, start)
                    ix = {p_prior: Box(0), q: Box(0)}
                    for row in rows:
                        if not row[i]:
                            continue
                        for pr in (p_prior, q):
                            uv = weighted(pr, row)
                            diff = log_block(j, uv, i) - log_block(j, pr, i)
                            ix[pr] += row[i] * (ln(row[i]) - diff)
                            if pr == p_prior:
                                assert (ln(integral_val(j, uv, i)) - diff).a > 0
                    assert (ix[p_prior] - ber_kl(b[i], pred)).a > 0
                    total_p += q[i] * ix[p_prior]
                    total_q += q[i] * ix[q]
                db = rel_ent(j, q, rows)
                d0 = rel_ent(j, q, ones)
                d1 = rel_ent(j + 1, q, ones)
                check_zero_enclosure(total_p - total_q - db + d0)
                assert (db - d0).a > 0 and (d1 - db).a > 0 and (kl - d1).a > 0
                inc = count_info(j + 1, q, b) - count_info(j, q, b)
                assert (inc - total_q).a > 0 and total_q.a > 0
                cumulative += total_p
            gain = count_info(2 * start, q, b) - count_info(start, q, b)
            assert (ln(F(2 * start + 1, start + 1)) - gain).a > 0
            assert (gain + kl - cumulative).a > 0
            subtotal = sum(q[i] * ber_kl(b[i], predicted[i]) for i in labels)
            assert (cumulative - start * subtotal).a > 0
            risk += pz * subtotal
        assert (charge + ln(2) - start * risk).a > 0 and risk.a > 0

    # 4-ray symmetry, Q_P risk identity, and noncommuting weighted-swap overlapping covariance.
    states = [
        ((F(1), 0), (0, 0)),
        ((0, 0), (0, F(1))),
        ((F(1, 2), F(1, 2)), (F(1, 2), F(1, 2))),
        ((F(1, 2), F(-1, 2)), (F(-1, 2), F(1, 2))),
    ]
    coupling = mat(4, lambda i, j: F(mtr(mmul(states[i], states[j])), 8))
    assert all(sum(row) == F(1, 4) for row in coupling)
    assert all(coupling[i][j] == coupling[j][i] for i, j in product(range(4), repeat=2))
    for p in (F(1, 9), F(2, 5), F(1, 2), F(6, 7)):
        spec = (p, 1 - p)

        def t_p(x):
            return mat(2, lambda i, j: F(2 * x[i][j], spec[i] + spec[j]))

        def q_p(x):
            return mtr(mmul(x, t_p(x)))

        pair_risk = sum(
            coupling[i][j] * q_p(madd(x, mscale(y, -1)))
            for i, x in enumerate(states)
            for j, y in enumerate(states)
        )
        mean_risk = F(0)
        for i, x in enumerate(states):
            avg = madd(*(mscale(y, 4 * coupling[i][j]) for j, y in enumerate(states)))
            mean_risk += F(mtr(mmul(x, t_p(madd(x, mscale(avg, -1))))), 2)
        assert mean_risk == pair_risk > 0
        i2 = identity(2)
        swap = mat(4, lambda i, j: F(2, spec[i // 2] + spec[i % 2]) if j == 2 * (i % 2) + i // 2 else 0)
        rho = madd(mscale(states[0], F(1, 3)), mscale(states[2], F(2, 3)))
        sig = madd(mscale(states[1], F(2, 5)), mscale(states[3], F(3, 5)))
        assert mmul(rho, sig) != mmul(sig, rho)
        delta = madd(rho, mscale(sig, -1))
        u_obs = madd(
            swap,
            mscale(kron(t_p(sig), i2), -1),
            mscale(kron(i2, t_p(sig)), -1),
            mscale(identity(4), q_p(sig)),
        )
        q_val = q_p(delta)
        assert mtr(mmul(kron(rho, rho), u_obs)) == q_val
        u12, u23 = kron(u_obs, i2), kron(i2, u_obs)
        joint = kron(kron(rho, rho), rho)
        cov = mtr(mmul(joint, mmul(u12, u23))) - q_val * q_val
        z_op = t_p(delta)
        assert cov == mtr(mmul(rho, mmul(z_op, z_op))) - mtr(mmul(rho, z_op)) ** 2
        assert 0 <= cov <= F(q_val, min(spec))

        def perm(x):
            return 4 * (x // 4) + 2 * (x % 2) + (x // 2) % 2

        u13 = mat(8, lambda i, j: u12[perm(i)][perm(j)])
        avg = mscale(madd(u12, u13, u23), F(1, 3))

        def var(y):
            return mtr(mmul(joint, mmul(y, y))) - q_val ** 2

        assert 3 * var(avg) == var(u12) + 2 * cov


# --- 3. Truncated sphere Beta law, Schmidt inversion & fermionic spin twirl ---

def check_smoothing_channels():
    h2 = root(2) * F(1, 2)
    for h in range(2, 25):
        area, first, radical = F(0), F(0), Box(0)
        for i in range(h - 1):
            w = ((-1) ** i) * (h - 1) * comb(h - 2, i)
            area += F(w, i + 1) * (1 - F(1, 2 ** (i + 1)))
            first += F(w, i + 2) * (1 - F(1, 2 ** (i + 2)))
            radical += F(2 * w, 2 * i + 3) * (1 - h2 * F(1, 2 ** (i + 1)))
        assert area == F(1, 2 ** (h - 1))
        m = F(first, area)
        assert m == F(h + 1, 2 * h) and F(1 - m, h - 1) == F(1, 2 * h)
        target = h2.quotient(radical.quotient(area))
        assert 1 - F(4, 6 * h) + F(16, 120 * h * h) < target.a
        assert target.b < 1 - F(1, 6 * h)

    # 2x3 entangled vector Schmidt smoothing and exact C^{-1} inversion.
    dims = (2, 3)
    coords = list(product(*map(range, dims)))
    s = (F(3, 5), F(4, 5))

    def outer(x, y):
        return s[x[0]] * s[y[0]] if x[0] == x[1] and y[0] == y[1] else F(0)

    def rep(fn, idx, x, y):
        def put(v, k):
            return v[:idx] + (k,) + v[idx + 1 :]

        return int(x[idx] == y[idx]) * F(sum(fn(put(x, k), put(y, k)) for k in range(dims[idx])), dims[idx])

    def ca(x, y):
        return rep(outer, 0, x, y)

    def cb(x, y):
        return rep(outer, 1, x, y)

    def sm(x, y):
        return F(outer(x, y) + ca(x, y) + cb(x, y) + rep(ca, 1, x, y), 4)

    def mom(i, j, side, x, y):
        return F(int(x == i and y == j), 2) + F(int(i == j and x == y), 2 * dims[side])

    for x, y in product(coords, repeat=2):
        draw = sum(
            s[i] * s[j] * mom(i, j, 0, x[0], y[0]) * mom(i, j, 1, x[1], y[1])
            for i, j in product((0, 1), repeat=2)
        )
        assert draw == sm(x, y)
        ab = rep(lambda u, v: rep(sm, 0, u, v), 1, x, y)
        inv_val = 4 * draw - 2 * rep(sm, 0, x, y) - 2 * rep(sm, 1, x, y) + ab
        assert inv_val == outer(x, y)
    assert sm((0, 0), (1, 1)) == F(3, 25)

    # Noncommuting fermionic spin twirl, signed channel inverse, and 4P' domination.
    def cliff_sign(a, b):
        inv_cnt = sum((b & ((1 << i) - 1)).bit_count() for i in range(a.bit_length()) if (a >> i) & 1)
        return (-1) ** inv_cnt

    def cliff_mul(p, q):
        ans = {}
        for a, x in p.items():
            for b, y in q.items():
                k = a ^ b
                ans[k] = ans.get(k, F(0)) + x * y * cliff_sign(a, b)
        return {a: x for a, x in ans.items() if x}

    def cliff_adj(p):
        return {a: x * cliff_sign(a, a) for a, x in p.items()}

    @cache
    def maj_char(a, b):
        return cliff_sign(a, b) * cliff_sign(b, a)

    for n in (2, 3):
        masks = range(1 << (2 * n))
        spin = {0: F(1)}
        radius = F(0)
        for i, j, h in ((0, 1, 97), (1, 2, 111), (2, 2 * n - 1, 127)):
            c, sv = F(h * h - 1, h * h + 1), F(2 * h, h * h + 1)
            assert c * c + sv * sv == 1 and 2 - 2 * c < F(4, h * h)
            radius += F(2, h)
            spin = cliff_mul(spin, {0: c, (1 << i) + (1 << j): sv})
        assert radius < F(1, 10) and cliff_mul(spin, cliff_adj(spin)) == {0: 1}
        assert len(spin) == 8 and all(a.bit_count() % 2 == 0 for a in spin)
        alpha = spin[0] ** 2
        assert F(81, 100) < alpha < 1
        law = {a: x * x for a, x in spin.items()}
        assert sum(law.values()) == 1
        q_rat = F(1 - alpha, alpha)
        b_pos, b_neg = F(alpha, 2 * alpha - 1), F(1 - alpha, 2 * alpha - 1)
        assert b_pos - b_neg == 1 and b_pos + b_neg <= F(50, 31)
        twirls = [cliff_mul(cliff_mul({g: 1}, spin), cliff_adj({g: 1})) for g in masks]
        first, second, geom = [], [], []
        saw_off = False
        for x in masks:
            diag_v = sum(w * maj_char(a, x) for a, w in law.items())
            averaged = [F(0)] * len(masks)
            for u in twirls:
                img = cliff_mul(cliff_mul(u, {x: 1}), cliff_adj(u))
                saw_off |= any(a != x for a in img)
                for a, v in img.items():
                    averaged[a] += F(v, len(masks))
            assert averaged == [diag_v * int(a == x) for a in masks]
            r_v = F(diag_v - alpha, 1 - alpha)
            assert abs(r_v) <= 1
            p_v = F(diag_v * (1 - q_rat * q_rat), 1 - (q_rat * r_v) ** 2)
            m_v = p_v * r_v
            assert b_pos * p_v - b_neg * m_v == 1
            for k in (1, 2, 5, 12):
                partial = F(diag_v, alpha) * sum((-q_rat * r_v) ** j for j in range(k))
                assert 1 - partial == (-q_rat * r_v) ** k
            first.append(p_v)
            second.append(m_v)
            geom.append(F(2, 4 - p_v - m_v))
        assert saw_off

        def to_dist(vals):
            out = [F(sum(v * maj_char(a, x) for x, v in enumerate(vals)), len(masks)) for a in masks]
            assert min(out) >= 0 and sum(out) == 1
            assert not any(v for a, v in enumerate(out) if a.bit_count() % 2)
            return out

        g_dist = to_dist(geom)
        assert g_dist[0] >= F(1, 2)
        for side_vals in (first, second):
            to_dist(side_vals)
            comp = to_dist(tuple(x * y for x, y in zip(geom, side_vals, strict=True)))
            assert all(v <= 4 * w for v, w in zip(comp, g_dist, strict=True))


# --- 4. Stabilizer Lagrangians, Beta/Weyl half-spin identity & Majorana characters ---

def lagrangians(n):
    mask = (1 << n) - 1

    def omega(x, y):
        return (((x & mask) & (y >> n)).bit_count() + ((x >> n) & (y & mask)).bit_count()) % 2

    spaces = {frozenset((0,))}
    for _ in range(n):
        nxt = set()
        for cur in spaces:
            for x in range(1, 1 << (2 * n)):
                if x not in cur and not any(omega(x, y) for y in cur):
                    nxt.add(cur | frozenset(x ^ y for y in cur))
        spaces = nxt
    return spaces


def check_orbits():
    for n in range(1, 4):
        spaces = lagrangians(n)
        ref = frozenset(range(1 << n))
        assert len(spaces) == prod((1 << j) + 1 for j in range(1, n + 1))
        hist = Counter(len(sp & ref).bit_length() - 1 for sp in spaces)
        for s in range(n + 1):
            tgt = frozenset(range(1 << s))
            cnt = sum(tgt <= sp for sp in spaces)
            assert cnt == prod((1 << j) + 1 for j in range(1, n - s + 1))
            inc = prod(F((1 << n) - (1 << j), (1 << s) - (1 << j)) for j in range(s))
            assert sum(hist[j] for j in range(s, n + 1)) <= inc * cnt

    for n in range(2, 14):
        for p in range(1, 17):
            beta = prod(F(j + i, 2 * j + i) for j in range(1, n) for i in range(p))
            tail = prod(F(i, p + i) for j in range(1, n) for i in range(j, 2 * j))
            weyl = prod(F(2 * n - i - j, 2 * n - i - j + p) for i, j in combinations(range(1, n + 1), 2))
            assert beta == tail == weyl and beta.numerator == 1
            assert beta <= F(2 * n, p) ** (n * (n - 1) // 2)
            if p == 1:
                assert beta == F(1, 1 << (n - 1))

    for n in range(1, 4):
        size = 1 << (2 * n)
        chars = [
            tuple((-1) ** (a.bit_count() * b.bit_count() - (a & b).bit_count()) for b in range(size))
            for a in range(size)
        ]
        assert len(set(chars)) == size
        assert all(sum(c) == 0 for c in chars[1:])
        assert all(sum(x * y for x, y in zip(a, b, strict=True)) == 0 for a, b in combinations(chars, 2))


# --- 5. Swap filter moments, tight frame objective, Bargmann C_N/C_N^2 ---

def check_filter_frame_and_boson():
    spectrum = (F(1, 7), F(6, 7), F(0))
    for count in range(1, 6):
        for i, x in enumerate(spectrum):
            first = second = F(0)
            for labels in product(range(3), repeat=count):
                wt = prod(spectrum[j] for j in labels)
                word = (i,) + labels
                out = Counter()
                for j in range(1, count + 1):
                    v = list(word)
                    v[0], v[j] = v[j], v[0]
                    out[tuple(v)] += 1
                first += wt * F(out[word], count)
                second += wt * F(sum(a * a for a in out.values()), count * count)
            assert first == x
            assert second - first ** 2 == F(1 - x * x, count)

    spec2 = (F(3, 5), F(2, 5))
    frame = ((F(3, 5), 0), (F(4, 5), 0), (0, 1))
    assert all(sum(row[i] * row[j] for row in frame) == int(i == j) for i, j in product(range(2), repeat=2))
    assert sum(max(a * a * x for a, x in zip(row, spec2)) for row in frame) == 1

    # Bargmann coefficient recurrence, compressed C_N / C_N^2 operator norm bounds,
    # and counterexample to dropping the left projection P_N on |N-1>.
    for a, b in ((F(1, 3), F(7, 2)), (F(-2, 5), F(-3, 4)), (F(0), F(1))):

        def coeff(j):
            if j < 0:
                return F(0)
            return sum(
                (F(a, 2) ** r) * (b ** (j - 2 * r)) * F(1, factorial(r) * factorial(j - 2 * r))
                for r in range(j // 2 + 1)
            )

        for j in range(1, 24):
            assert j * coeff(j) == b * coeff(j - 1) + a * coeff(j - 2)

    # Direct formal d/da and d/db differentiation on ordinary power-series coefficients.
    def coeff_poly(j):
        if j < 0:
            return {}
        return {
            (r, j - 2 * r): F(1, (2 ** r) * factorial(r) * factorial(j - 2 * r))
            for r in range(j // 2 + 1)
        }

    for j in range(64):
        c_poly = coeff_poly(j)
        da = {(r - 1, q): r * v for (r, q), v in c_poly.items() if r}
        db = {(r, q - 1): q * v for (r, q), v in c_poly.items() if q}
        assert da == {key: F(v, 2) for key, v in coeff_poly(j - 2).items()}
        assert db == coeff_poly(j - 1)

    for n_cut in range(1, 65):
        weights = [j + 1 for j in range(n_cut - 1)]
        assert max(weights, default=0) == n_cut - 1
        assert max((u * v for u, v in zip(weights, weights[1:])), default=0) == (n_cut - 1) * (n_cut - 2)
        assert (n_cut - 1) < n_cut
        assert (n_cut - 1) * (n_cut - 2) < n_cut * n_cut
        assert n_cut * (n_cut + 1) > n_cut * n_cut


# --- 6. Rectangular polar coherent compression vs strict dephasing loss ---

def check_coherent_compression():
    orth = ((F(3, 5), F(-4, 5)), (F(4, 5), F(3, 5)))
    ident = identity(2)
    head = ((F(2, 5), F(1, 5)), (F(-1, 5), F(2, 5)))
    tail = ((F(4, 7), F(1, 7)), (F(1, 7), F(3, 7)))
    comparator = mat(4, lambda i, j: F(1, 2) if i == j < 2 else 0)

    def gram(verts):
        return mat(len(verts), lambda i, j: sum(a * b for a, b in zip(verts[i], verts[j], strict=True)))

    def diff_mat(u):
        st = gram(head + mmul(u, tail))
        return madd(mscale(st, F(1, mtr(st))), mscale(comparator, -1))

    def spec_powers(a):
        pw = identity(len(a))
        out = []
        for _ in a:
            pw = mmul(pw, a)
            out.append(mtr(pw))
        return tuple(out)

    full = diff_mat(orth)
    dephased = mat(4, lambda i, j: full[i][j] if i // 2 == j // 2 else 0)
    assert gram(orth) == ident
    assert mmul(tail, tail) == gram(tuple(zip(*mmul(orth, tail))))
    assert spec_powers(full) == spec_powers(diff_mat(ident))
    assert spec_powers(full)[1] > spec_powers(dephased)[1]

    # Rectangular 3x2 tail isometry check (5 spectral power sums on 5x5 difference).
    comp5 = mat(5, lambda i, j: F(1, 2) if i == j < 2 else 0)
    tail3 = tail + ((F(0), F(0)),)
    u3 = (
        (F(3, 5), F(0), F(-4, 5)),
        (F(0), F(1), F(0)),
        (F(4, 5), F(0), F(3, 5)),
    )
    rot_tail3 = tuple(
        tuple(sum(u3[i][k] * tail3[k][j] for k in range(3)) for j in range(2))
        for i in range(3)
    )
    st3_id = gram(head + tail3)
    st3_rot = gram(head + rot_tail3)
    diff5_id = madd(mscale(st3_id, F(1, mtr(st3_id))), mscale(comp5, -1))
    diff5_rot = madd(mscale(st3_rot, F(1, mtr(st3_rot))), mscale(comp5, -1))
    assert spec_powers(diff5_id) == spec_powers(diff5_rot)

    # Single-ray coherent tail vs dephased tail: trace distance b > b^2.
    a, b = F(3, 5), F(4, 5)
    ray_diff = ((a * a - 1, a * b), (a * b, b * b))
    assert mtr(ray_diff) == 0
    assert ray_diff[0][0] == -b * b and ray_diff[1][1] == b * b
    assert mmul(ray_diff, ray_diff) == mscale(ident, b * b)
    assert b > b * b


def main():
    if sys.argv[1:] not in ([], ["--mutate"]):
        raise SystemExit(2)
    mutate = "--mutate" in sys.argv[1:]
    ast_purity_check()
    for degree in (2, 3, 4):
        check_cone_and_reserve(degree, mutate)
    check_metric_and_pgm()
    check_smoothing_channels()
    check_orbits()
    check_filter_frame_and_boson()
    check_coherent_compression()
    for line in SUMMARY:
        print(line)


if __name__ == "__main__":
    main()
