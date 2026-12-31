#!/usr/bin/env python3
"""Self-contained finite checks for the record / Gaussian testing theorem.

Exact checks (rational or integer arithmetic) and linear programs at four radii,
each certified by exact rational bounds from both sides, test part (A) and the
combinatorial lemmas used for (B) and (C).  The seeded simulation only illustrates
the predicted transition: it certifies no limit.  Exit status 0 iff every check passes.
"""
import itertools
import json
import math
import sys
import time
from fractions import Fraction as F
from pathlib import Path

import numpy as np
from scipy.optimize import linprog
from scipy.sparse import coo_matrix
from scipy.special import ive, ndtr, ndtri

START = time.time()
FAILS = []
OUT = {}


def check(name, ok, info=""):
    print(("PASS " if ok else "FAIL ") + name + ("  " + info if info else ""), flush=True)
    if not ok:
        FAILS.append(name)


# ------------------------------------------------ 1. exact check of part (A)
def cond_sign_mean(T):
    """theta*tanh(T*atanh(theta)) at theta=1/2, exactly."""
    p = F(3) ** T
    return F(1, 2) * (p - 1) / (p + 1)


def part_A(r, alpha=F(1, 10), n=3):
    nu = {1: (1 - F(1, r**3)) / 2, 2: (1 - F(1, r**3)) / 2, r: F(1, r**3)}
    mean_R = sum(a * q for a, q in nu.items())
    outs = [(s, a) for s in (-1, 1) for a in nu]
    recs, P, Q, short, mix = [], [], [], [], []
    pasts = {}
    mean_ok = True
    crash_mass = F(0)

    def walk(s0, hist, p, q, sp, prod):
        nonlocal mean_ok
        t = len(hist)
        if t == n:
            recs.append((s0, hist)); P.append(p); Q.append(q)
            short.append(min(F(1), sp)); mix.append(1 - prod)
            return
        signs = [s0] + [s for s, _ in hist]
        w = signs[-1]
        T = sum(signs[i + 1] for i in range(t) if signs[i] == w)
        d = cond_sign_mean(T)
        c = mean_R * abs(d)
        pt = c / (r + c)
        crash = (-1 if d > 0 else 1, r)
        pasts.setdefault((s0, hist), len(pasts))
        m1 = F(0)
        for (s, a) in outs:
            k = (1 + s * d) / 2 * nu[a]
            kq = (1 - pt) * k + (pt if (s, a) == crash and d != 0 else 0)
            m1 += s * a * kq
            walk(s0, hist + ((s, a),), p * k, q * kq, sp + pt, prod * (1 - pt))
        mean_ok = mean_ok and m1 == 0

    for s0 in (-1, 1):
        walk(s0, (), F(1, 2), F(1, 2), F(0), F(1))
    assert sum(P) == 1 and sum(Q) == 1 and len(recs) == 2 * 6**n
    tv = sum(abs(a - b) for a, b in zip(P, Q)) / 2
    exp_short = sum(a * b for a, b in zip(P, short))
    exp_mix = sum(a * b for a, b in zip(P, mix))
    dominates = all(q >= (1 - e) * p for p, q, e in zip(P, Q, mix))

    nr, ny = len(recs), len(pasts)
    ri, ci, val = [], [], []
    for i, (s0, hist) in enumerate(recs):
        ri.append(i); ci.append(i); val.append(1.0)
        for t in range(n):
            ri.append(i); ci.append(nr + pasts[(s0, hist[:t])])
            val.append(-float(hist[t][0] * hist[t][1]))
    A = coo_matrix((val, (ri, ci)), shape=(nr, nr + ny)).tocsr()
    cost = np.concatenate([-np.array([float(p) for p in P]), np.zeros(ny)])
    res = linprog(cost, A_ub=A, b_ub=np.full(nr, float(alpha)),
                  bounds=[(0, 1)] * nr + [(None, None)] * ny, method="highs-ds",
                  options={"time_limit": 20, "presolve": False,
                           "primal_feasibility_tolerance": 1e-10,
                           "dual_feasibility_tolerance": 1e-10})
    assert res.status == 0, res.message

    # Exact rational primal lower bound: feasible predictable bets y_p giving 0 <= phi_i <= g_i
    y_rat = [F(float(v)).limit_denominator(10**12) for v in res.x[nr:]]
    g_vals = [alpha + sum(y_rat[pasts[(s0, hist[:t])]] * (hist[t][0] * hist[t][1])
                          for t in range(n))
              for s0, hist in recs]
    min_g = min(g_vals)
    if min_g < 0:
        scale = alpha / (alpha - min_g)
        g_vals = [alpha + scale * (gv - alpha) for gv in g_vals]
    assert all(gv >= 0 for gv in g_vals)
    lp_lb = sum(P[i] * min(F(1), g_vals[i]) for i in range(nr))

    # Exact rational dual upper bound: exact martingale law Q_dual and multiplier c >= 0
    q_raw = np.maximum(0.0, -res.ineqlin.marginals)
    by_node = {}
    for i, (s0, hist) in enumerate(recs):
        cur = float(q_raw[i])
        for t in range(n - 1, -1, -1):
            node = (s0, hist[:t])
            by_node.setdefault(node, {})
            by_node[node][hist[t]] = by_node[node].get(hist[t], 0.0) + cur
    ker = {}
    for node, ch in by_node.items():
        w = {k: F(v).limit_denominator(10**12) for k, v in ch.items()}
        pos = sum(a * val for (s, a), val in w.items() if s == 1)
        neg = sum(a * val for (s, a), val in w.items() if s == -1)
        if pos > 0 and neg > 0:
            w2 = {(s, a): (val * neg if s == 1 else val * pos) for (s, a), val in w.items()}
            sw2 = sum(w2.values())
            ker[node] = {k: v / sw2 for k, v in w2.items()}
        else:
            ker[node] = {k: F(1, len(outs)) for k in outs}
        assert sum(ker[node].values()) == 1
        assert sum(s * a * val for (s, a), val in ker[node].items()) == 0
    root_w = {s0: F(sum(by_node[(s0, ())].values())).limit_denominator(10**12) for s0 in (-1, 1)}
    root_sum = root_w[1] + root_w[-1]
    root_q = {s0: root_w[s0] / root_sum for s0 in (-1, 1)} if root_sum > 0 else {1: F(1, 2), -1: F(1, 2)}
    Q_dual = []
    for s0, hist in recs:
        qv = root_q[s0]
        for t in range(n):
            qv *= ker[(s0, hist[:t])][hist[t]]
        Q_dual.append(qv)
    assert sum(Q_dual) == 1
    pairs_pq = sorted([(P[i] / Q_dual[i], Q_dual[i], P[i]) for i in range(nr) if Q_dual[i] > 0],
                      reverse=True)
    acc_q, best_c = F(0), F(0)
    for rat, qi, _ in pairs_pq:
        acc_q += qi
        if acc_q >= alpha:
            best_c = rat
            break
    lp_ub = best_c * alpha + sum(max(F(0), P[i] - best_c * Q_dual[i]) for i in range(nr))
    lp_cert_ok = (lp_lb <= lp_ub and (lp_ub - lp_lb) < F(1, 10**7)
                  and f"{float(lp_lb):.6f}" == f"{float(lp_ub):.6f}")

    return dict(r=r, lp=-res.fun, lp_lb=lp_lb, lp_ub=lp_ub, lp_cert_ok=lp_cert_ok,
                bound=float(alpha + exp_short), tv=tv, exp_mix=exp_mix,
                exp_min=exp_short, mean_ok=mean_ok, dominates=dominates)


rows = []
for r in (4, 16, 64, 256):
    a = part_A(r)
    ok = (a["mean_ok"] and a["dominates"] and a["lp_cert_ok"]
          and a["tv"] <= a["exp_mix"] <= a["exp_min"]
          and a["lp_ub"] <= F(1, 10) + a["exp_min"])
    check(f"A: r={r}", ok, f"LP={float(a['lp_lb']):.6f} [{float(a['lp_lb']):.9f},{float(a['lp_ub']):.9f}] "
          f"bound={a['bound']:.6f} TV={float(a['tv']):.6f} E min(1,sum p)={float(a['exp_min']):.6f}")
    rows.append({k: (float(v) if isinstance(v, F) else v) for k, v in a.items()})
OUT["part_A"] = rows
check("A: LP optimum decreases toward alpha in r",
      all(x["lp"] > y["lp"] for x, y in zip(rows, rows[1:])) and rows[-1]["lp"] < 0.11)


# ------------------------------------- 2. combinatorics of the fair word walk
def rank_of(eqs):
    """Rank of the bit equalities x_a = x_b (union-find): probability 2^-rank."""
    par, rk = {}, 0

    def find(x):
        while par.setdefault(x, x) != x:
            x = par[x]
        return x
    for a, b in eqs:
        a, b = find(a), find(b)
        if a != b:
            par[a] = b
            rk += 1
    return rk


def same_word(i, t, m):
    return [(i - m + k, t - m + k) for k in range(m)]


def check_pairs(m, n):
    """Case list of Lemma 3: P(W_i=W_t, W_i'=W_t') for all i<t, i'<t'<=t."""
    allp = [(i, t) for t in range(1, n + 1) for i in range(1, t)]
    for (i, t) in allp:
        if rank_of(same_word(i, t, m)) != m:
            return False
    for (i, t) in allp:
        for (i2, t2) in allp:
            if t2 > t:
                continue
            rk = rank_of(same_word(i, t, m) + same_word(i2, t2, m))
            g, g2, r = t - i, t2 - i2, t - t2
            if r >= m:
                good = rk == 2 * m
            elif g == g2:
                good = rk == m + r
            elif min(g, g2) > 2 * m:
                good = rk == 2 * m
            elif max(g, g2) > 4 * m:
                good = rk == 2 * m
            else:
                good = rk >= m
            if not good:
                return False
    return True


def check_clusters(m, n, k):
    """Lemma 1: k+1 equal words forming c clusters have probability
    D^-k if all gaps exceed m, and at most D^-c otherwise."""
    for pos in itertools.combinations(range(1, n + 1), k + 1):
        eqs = [e for a, b in zip(pos, pos[1:]) for e in same_word(a, b, m)]
        c = 1 + sum(b - a > m for a, b in zip(pos, pos[1:]))
        rk = rank_of(eqs)
        if (c == k + 1 and rk != k * m) or (c <= k and rk < c * m):
            return False
    return True


check("L3: joint coincidence probabilities, m=2, n=24", check_pairs(2, 24))
check("L3: joint coincidence probabilities, m=3, n=17", check_pairs(3, 17))
check("L1: cluster bound, m=2 (3 words, n=20)", check_clusters(2, 20, 2))
check("L1: cluster bound, m=3 (4 words, n=18)", check_clusters(3, 18, 3))


def enumerate_walk(m, n):
    """Exact sums over all 2^(m+n) sign paths."""
    N = 1 << (m + n)
    paths = np.arange(N)
    bits = [(paths >> j) & 1 for j in range(m + n)]          # bits[j] = S_{j+1-m}
    S = [2 * b - 1 for b in bits]
    word = [sum(bits[t + k] << k for k in range(m)) for t in range(n)]
    ET2, pairs = 0, 0
    cross_ok = True
    for t in range(n):
        T = np.zeros(N, dtype=np.int64)
        for i in range(t):
            eq = word[i] == word[t]
            T += S[m + i] * eq
            pairs += int(eq.sum())
        ET2 += int((T * T).sum())
        for j in range(t):
            for i in range(j):
                if t - j > m or j - i > m:
                    eq = (word[i] == word[t]) & (word[j] == word[t])
                    cross_ok &= int((S[m + i] * S[m + j] * eq).sum()) == 0
    return F(ET2, N), F(pairs, N), cross_ok


for m, n in ((1, 9), (2, 9), (3, 9)):
    et2, prs, cross = enumerate_walk(m, n)
    h = F(n * (n - 1), 2 * 2**m)
    check(f"L2: E sum V_t = h, vanishing cross terms, m={m}, n={n}",
          prs == h and cross and abs(et2 - h) <= F(2 * n * m * m, 2**m),
          f"h={h} E sum T_t^2={et2}")


# ----------------------------------------------- 3. Gaussian model identities
def skellam(j, y):
    """P(|U_y|=j), U_y a difference of two Poisson(y/2) variables."""
    return (1 if j == 0 else 2) * ive(j, y)


GX, GW = np.polynomial.legendre.leggauss(200)
GX, GW = (GX + 1) / 2, GW / 2


def clock(j, lam, x=1.0):
    return float(np.sum(GW * x * 2 * j * j / lam * skellam(j, lam * GX * x)))


def s_lambda(lam, zeta, rhotau):
    J = int(12 * math.sqrt(lam) + 40)
    return math.sqrt(sum(max(rhotau - zeta / j, 0) ** 2 * clock(j, lam) for j in range(1, J)))


for lam in (1 / 16, 1.0, 16.0):
    tot = sum(clock(j, lam) for j in range(1, 200))
    check(f"G: clocks sum to one, lambda={lam}", abs(tot - 1) < 1e-10, f"{tot:.12f}")
    tot = sum(clock(j, lam, 0.5) for j in range(1, 200))
    check(f"G: clocks at x=1/2 sum to x^2, lambda={lam}", abs(tot - 0.25) < 1e-10)
check("G: s_lambda joins its end values",
      abs(s_lambda(1e-5, 1, 2) - 1) < 1e-4 and abs(s_lambda(4e4, 1, 2) - 2) < 1e-2,
      f"{s_lambda(1e-5, 1, 2):.6f} (limit 1), {s_lambda(4e4, 1, 2):.6f} (limit 2)")

# ------------------------------- 4. one-step algebra used in (C), in rationals
tilt_ok = True
for r in (4, 16, 64):
    nu = {1: (1 - F(1, r**3)) / 2, 2: (1 - F(1, r**3)) / 2, r: F(1, r**3)}
    v = sum(q * a * a for a, q in nu.items())
    ER = sum(q * a for a, q in nu.items())
    for cut in (2, r):
        keep = {a: int(a <= cut) for a in nu}
        # work with X and S - c X 1{R<=cut}, c chosen orthogonal to X (no square roots)
        c = ER / sum(q * a * a * keep[a] for a, q in nu.items())
        for u, w in itertools.product((F(-1, 9), F(0), F(1, 9)), repeat=2):
            g = {(s, a): u * s * a * keep[a] / cut + w * (s - c * s * a * keep[a]) / (1 + c * cut)
                 for s in (-1, 1) for a in nu}
            m0 = sum(nu[a] / 2 * x for (s, a), x in g.items())
            m1 = sum(nu[a] / 2 * s * a * x for (s, a), x in g.items())
            m2 = sum(nu[a] / 2 * a * a * (1 + x) for (s, a), x in g.items())
            tilt_ok &= (m0 == 0 and m2 == v and abs(m1) <= abs(u) * v / cut
                        and all(1 + x > 0 for x in g.values()))
check("C: odd truncated tilts keep mass and second moment and obey the mean bound", tilt_ok)

rng = np.random.default_rng(7)
worst = -1.0
for _ in range(20000):
    k = rng.integers(2, 5)
    x = rng.normal(size=k) * 10 ** rng.uniform(-1, 1.5, size=k)
    p = rng.dirichlet(np.ones(k))
    kap = rng.uniform(0.01, 0.9)
    m1, m2 = p @ x, p @ x**2
    if abs(m1) > kap * math.sqrt(m2):
        x = x - m1                       # centre: always admissible
        m1, m2 = p @ x, p @ x**2
    worst = max(worst, abs(m1) - kap * (1 + m2) / 2)
check("C: capital increments have nonpositive null mean", worst <= 1e-12, f"max={worst:.3g}")


# ------------------------------------------------- 5. simulated transition
ALPHA = 0.1
REPS = 400


def simulate(m, lam, seed):
    D = 2**m
    n = int(round(lam * D))
    h = n * (n - 1) / (2 * D)
    lo = min(n, h)
    scales = [max(3, int(round(lo**e))) for e in (0.25, 0.5, 1.0)]
    zeta = 1.0
    if 2 * zeta / 0.94 > math.sqrt(h):   # tau <= sqrt(h) is part of the model
        zeta = 0.3
    kappa = zeta / math.sqrt(h)
    # arms: (scale, law), law 0 = alternative, 1 = clipped-drift null; last arm fair
    r = np.repeat(np.array(scales * 2 + [3], float), REPS)
    law = np.repeat([0] * 3 + [1] * 3 + [2], REPS)
    q3 = r**-3
    mean_R = (1 - q3) * 1.5 + r * q3
    v = (1 - q3) * 2.5 + r * r * q3
    sv = np.sqrt(v)
    rho = mean_R / sv
    tau = 2 * zeta / rho
    th = np.sqrt(tau / math.sqrt(h))
    assert (tau <= math.sqrt(h)).all()
    ath = np.arctanh(th)
    dcap = kappa / rho
    s = s_lambda(lam, zeta, 2 * zeta)
    z = ndtri(1 - ALPHA)
    rng = np.random.default_rng(seed)
    R = len(r)
    base = np.arange(R) * D
    tab = np.zeros(R * D, dtype=np.int32)
    word = rng.integers(0, D, size=R)
    cap = np.full(R, ALPHA)
    score = np.full(R, -z * s)
    rem = np.full(R, s * s)
    sump = np.zeros(R); maxloss = np.zeros(R); T2 = np.zeros(R); one = np.zeros(R)
    rh = math.sqrt(h)
    for _ in range(n):
        ix = base + word
        T = tab[ix]
        aT = np.abs(T)
        d = th * np.tanh(T * ath)
        ad = np.abs(d)
        c = mean_R * ad
        sump += c / (r + c)
        T2 += aT * aT
        one += aT == 1
        dd = np.where(law == 0, d, np.where(law == 1, np.clip(d, -dcap, dcap), 0.0))
        S = np.where(rng.random(R) * 2 < 1 + dd, 1, -1)
        U = rng.random(R)
        mag = np.where(U < q3, r, np.where(U < (1 + q3) / 2, 1.0, 2.0))
        # delta hedge of the Gaussian indicator, in realised-information time
        e = 2 * zeta - zeta / np.maximum(aT, 1)
        a = T / rh
        live = (aT > 0) & (rem > 0.02 * s * s)
        rr = np.sqrt(np.maximum(rem, 1e-12))
        beta = np.where(live, np.exp(-0.5 * (score / rr) ** 2) / (math.sqrt(2 * math.pi) * rr) * e * a, 0.0)
        ab = np.abs(beta)
        unit = r / sv + kappa / 2 * (1 + r * r / v)      # worst loss per unit bet
        maxloss = np.maximum(maxloss, ab * unit)
        scale = np.minimum(1.0, cap / np.maximum(ab * unit, 1e-300))
        x = S * mag / sv
        cap = cap + scale * (beta * x - kappa * ab / 2 * (1 + x * x))
        cap = np.maximum(cap, 0.0)                         # rounding only
        inc = np.where(live, e * a, 0.0)
        score += inc * x - kappa * np.abs(inc)
        rem -= inc * inc
        tab[ix] = T + S
        word = ((word << 1) | (S > 0)) & (D - 1)
    phi = np.minimum(1.0, cap).reshape(7, REPS)
    mean, se = phi.mean(1), phi.std(1, ddof=1) / math.sqrt(REPS)
    sump = sump.reshape(7, REPS); maxloss = maxloss.reshape(7, REPS)
    cell = dict(m=m, lam=lam, n=n, h=h, zeta=zeta, gaussian=float(ndtr(ndtri(ALPHA) + s)),
                T2_over_h=float(T2.reshape(7, REPS)[6].mean() / h),
                clock1=float(one.reshape(7, REPS)[6].mean() / h), clock1_limit=clock(1, lam), arms=[])
    for k in range(3):
        mm = np.minimum(1, sump[k])
        cell["arms"].append(dict(
            r=scales[k], sum_p=float(sump[k].mean()), bound_A=float(ALPHA + mm.mean()),
            bound_se=float(mm.std(ddof=1) / math.sqrt(REPS)),
            max_loss=float(maxloss[k].mean()), power=float(mean[k]), power_se=float(se[k]),
            null_size=float(mean[3 + k]), null_se=float(se[3 + k])))
    return cell


cells = []
print("\n  m  n/D  zeta      r   sum p_t  maxloss  power(se)      null size(se)  bound(A)  Gaussian")
jobs = [(m, lam, 1000 * m + int(16 * lam)) for m in (8, 10, 12) for lam in (1 / 16, 1.0, 16.0)]
for m, lam, seed in jobs:
    c = simulate(m, lam, seed)
    cells.append(c)
    for a in c["arms"]:
        print(f"{m:3d} {lam:5.4g} {c['zeta']:4.1f} {a['r']:7d} {a['sum_p']:9.4f} {a['max_loss']:8.3f}"
              f"  {a['power']:.3f}({a['power_se']:.3f})  {a['null_size']:.3f}({a['null_se']:.3f})"
              f"  {min(1, a['bound_A']):.3f}    {c['gaussian']:.3f}", flush=True)
OUT["simulation"] = cells
arms = [a for c in cells for a in c["arms"]]
check("S: capital test never beats the bound in (A) beyond 4 SE",
      all(a["power"] <= a["bound_A"] + 4 * (a["power_se"] + a["bound_se"]) for a in arms))
check("S: size under the clipped-drift null at most alpha + 4 SE",
      all(a["null_size"] <= ALPHA + 4 * a["null_se"] for a in arms))
big = [c for c in cells if c["m"] == 12 and c["lam"] >= 1]
check("S: m=12, n/D>=1: power falls from scale 1/4 to scale 1",
      all(c["arms"][0]["power"] - c["arms"][2]["power"]
          > 4 * (c["arms"][0]["power_se"] + c["arms"][2]["power_se"]) for c in big))
check("S: m=12: information sum T_t^2/h within 0.1 of 1 under fair signs",
      all(abs(c["T2_over_h"] - 1) < 0.1 for c in cells if c["m"] == 12),
      " ".join(f"{c['T2_over_h']:.3f}" for c in cells if c["m"] == 12))
check("S: m=12: first clock within 0.1 of A_1(1) under fair signs",
      all(abs(c["clock1"] - c["clock1_limit"]) < 0.1 for c in cells if c["m"] == 12),
      " ".join(f"{c['clock1']:.3f}/{c['clock1_limit']:.3f}" for c in cells if c["m"] == 12))

if "--write" in sys.argv:
    Path(__file__).parent.joinpath("results.json").write_text(json.dumps(OUT, indent=1))
print(f"\n{'ALL CHECKS PASS' if not FAILS else 'FAILED: ' + '; '.join(FAILS)}  ({time.time() - START:.1f}s)")
sys.exit(1 if FAILS else 0)
