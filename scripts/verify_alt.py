"""Standalone exact-arithmetic verification script for the disproof of
Campbell, Geelen, and Kroeker, Conjecture 2.6 (arXiv:2310.02826v2).

Uses exact integer and Fraction arithmetic throughout (zero floating-point reliance).
Verifies all three counterexample families (Theorems 1, 2, 3 in PROOF.md):
  - Family A: PG(d, q) (+) U_{2, n} (rank d+3 >= 6, all flat ranks 3 <= k <= d)
  - Family B: T_r(M(S(3, q+1, q^m+1)) (+) U_{t, t}) (rank r >= 6, avg_L = max_L = 2,
              3-connected for t = r-2, 4-connected for t = r-1)
  - Family C: PG(d, q) U E_ext inside PG(d, q^m) (rank d+1 >= 4, 3-connected,
              F_{q^m}-representable, min_P = q+2)
"""

from fractions import Fraction
from itertools import combinations, product
import galois
import numpy as np


def q_binom(n: int, k: int, q: int) -> int:
    """Exact Gaussian binomial coefficient [n choose k]_q."""
    if k < 0 or k > n:
        return 0
    num = 1
    den = 1
    for i in range(k):
        num *= (q ** (n - i) - 1)
        den *= (q ** (i + 1) - 1)
    assert num % den == 0
    return num // den


def gf_rank_prime(rows_list, dim: int, q: int) -> int:
    """Exact Gaussian elimination rank over prime field GF(q)."""
    if not rows_list:
        return 0
    rows = [list(v) for v in rows_list]
    r = 0
    for col in range(dim):
        piv = None
        for i in range(r, len(rows)):
            if rows[i][col] % q != 0:
                piv = i
                break
        if piv is None:
            continue
        rows[r], rows[piv] = rows[piv], rows[r]
        inv = pow(rows[r][col], -1, q)
        rows[r] = [(x * inv) % q for x in rows[r]]
        for i in range(len(rows)):
            if i != r and rows[i][col] != 0:
                f = rows[i][col]
                rows[i] = [(rows[i][j] - f * rows[r][j]) % q for j in range(dim)]
        r += 1
    return r


def pg_points_prime(d: int, q: int):
    """All projective points of PG(d, q) for prime q."""
    pts = []
    seen = set()
    for v in product(range(q), repeat=d + 1):
        if all(x == 0 for x in v):
            continue
        for x in v:
            if x != 0:
                inv = pow(x, -1, q)
                v = tuple((y * inv) % q for y in v)
                break
        if v not in seen:
            seen.add(v)
            pts.append(v)
    return pts


# ---------------------------------------------------------------------------
# Family A: PG(d, q) (+) U_{2, n}
# ---------------------------------------------------------------------------

def verify_family_a_bruteforce(d: int, q: int, n: int, check_rank4: bool = False) -> None:
    pts = pg_points_prime(d, q)
    N = len(pts)
    assert N == q_binom(d + 1, 1, q)
    E = list(range(N + n))

    def r_M(S) -> int:
        S_A = [pts[x] for x in S if x < N]
        S_B = sum(1 for x in S if x >= N)
        return gf_rank_prime(S_A, d + 1, q) + min(2, S_B)

    assert r_M([]) == 0
    for e in E:
        assert r_M([e]) == 1
    for e, f in combinations(E, 2):
        assert r_M([e, f]) == 2
    assert r_M(E) == d + 3

    def closure(S):
        rs = r_M(S)
        Sset = set(S)
        return frozenset(e for e in E if e in Sset or r_M(Sset | {e}) == rs)

    lines = {closure(pair) for pair in combinations(E, 2)}
    planes = {closure(tr) for tr in combinations(E, 3) if r_M(tr) == 3}

    L0 = q_binom(d + 1, 2, q)
    P0 = q_binom(d + 1, 3, q)

    assert len(lines) == N * n + L0 + 1
    assert sum(len(L) for L in lines) == (2 * N + 1) * n + L0 * (q + 1)
    assert len(planes) == P0 + L0 * n + N
    assert sum(len(P) for P in planes) == P0 * (q * q + q + 1) + L0 * n * (q + 2) + N * (n + 1)

    avg_L = Fraction(sum(len(L) for L in lines), len(lines))
    avg_P = Fraction(sum(len(P) for P in planes), len(planes))
    min_P = min(len(P) for P in planes)
    assert min_P == min(q + 2, n + 1)

    if check_rank4 and d >= 4:
        # Check every rank-4 flat has size >= (q^3-1)/(q-1) + 1 when n >= q^2+q+1
        seen_4 = set()
        flats4 = []
        for quad in combinations(E, 4):
            if quad in seen_4:
                continue
            if r_M(quad) == 4:
                F = closure(quad)
                flats4.append(F)
                for q4 in combinations(sorted(F), 4):
                    seen_4.add(q4)
        min_F4 = min(len(F) for F in flats4)
        expected_min_F4 = min(q * q + q + 2, q + 1 + n)
        assert min_F4 == expected_min_F4
        assert len(flats4) == q_binom(d + 1, 4, q) + P0 * n + L0
        print(
            f"[Family A brute-force] PG({d},{q}) (+) U_{{2,{n}}}: rank={d+3}, "
            f"|L|={len(lines)}, avg_L={avg_L}, |P|={len(planes)}, min_P={min_P}, "
            f"avg_P={avg_P}, |F4|={len(flats4)}, min_F4={min_F4}"
        )
    else:
        print(
            f"[Family A brute-force] PG({d},{q}) (+) U_{{2,{n}}}: rank={d+3}, "
            f"|L|={len(lines)}, avg_L={avg_L}, |P|={len(planes)}, min_P={min_P}, avg_P={avg_P}"
        )


def verify_family_a_closed_form() -> None:
    """Verify Corollary 1.1 exact Fraction inequalities across ranks and primes."""
    for d in (3, 4, 5, 7):
        r = d + 3
        for q in (2, 3, 5, 11, 23, 53, 101):
            N = q_binom(d + 1, 1, q)
            L0 = q_binom(d + 1, 2, q)
            P0 = q_binom(d + 1, 3, q)
            n = L0 * (q + 1)
            num_L = N * n + L0 + 1
            sum_L = (2 * N + 1) * n + L0 * (q + 1)
            num_P = P0 + L0 * n + N
            sum_P = P0 * (q * q + q + 1) + L0 * n * (q + 2) + N * (n + 1)
            avg_L = Fraction(sum_L, num_L)
            avg_P = Fraction(sum_P, num_P)
            assert avg_L == 2 + Fraction(n + L0 * (q - 1) - 2, num_L)
            assert avg_L < 2 + Fraction(2, N)
            assert avg_L < 3
            assert avg_P > q + 2
    print("[Family A closed-form] Exact Fraction inequalities verified for d in {3,4,5,7}, q up to 101.")


# ---------------------------------------------------------------------------
# Family B: T_r(M(S(3, q+1, q^m+1)) (+) U_{t, t})
# ---------------------------------------------------------------------------

def build_miquelian_circles(q: int, m: int):
    """Exact Steiner 3-design S(3, q+1, q^m+1) via PGL_2(F_{q^m}) on P^1(F_{q^m})."""
    GF_big = galois.GF(q ** m)
    subfield = {int(x) for x in GF_big.elements if x ** q == x}
    assert len(subfield) == q

    INF = q ** m
    v = q ** m + 1
    pts = list(range(v))

    def circle_from_triple(a: int, b: int, c: int):
        res = set()
        if c == INF:
            fa, fb = GF_big(a), GF_big(b)
            for t in subfield:
                res.add(int((fb - fa) * GF_big(t) + fa))
            res.add(INF)
        elif a == INF:
            fb, fc = GF_big(b), GF_big(c)
            res.add(INF)
            for t in subfield:
                if t != 0:
                    ft = GF_big(t)
                    res.add(int((fc * ft + (fb - fc)) / ft))
            res.add(c)
        elif b == INF:
            fa, fc = GF_big(a), GF_big(c)
            for t in subfield:
                if t == 1:
                    res.add(INF)
                else:
                    ft = GF_big(t)
                    res.add(int((fc * ft - fa) / (ft - GF_big(1))))
            res.add(c)
        else:
            fa, fb, fc = GF_big(a), GF_big(b), GF_big(c)
            for t in subfield:
                ft = GF_big(t)
                num = fc * (fb - fa) * ft + fa * (fc - fb)
                den = (fb - fa) * ft + (fc - fb)
                res.add(INF if int(den) == 0 else int(num / den))
            res.add(c)
        assert len(res) == q + 1
        assert a in res and b in res and c in res
        return frozenset(res)

    triple_to_circle = {}
    circles = set()
    for a, b, c in combinations(pts, 3):
        if (a, b, c) in triple_to_circle:
            continue
        C = circle_from_triple(a, b, c)
        circles.add(C)
        for tr in combinations(sorted(C), 3):
            assert tr not in triple_to_circle
            triple_to_circle[tr] = C

    expected_A = (v * (v - 1) * (v - 2)) // ((q + 1) * q * (q - 1))
    assert len(circles) == expected_A
    assert len(triple_to_circle) == (v * (v - 1) * (v - 2)) // 6
    circles_list = list(circles)
    for i in range(len(circles_list)):
        for j in range(i + 1, len(circles_list)):
            assert len(circles_list[i] & circles_list[j]) <= 2
    return v, circles, triple_to_circle


def verify_family_b_bruteforce(q: int, m: int, r: int, t: int, check_connectivity: bool = False) -> None:
    v, circles, triple_to_circle = build_miquelian_circles(q, m)
    E_total = v + t
    X = set(range(v))
    W = set(range(v, v + t))

    def r_M1(S_X) -> int:
        sz = len(S_X)
        if sz <= 3:
            return sz
        s_sorted = sorted(S_X)
        C = triple_to_circle[(s_sorted[0], s_sorted[1], s_sorted[2])]
        return 3 if S_X.issubset(C) else 4

    def r_M(S) -> int:
        return min(r, r_M1(S & X) + len(S & W))

    assert r_M(set(range(E_total))) == r
    for e in range(E_total):
        assert r_M({e}) == 1
    for a, b in combinations(range(E_total), 2):
        assert r_M({a, b}) == 2
    for a, b, c in combinations(range(E_total), 3):
        assert r_M({a, b, c}) == 3

    def closure(S):
        rs = r_M(S)
        return frozenset(e for e in range(E_total) if e in S or r_M(S | {e}) == rs)

    lines = {closure({a, b}) for a, b in combinations(range(E_total), 2)}
    assert len(lines) == E_total * (E_total - 1) // 2
    assert all(len(L) == 2 for L in lines)
    avg_L = Fraction(sum(len(L) for L in lines), len(lines))
    assert avg_L == 2

    planes = set()
    seen_triples = set()
    for tr in combinations(range(E_total), 3):
        if tr in seen_triples:
            continue
        P = closure(set(tr))
        planes.add(P)
        for tr2 in combinations(sorted(P), 3):
            seen_triples.add(tr2)

    A = len(circles)
    B = (v * (v - 1) // 2) * t + v * (t * (t - 1) // 2) + (t * (t - 1) * (t - 2) // 6)
    assert len(planes) == A + B
    assert sum(len(P) for P in planes) == A * (q + 1) + 3 * B
    avg_P = Fraction(sum(len(P) for P in planes), len(planes))
    assert avg_P == 3 + Fraction(A * (q - 2), A + B)

    conn_msg = ""
    if check_connectivity:
        # Exhaustively verify Tutte k-connectivity over ALL 2^(E_total-1) - 1 bipartitions
        circle_masks = []
        for C in circles:
            mask = 0
            for x in C:
                mask |= (1 << x)
            circle_masks.append(mask)
        # Precompute r_M1 for all subsets of X (size 2^v = 1024 for v = 10)
        assert v <= 12
        r1_tab = [0] * (1 << v)
        for mask in range(1, 1 << v):
            pc = mask.bit_count()
            if pc <= 3:
                r1_tab[mask] = pc
            else:
                r1_tab[mask] = 4
        for cm in circle_masks:
            # Every submask of cm with popcount >= 4 has rank 3
            sub = cm
            while sub:
                if sub.bit_count() >= 4:
                    r1_tab[sub] = 3
                sub = (sub - 1) & cm

        # Check all matroid rank axioms (R1, R2/unit-increment, and R3 local submodularity) on M1 exhaustively for v = 10
        for mask in range(1 << v):
            rm = r1_tab[mask]
            assert 0 <= rm <= mask.bit_count()
            missing = [e for e in range(v) if not (mask & (1 << e))]
            for e in missing:
                diff = r1_tab[mask | (1 << e)] - rm
                assert diff in (0, 1)
            for idx_e in range(len(missing)):
                e = missing[idx_e]
                re = r1_tab[mask | (1 << e)]
                for idx_f in range(idx_e + 1, len(missing)):
                    f = missing[idx_f]
                    assert r1_tab[mask | (1 << e) | (1 << f)] + rm <= re + r1_tab[mask | (1 << f)]

        full_X = (1 << v) - 1
        full_W = ((1 << t) - 1) << v
        full_E = (1 << E_total) - 1

        def fast_rM(mask: int) -> int:
            r1 = r1_tab[mask & full_X]
            rw = ((mask & full_W) >> v).bit_count()
            return r if r1 + rw >= r else r1 + rw

        min_sep = {1: 99, 2: 99, 3: 99}
        for mask in range(1, 1 << (E_total - 1)):
            comp = full_E ^ mask
            ca = mask.bit_count()
            cb = comp.bit_count()
            sep = fast_rM(mask) + fast_rM(comp) - r
            for j in (1, 2, 3):
                if ca >= j and cb >= j:
                    if sep < min_sep[j]:
                        min_sep[j] = sep

        is_3conn = (min_sep[1] >= 1) and (min_sep[2] >= 2)
        is_4conn = is_3conn and (min_sep[3] >= 3)
        if t == r - 4:
            assert not is_3conn
        if t == r - 2:
            assert is_3conn and not is_4conn
        if t == r - 1:
            assert is_3conn and is_4conn
        conn_msg = f", exhaustive_3conn={is_3conn}, exhaustive_4conn={is_4conn}"

    print(
        f"[Family B brute-force] T_{r}(S(3,{q+1},{v}) (+) U_{{{t},{t}}}): rank={r}, |E|={E_total}, "
        f"max_L=2, avg_L={avg_L}, |P|={len(planes)} (A={A}, B={B}), avg_P={avg_P}{conn_msg}"
    )


def verify_family_b_closed_form() -> None:
    """Verify Theorem 2(4) exact Fraction bounds for m=4 across ranks r >= 6 and primes q >= r."""
    for r in (6, 7, 8, 10):
        for t in (r - 4, r - 2, r - 1):
            for q in (11, 23, 53, 101):
                assert q >= r
                v = q ** 4 + 1
                A = (v * (q ** 4) * (q ** 4 - 1)) // ((q + 1) * q * (q - 1))
                assert A == (q ** 3) * (q ** 4 + 1) * (q ** 2 + 1)
                B = (v * (v - 1) // 2) * t + v * (t * (t - 1) // 2) + (t * (t - 1) * (t - 2) // 6)
                assert B < A
                avg_P = 3 + Fraction(A * (q - 2), A + B)
                assert avg_P > Fraction(q + 4, 2)
    print("[Family B closed-form] Exact Fraction inequalities verified for r in {6,7,8,10}, t in {r-4,r-2,r-1}, q up to 101.")


# ---------------------------------------------------------------------------
# Family C: PG(d, q) U E_ext inside PG(d, q^m)
# ---------------------------------------------------------------------------

def verify_family_c_gf2_ext_fast(d: int, m: int, n: int) -> None:
    """Fast exact brute-force flat enumeration for PG(d, 2) U E_ext inside PG(d, 2^m)."""
    q = 2
    GF_big = galois.GF(q ** m)
    # Build integer addition/multiplication/inverse tables for GF(2^m)
    sz = q ** m
    add_t = [[int(GF_big(a) + GF_big(b)) for b in range(sz)] for a in range(sz)]
    mul_t = [[int(GF_big(a) * GF_big(b)) for b in range(sz)] for a in range(sz)]
    inv_t = [0] + [int(GF_big(a) ** (-1)) for a in range(1, sz)]

    # PG(d, 2) points (nonzero binary vectors)
    base_pts = [v for v in product((0, 1), repeat=d + 1) if any(v)]
    N = len(base_pts)
    assert N == (1 << (d + 1)) - 1
    ext_elems = [x for x in range(2, sz)]  # elements of F_{2^m} \ F_2
    assert n <= len(ext_elems)
    ext_pts = [tuple([1, ext_elems[i]] + [0] * (d - 1)) for i in range(n)]
    pts = base_pts + ext_pts
    total = N + n

    # Fast exact rank & closure via reduced row echelon form over GF(2^m)
    def rref_span_key(vec_list):
        """Return canonical RREF basis tuple (row-reduced) of span of vec_list."""
        rows = [list(v) for v in vec_list]
        r = 0
        piv_cols = []
        for col in range(d + 1):
            piv = None
            for i in range(r, len(rows)):
                if rows[i][col] != 0:
                    piv = i
                    break
            if piv is None:
                continue
            rows[r], rows[piv] = rows[piv], rows[r]
            inv = inv_t[rows[r][col]]
            if inv != 1:
                rows[r] = [mul_t[x][inv] for x in rows[r]]
            for i in range(len(rows)):
                if i != r and rows[i][col] != 0:
                    f = rows[i][col]
                    rows[i] = [add_t[rows[i][j]][mul_t[f][rows[r][j]]] for j in range(d + 1)]
            piv_cols.append(col)
            r += 1
        return tuple(tuple(rows[i]) for i in range(r)), piv_cols

    full_basis, _ = rref_span_key(pts)
    assert len(full_basis) == d + 1

    # Enumerate ALL lines via canonical RREF of pairs!
    line_map = {}
    for i in range(total):
        for j in range(i + 1, total):
            key, _ = rref_span_key((pts[i], pts[j]))
            assert len(key) == 2  # simple!
            if key not in line_map:
                line_map[key] = set()
            line_map[key].add(i)
            line_map[key].add(j)

    lines = list(line_map.values())
    L0_cnt = q_binom(d + 1, 2, q)
    N_prime = N - (q + 1)
    assert len(lines) == N_prime * n + L0_cnt
    assert sum(len(L) for L in lines) == (2 * N_prime + 1) * n + L0_cnt * (q + 1)

    # Enumerate ALL planes via canonical RREF of (line, external point) pairs!
    # Wait: every plane is spanned by some line L and a point k not in L — and to be 100%
    # brute-force, we iterate over all (line, point) or all triples and build the exact flat set.
    # For d=5, |lines|=771, total=65 => only 771*65 = 50,115 pairs (instant!).
    plane_map = {}
    for L in lines:
        L_list = sorted(L)
        p0, p1 = pts[L_list[0]], pts[L_list[1]]
        for k in range(total):
            if k in L:
                continue
            key, _ = rref_span_key((p0, p1, pts[k]))
            if len(key) == 3:
                if key not in plane_map:
                    plane_map[key] = set(L)
                plane_map[key].add(k)
                plane_map[key].update(L)

    # Double-check every plane is genuinely closed (no external point lies in its span)
    for key, P in plane_map.items():
        # Verify membership of all points in P and non-membership of all points outside P
        b0, b1, b2 = key
        # Pivot columns are first nonzero of each row
        pivs = [next(c for c, val in enumerate(row) if val != 0) for row in key]
        for idx_pt in range(total):
            v = pts[idx_pt]
            c0, c1, c2 = v[pivs[0]], v[pivs[1]], v[pivs[2]]
            in_span = True
            for col in range(d + 1):
                val = add_t[add_t[mul_t[c0][b0[col]]][mul_t[c1][b1[col]]]][mul_t[c2][b2[col]]]
                if val != v[col]:
                    in_span = False
                    break
            assert in_span == (idx_pt in P)

    planes = list(plane_map.values())
    P0_cnt = q_binom(d + 1, 3, q)
    t1_cnt = q_binom(d - 1, 1, q)
    t2_cnt = P0_cnt - t1_cnt
    lines_hitting_L0 = 1 + (q + 1) * (q_binom(d, 1, q) - 1)
    skew_lines = L0_cnt - lines_hitting_L0
    assert skew_lines == (q ** 4) * q_binom(d - 1, 2, q)

    assert len(planes) == t1_cnt + t2_cnt + skew_lines * n
    assert sum(len(P) for P in planes) == (
        t1_cnt * (q * q + q + 1 + n) + t2_cnt * (q * q + q + 1) + skew_lines * n * (q + 2)
    )
    min_P = min(len(P) for P in planes)
    assert min_P == q + 2
    avg_L = Fraction(sum(len(L) for L in lines), len(lines))
    avg_P = Fraction(sum(len(P) for P in planes), len(planes))
    print(
        f"[Family C brute-force] PG({d},2) U {n} pts in PG({d},{2**m}): rank={d+1}, |E|={total}, "
        f"|L|={len(lines)}, avg_L={avg_L}, |P|={len(planes)}, min_P={min_P}, avg_P={avg_P}"
    )


def verify_family_c_closed_form() -> None:
    """Verify Theorem 3(4) exact Fraction bounds across ranks r >= 6 and primes q."""
    for d in (3, 5, 6, 8):
        for q in (2, 3, 5, 11, 23, 53, 101):
            N = q_binom(d + 1, 1, q)
            N_prime = N - (q + 1)
            L0_cnt = q_binom(d + 1, 2, q)
            P0_cnt = q_binom(d + 1, 3, q)
            t1 = q_binom(d - 1, 1, q)
            t2 = P0_cnt - t1
            skew = L0_cnt - 1 - (q + 1) * (q_binom(d, 1, q) - 1)
            assert skew == (q ** 4) * q_binom(d - 1, 2, q)
            n = L0_cnt * (q + 1)
            num_L = N_prime * n + L0_cnt
            sum_L = (2 * N_prime + 1) * n + L0_cnt * (q + 1)
            num_P = t1 + t2 + skew * n
            sum_P = t1 * (q * q + q + 1 + n) + t2 * (q * q + q + 1) + skew * n * (q + 2)
            avg_L = Fraction(sum_L, num_L)
            avg_P = Fraction(sum_P, num_P)
            assert avg_L == 2 + Fraction(n + L0_cnt * (q - 1), num_L)
            assert avg_L < 2 + Fraction(2, N_prime)
            assert avg_L < 3
            assert avg_P > q + 2
    print("[Family C closed-form] Exact Fraction inequalities verified for d in {3,5,6,8}, q up to 101.")


if __name__ == "__main__":
    print("=== 1. FAMILY A: PG(d, q) (+) U_{2, n} ===")
    verify_family_a_bruteforce(3, 2, 10)
    verify_family_a_bruteforce(3, 3, 5)
    verify_family_a_bruteforce(4, 2, 5, check_rank4=True)
    verify_family_a_closed_form()

    print("\n=== 2. FAMILY B: T_r(M(S(3, q+1, q^m+1)) (+) U_{t, t}) ===")
    verify_family_b_bruteforce(3, 2, 6, 2, check_connectivity=True)
    verify_family_b_bruteforce(3, 2, 6, 4, check_connectivity=True)
    verify_family_b_bruteforce(3, 2, 6, 5, check_connectivity=True)
    verify_family_b_bruteforce(3, 3, 6, 2, check_connectivity=False)
    verify_family_b_bruteforce(3, 3, 6, 4, check_connectivity=False)
    verify_family_b_bruteforce(3, 3, 6, 5, check_connectivity=False)
    verify_family_b_closed_form()

    print("\n=== 3. FAMILY C: PG(d, q) U E_ext inside PG(d, q^m) ===")
    verify_family_c_gf2_ext_fast(3, 2, 2)
    verify_family_c_gf2_ext_fast(3, 3, 6)
    verify_family_c_gf2_ext_fast(4, 2, 2)
    verify_family_c_gf2_ext_fast(5, 2, 2)  # rank 6!
    verify_family_c_closed_form()

    print("\nALL EXACT-ARITHMETIC VERIFICATIONS PASSED (EXIT 0).")
