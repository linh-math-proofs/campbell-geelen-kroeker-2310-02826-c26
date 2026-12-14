# Disproof of a Conjecture of Campbell, Geelen, and Kroeker on Average Line-Length and Plane-Size in Matroids

- **Author:** Linh V. H. Le (`Unaffiliated, USA`, ORCID `0009-0009-4743-5806`)
- **Repository:** <https://github.com/linh-math-proofs/campbell-geelen-kroeker-2310-02826-c26>
- **Source problem:** arXiv:2310.02826
- **Zenodo DOI:** <https://doi.org/10.5281/zenodo.25037455>
- **Canonical files:** [`RESEARCH_NOTE.pdf`](RESEARCH_NOTE.pdf) · [`RESEARCH_NOTE.tex`](RESEARCH_NOTE.tex) · [`CITATION.cff`](CITATION.cff)

---
## Abstract

We disprove Conjecture~2.6 of Campbell, Geelen, and Kroeker (*Combinatorica*, 2025), which asked whether bounded average line-length forces bounded average plane-size in simple matroids of rank at least $6$. Extending Ben Lund's rank-$5$ projective-geometry direct-sum construction $\PG(2,p) \oplus U_{2,n}$ reported in that paper, our Lean-verified refutation constructs rank-$6$ simple matroid witnesses $\PG(3,p) \oplus U_{2,m}$ with average line-length at most $3$ and arbitrarily large average plane-size. In this companion research note, we prove broader analytical results mapping the structural boundary across rank, line-length threshold $\alpha_2$, flat rank $k$, and Tutte connectivity, and settling finite-field representability for every threshold $\alpha_2 > 2$ (leaving the finite-field-representable case at $\alpha_2 = 2$ undetermined). First, a general direct-sum dilution principle applied to $\PG(r-k,q) \oplus U_{k-1,n}$ refutes the conjecture for every $\alpha_2 > 2$ and every rank $r \ge 6$ via matroids representable over finite fields, and likewise refutes its higher-dimensional analogue for every flat rank $k \ge 3$ and rank $r \ge 2k - 1$. Second, truncated free extensions of rank-$4$ paving matroids arising from Witt's Miquelian spherical $3$-designs $S(3, q+1, q^3+1)$ refute the conjecture at the exact double boundary $\alpha_2 = 2$ (every line has length $2$) and Tutte $4$-connectivity in every rank $r \ge 6$ (without establishing finite-field representability); this connectivity bound is sharp, as every $5$-connected matroid of rank at least $6$ has every plane of size $3$. Third, adjoining points of $\F_{q^m}\setminus\F_q$ along a single line of $\PG(r-1,q)$ inside $\PG(r-1,q^m)$ yields $3$-connected matroids representable over finite fields that refute the conjecture for every $\alpha_2 > 2$, every rank $r \ge 4$, and every flat rank $3 \le k \le r-1$, attaining the maximum Tutte connectivity compatible with a line of length at least $3$.

## Introduction and Main Results

A classical consequence of Melchior's inequality~\cite{Melchior1941} is that every simple real-representable matroid of rank at least $3$ has average line-length strictly less than $3$; over the complex numbers, Hirzebruch's inequality~\cite{Hirzebruch1983} gives average line-length strictly less than $4$. In~\cite{CampbellGeelenKroeker2025}, Rutger Campbell, Jim Geelen, and Matthew~E. Kroeker extended these bounds to higher-dimensional flats: strengthening Lund's essential-dimension flat-counting theorem~\cite{Lund2018} (and giving an alternative proof via top-heaviness of geometric lattices due to Huh and Wang~\cite{HuhWang2017} and Braden, Huh, Matherne, Proudfoot, and Wang~\cite{BHMPW2026}), they proved that in every simple complex-representable matroid of rank at least $4$ other than a direct sum of two lines, the average plane-size is bounded by an absolute constant, and more generally that in rank at least $2k-1$ the average size of a rank-$k$ flat is bounded by a constant depending only on $k$.

Asking whether representability over $\mathbb{C}$ can be replaced by a purely combinatorial bound on average line-length in arbitrary matroids of sufficiently high rank, Campbell, Geelen, and Kroeker posed the following conjecture (\cite[Section~2, Conjecture~2.6]{CampbellGeelenKroeker2025}; restated open as Conjecture~7.7 in Kroeker's thesis~\cite[p.~67]{Kroeker2025}):

\medskip
\noindent**Conjecture 2.6** (\cite{CampbellGeelenKroeker2025}).
*For every real number $\alpha_2$, there is a real number $\alpha_3$ such that, for any simple matroid $M$ with rank at least $6$, if the average line-length of $M$ is at most $\alpha_2$, then the average plane-size is at most $\alpha_3$.*
\medskip

\noindent Immediately before Conjecture~2.6 they remarked that the statement should extend to higher-dimensional flats in matroids of sufficiently high rank, and immediately after it they credited Ben Lund with the rank-$5$ construction $\PG(2,p) \oplus U_{2,n}$ ($n \gg p$), which has average line-length $< 3$ while every plane has size at least $p + 2$.

Throughout this note, every matroid $M$ is finite on ground set $E(M)$ with rank function $r_M$, closure operator $\cl_M$, and rank $r(M) = r_M(E(M))$. For $k \in \N = \{0,1,2,\dots\}$, write $\cF_k(M) = \{F \subseteq E(M) : \cl_M(F) = F,\, r_M(F) = k\}$ for the set of rank-$k$ flats, with lines $\cL(M) = \cF_2(M)$ and planes $\cP(M) = \cF_3(M)$. Whenever $\cF_k(M) \neq \emptyset$, set
\[
  \avgFlat_k(M) = \frac{1}{|\cF_k(M)|} \sum_{F \in \cF_k(M)} |F|,
\]
with $\avgLine(M) = \avgFlat_2(M)$ and $\avgPlane(M) = \avgFlat_3(M)$. In any simple matroid of rank at least $3$, both $\cL(M)$ and $\cP(M)$ are nonempty, every line has size at least $2$, and every plane has size at least $3$, so $\avgLine(M) \ge 2$ and $\avgPlane(M) \ge 3$. We use Tutte's matroid connectivity~\cite{Tutte1966} (see also~\cite[\S8.1]{Oxley2011}): a partition $(Y,Z)$ of $E(M)$ is a *$j$-separation* ($j \ge 1$) if $|Y| \ge j$, $|Z| \ge j$, and $r_M(Y) + r_M(Z) - r(M) < j$, and $M$ is *$\kappa$-connected* ($\kappa \ge 2$) if it admits no $j$-separation for $1 \le j < \kappa$.

We disprove Conjecture~2.6 completely and map the structural boundary across rank, line-length threshold $\alpha_2$, flat rank $k$, Tutte connectivity, and finite-field representability for every threshold $\alpha_2 > 2$ (leaving the finite-field-representable case at $\alpha_2 = 2$ undetermined by the constructions below).

**Theorem (Disproof and Structural Boundary).** 
Conjecture~2.6 of Campbell, Geelen, and Kroeker~\cite{CampbellGeelenKroeker2025} is false. More precisely:

  
- [\textup{(a)}] *Direct-sum and higher-dimensional refutation:* For every integer $k \ge 3$, every rank $r \ge 2k - 1$, every $\varepsilon > 0$, and every real $\alpha_3$, there exists a finite-field-representable simple matroid $M$ of rank $r$ such that $\avgFlat_j(M) < j + \varepsilon$ simultaneously for all $2 \le j \le k - 1$, while every rank-$k$ flat of $M$ has size strictly greater than $\alpha_3$. In particular, for every $\alpha_2 > 2$ and every $r \ge 6$, Conjecture~2.6 fails among finite-field-representable matroids of rank $r$.
  
- [\textup{(b)}] *Exact double boundary $\alpha_2 = 2$ and $4$-connectivity:* For every rank $r \ge 6$ and every real $\alpha_3$, there exists a $4$-connected simple matroid $M$ of rank $r$ in which every line has length $2$ \textup{(}so $\avgLine(M) = 2$, and the same holds for every restriction of rank at least $2$\textup{)}, while $\avgPlane(M) > \alpha_3$.
  
- [\textup{(c)}] *$3$-connected finite-field-representable refutation:* For every rank $r \ge 4$, every $\alpha_2 > 2$, and every real $\alpha_3$, there exists a $3$-connected, simple, finite-field-representable matroid $M$ of rank $r$ with $\avgLine(M) < \alpha_2$ such that every rank-$k$ flat of $M$ has size strictly greater than $\alpha_3$ simultaneously for all $3 \le k \le r - 1$.
  
- [\textup{(d)}] *Sharpness of Tutte connectivity:* Every $5$-connected matroid of rank at least $6$ is simple and satisfies $\avgPlane(M) = 3$, and every $4$-connected matroid of rank at least $4$ has every line of length $2$. Thus $4$-connectivity in~\textup{(b)} and $3$-connectivity in~\textup{(c)} \textup{(}for any construction containing a line of length at least $3$\textup{)} are both best possible.

\begin{table}[ht]
\centering
\caption{Structural phase diagram for Conjecture~2.6 across rank $r \ge 6$, line-length threshold $\alpha_2 \ge 2$, Tutte connectivity $\kappa$, and finite-field representability (for $\alpha_2 > 2$; the finite-field-representable case at $\alpha_2 = 2$ is undetermined here).}

\footnotesize
\setlength{\tabcolsep}{4.5pt}
\begin{tabular}{@{}lllll@{}}
\toprule
Regime & Construction & $\avgLine$ & $\kappa$ & Status \\
\midrule
$\alpha_2 > 2$, $r \ge 2k - 1$ & $\PG(r-k,q) \oplus U_{k-1,n}$ & $< 2 + \varepsilon$ & $1$ & Fails (\S(sec:direct-sum)) \\
$\alpha_2 > 2$, $\F_{q^m}$-rep., $r \ge 4$ & $\PG(r-1,q) \cup E_{\mathrm{ext}}$ & $< 2 + \varepsilon$ & $3$ (sharp) & Fails (\S(sec:3conn)) \\
$\alpha_2 = 2$, $r \ge 6$ & $T_r(M(S(3,q+1,q^3+1)) \oplus U_{r-1,r-1})$ & $= 2$ (all restr.) & $4$ (sharp) & Fails (\S(sec:alpha2)) \\
$5$-connected, $r \ge 6$ & Any $5$-connected matroid & $= 2$ & $\ge 5$ & Holds ($|P| = 3$, \S(sec:conn)) \\
\bottomrule
\end{tabular}
\end{table}

\noindent**Proof architecture.**
The failure of Conjecture~2.6 stems from two distinct obstructions that are absent over $\mathbb{C}$. First, global average line-length is not preserved by restrictions: adjoining a single large diluting uniform component or extending one line of $\PG(d,q)$ inside $\PG(d,q^m)$ floods the line count with $2$-point cross-lines while forcing every rank-$k$ flat to contain an $\F_q$-subspace of large size. Second, even when every $3$-point line is forbidden ($\alpha_2 = 2$), non-representable rank-$4$ paving matroids built from Steiner $3$-designs can pack $\Theta(q^6)$ planes of size $q+1$ on $q^3 + 1$ points, outnumbering the trivial planes created by a truncated free extension.

Section~(sec:conn) proves the general Tutte connectivity and girth barrier (Proposition~(prop:girth)), establishing Theorem~(thm:main)(d). Section~(sec:direct-sum) isolates the Direct-Sum Dilution Lemma (Lemma~(lem:dilution)) and instantiates it on $\PG(r-k,q) \oplus U_{k-1,n}$ to prove Theorem~(thm:main)(a). Section~(sec:alpha2) combines Witt's Miquelian spherical $3$-designs~\cite{Witt1938}, Hartmanis's paving $3$-partitions~\cite{Hartmanis1959}, and matroid truncation~\cite{Oxley2011} to prove Theorem~(thm:main)(b), also pinpointing why the extension degree $m = 3$ ($v = q^3 + 1$) is the exact threshold past the bounded inversive-plane case $m = 2$. Section~(sec:3conn) proves Theorem~(thm:main)(c) via a short $\F_q$-defining-equation lemma and a basis-pigeonhole argument. All proofs in this note are self-contained and purely analytic; in addition, the rank-$6$ direct-sum refutation $\PG(3,p) \oplus U_{2,m}$ (extending Ben Lund's rank-$5$ construction $\PG(2,p) \oplus U_{2,n}$, with average line-length at most $3$) has been independently computer-checked in Lean.

## Sharp Tutte Connectivity and Girth Barrier

The following elementary barrier explains why $4$-connectivity is the ceiling for any counterexample to Conjecture~2.6 and why $3$-connectivity is the ceiling for any construction containing a $3$-point line.

**Proposition.** 
Let $s \ge 2$ be an integer, and let $M$ be an $(s + 2)$-connected matroid of rank $r \ge 2s$. Then every subset of $E(M)$ of cardinality at most $s + 1$ is independent; in particular, $M$ is simple of girth at least $s + 2$, and every rank-$j$ flat $F \in \cF_j(M)$ with $1 \le j \le s$ has exact cardinality $|F| = j$ \textup{(}so $\avgFlat_j(M) = j$\textup{)}.

**Proof.** 
Suppose for contradiction that $M$ has a dependent subset of size at most $s + 1$, and pick a circuit $C \subseteq E(M)$ of size $m = |C| \le s + 1$, so $m \ge 1$ and $r_M(C) = m - 1$. By submodularity of $r_M$,
\[
  |E(M) \setminus C| \ge r_M(E(M) \setminus C) \ge r - r_M(C) \ge 2s - (m - 1) \ge 2s - s = s \ge m - 1.
\]
If $|E(M) \setminus C| \ge m$, then $(C, E(M) \setminus C)$ has both parts of size at least $m$ and satisfies
\[
  r_M(C) + r_M(E(M) \setminus C) - r \le (m - 1) + r - r = m - 1 < m,
\]
an $m$-separation with $1 \le m \le s + 1 < s + 2$, contradicting $(s + 2)$-connectivity. Otherwise $|E(M) \setminus C| = m - 1$, forcing equality throughout the chain above: $m = s + 1$, $r = 2s$, $r_M(C) = s$, and $|E(M) \setminus C| = s \ge 2$. Then $r_M(E(M) \setminus C) \le |E(M) \setminus C| = s$, so
\[
  r_M(C) + r_M(E(M) \setminus C) - r \le s + s - 2s = 0 < 1,
\]
making $(C, E(M) \setminus C)$ a $1$-separation and again contradicting $(s + 2)$-connectivity.

Hence every subset of size at most $s + 1$ is independent. For $1 \le j \le s$, any flat $F \in \cF_j(M)$ contains a $j$-element basis, so $|F| \ge j$, and cannot contain $j + 1 \le s + 1$ elements (which would form an independent set of rank $j + 1 > j$). Thus $|F| = j$.

Specializing Proposition~(prop:girth) to $s = 3$ and $s = 2$ immediately proves Theorem~(thm:main)(d): every $5$-connected matroid of rank at least $6$ satisfies $\avgPlane(M) = 3$, and every $4$-connected matroid of rank at least $4$ has all lines of length $2$.

## Direct-Sum Dilution and Higher-Dimensional Flats

Recall (see~\cite[\S4.2]{Oxley2011}) that the direct sum $M = M_1 \oplus M_2$ of matroids on disjoint ground sets $E_1, E_2$ has rank function $r_M(S) = r_{M_1}(S \cap E_1) + r_{M_2}(S \cap E_2)$, is simple whenever $M_1$ and $M_2$ are simple, has rank $r(M_1) + r(M_2)$, and satisfies
\[
  \cF_k(M) = \bigsqcup_{k_1 + k_2 = k} \bigl\{F_1 \sqcup F_2 : F_1 \in \cF_{k_1}(M_1),\; F_2 \in \cF_{k_2}(M_2)\bigr\}.
\]
For $0 \le t \le n$, the uniform matroid $U_{t,n}$ on an $n$-element set $E_2$ has rank function $r_{U_{t,n}}(S) = \min(t, |S|)$; for $t \ge 2$ it is simple of rank $t$, its rank-$i$ flats ($0 \le i \le t - 1$) are all $\binom{n}{i}$ subsets of size $i$, its unique rank-$t$ flat is $E_2$, and it has no flats of rank $> t$.

We first isolate the universal mechanism underlying Ben Lund's rank-$5$ construction: *any* lower bound $\ell_{\min}$ on line-lengths in $M_1$ forces every rank-$k$ flat of $M_1 \oplus U_{k-1,n}$ to be large, while $U_{k-1,n}$ simultaneously dilutes every lower-rank flat average down to its free-matroid minimum.

**Lemma (Direct-Sum Dilution Lemma).** 
Let $k \ge 3$ be an integer, and let $M_1$ be a simple matroid of rank $r_1 \ge k$ on $N = |E_1|$ elements such that every line $L \in \cL(M_1)$ satisfies $|L| \ge \ell_{\min}$ \textup{(}with $\ell_{\min} \ge 2$\textup{)}. For any integer $n \ge k - 1$, set $M = M_1 \oplus U_{k-1,n}$, and write $f_i = |\cF_i(M_1)|$ and $s_i = \sum_{F_1 \in \cF_i(M_1)} |F_1|$ \textup{(}so $f_0 = 1$, $s_0 = 0$, $f_1 = s_1 = N$\textup{)}. Then $M$ is a simple matroid of rank $r = r_1 + k - 1 \ge 2k - 1$ satisfying:

  
- [\textup{(1)}] Every rank-$k$ flat $F \in \cF_k(M)$ satisfies $|F| \ge \min(\ell_{\min} + k - 2,\; n + 1)$. Whenever $n \ge \ell_{\min} + k - 2$, every $F \in \cF_k(M)$ has $|F| \ge \ell_{\min} + k - 2$ and $\avgFlat_k(M) > \ell_{\min} + k - 2$.
  
- [\textup{(2)}] For $j = k - 1$,
  \[
    \avgFlat_{k-1}(M) = (k - 1) + \frac{n - (k - 1) + \sum_{i=2}^{k-1} (s_i - i f_i)\binom{n}{k-1-i}}{1 + N\binom{n}{k-2} + \sum_{i=2}^{k-1} f_i\binom{n}{k-1-i}},
  \]
  and for every $2 \le j \le k - 2$ \textup{(}when $k \ge 4$\textup{)},
  \[
    \avgFlat_j(M) = j + \frac{\sum_{i=2}^{j} (s_i - i f_i)\binom{n}{j-i}}{\binom{n}{j} + N\binom{n}{j-1} + \sum_{i=2}^{j} f_i\binom{n}{j-i}}.
  \]
  In particular, for $k = 3$ and $n \ge s_2$ we have $\avgLine(M) < 2 + \frac{2}{N}$, whereas for $k \ge 4$ and fixed $M_1$, $\lim_{n \to \infty} \avgFlat_j(M) = j$ simultaneously for all $2 \le j \le k - 1$.

**Proof.** 
Simplicity and rank $r_1 + k - 1$ are immediate because $U_{k-1,n}$ is simple of rank $k - 1 \ge 2$.

For~(1), let $F = F_1 \sqcup F_2 \in \cF_k(M)$ with $F_1 \in \cF_{k_1}(M_1)$, $F_2 \in \cF_{k_2}(U_{k-1,n})$, and $k_1 + k_2 = k$. Since $k_2 \le k - 1$, we have $k_1 \ge 1$. If $k_1 = 1$, then $k_2 = k - 1$, so $F_1$ is a singleton (by simplicity of $M_1$) and $F_2 = E_2$, giving $|F| = n + 1$; there are $N \ge 1$ such flats, each of size $> \ell_{\min} + k - 2$ when $n \ge \ell_{\min} + k - 2$. If $k_1 \ge 2$, choose a $k_1$-element independent set $\{x_1,\dots,x_{k_1}\} \subseteq F_1$. The line $L = \cl_{M_1}(\{x_1,x_2\}) \subseteq F_1$ has cardinality at least $\ell_{\min}$ and contains none of the $k_1 - 2$ elements $x_3,\dots,x_{k_1}$ (since $\{x_1,x_2,x_t\}$ has rank $3 > 2$). Hence $|F_1| \ge \ell_{\min} + k_1 - 2$. Because $k_2 = k - k_1 \le k - 2$, we have $|F_2| = k - k_1$, so $|F| = |F_1| + |F_2| \ge \ell_{\min} + k - 2$.

For~(2), let $2 \le j \le k - 1$ and decompose $\cF_j(M)$ over $0 \le i \le j$ into $\cF_i(M_1) \times \cF_{j-i}(U_{k-1,n})$. Whenever $j - i \le k - 2$, we have $\cF_{j-i}(U_{k-1,n}) = \binom{E_2}{j-i}$, contributing $f_i \binom{n}{j-i}$ flats whose excess size $|F| - j = |F_1| - i$ sums to $(s_i - i f_i)\binom{n}{j-i}$; this excess vanishes for $i \in \{0, 1\}$. When $j \le k - 2$, every $0 \le i \le j$ falls in this regime. When $j = k - 1$, the single remaining term $i = 0$ is $\{\emptyset\} \times \{E_2\}$, contributing $1$ flat of excess $n - (k - 1)$. Dividing the total excess by $|\cF_j(M)|$ yields both displayed formulas. For $k = 3$ and $n \ge s_2$, the numerator satisfies $n + s_2 - 2f_2 - 2 < 2n$ while the denominator exceeds $Nn$, giving $\avgLine(M) < 2 + 2/N$. For $k \ge 4$ with $M_1$ fixed, the numerator for $j = k - 1$ has degree at most $\max(1, k - 3) = k - 3$ in $n$ against denominator degree $k - 2$ (from $N\binom{n}{k-2}$), while for $2 \le j \le k - 2$ the numerator has degree at most $j - 2$ against denominator degree $j$ (from $\binom{n}{j}$); hence every excess tends to $0$ as $n \to \infty$.

Now instantiate $M_1$ with the projective geometry $\PG(d, q)$ of $1$-dimensional subspaces of $\F_q^{d+1}$ (prime power $q \ge 2$, integer $d \ge 2$). This is a simple $\F_q$-representable matroid of rank $d + 1$ on $N = (q^{d+1}-1)/(q-1)$ points whose rank-$i$ flats are the $\qbinom{d+1}{i}$ subspaces of dimension $i$, each of size $(q^i - 1)/(q - 1)$; in particular $\ell_{\min} = q + 1$.

**Proposition.** 
Let $k \ge 3$ and $r \ge 2k - 1$ be integers, $q \ge 2$ a prime power, and $n \ge k - 1$ an integer. Set $d = r - k \ge k - 1 \ge 2$ and $M = \PG(d, q) \oplus U_{k-1, n}$. Then $M$ is a simple matroid of rank $r$, representable over $\F_{q^m}$ whenever $q^m \ge n$, such that:

  
- [\textup{(1)}] Whenever $n \ge q + k - 1$, every rank-$k$ flat of $M$ has cardinality at least $q + k - 1$ and $\avgFlat_k(M) > q + k - 1$.
  
- [\textup{(2)}] For $k = 3$ and any $r \ge 5$ \textup{(}so $d = r - 3 \ge 2$\textup{)}, choosing $n = \qbinom{d+1}{2}(q + 1)$ gives $\avgLine(M) < 2 + 2/N < 2 + 2/q^d$.
  
- [\textup{(3)}] For every $k \ge 4$, every $r \ge 2k - 1$, every $\varepsilon > 0$, and every $\alpha_3 \in \R$, choosing a prime power $q > \alpha_3$ and sufficiently large $n$ gives $\avgFlat_j(M) < j + \varepsilon$ simultaneously for all $2 \le j \le k - 1$ while every rank-$k$ flat has size at least $q + k - 1 > \alpha_3$.

**Proof.** 
Since $\PG(d,q)$ is represented over $\F_q \subseteq \F_{q^m}$ and $U_{k-1,n}$ is represented over $\F_{q^m}$ (for $q^m \ge n$) by the Vandermonde columns $(1, \lambda, \lambda^2, \dots, \lambda^{k-2})^{\mathsf{T}}$ over $n$ distinct elements $\lambda \in \F_{q^m}$, block-diagonal concatenation represents $M$ over $\F_{q^m}$. Parts~(1)--(3) follow immediately from Lemma~(lem:dilution) applied to $M_1 = \PG(d,q)$ (with $r_1 = d + 1 = r - k + 1 \ge k$, $N > q^d$, $\ell_{\min} = q + 1$, and $s_2 = \qbinom{d+1}{2}(q + 1)$ at $k = 3$).

Choosing a prime power $q > \max\bigl(\alpha_3, (2/\varepsilon)^{1/d}\bigr)$ at $k = 3$ together with Proposition~(prop:pg-direct)(3) for $k \ge 4$ proves Theorem~(thm:main)(a). Note that at $k = 3, r = 5$ ($d = 2$), Proposition~(prop:pg-direct) recovers Ben Lund's rank-$5$ construction $\PG(2,q) \oplus U_{2,n}$; the rank-$6$ case $d = 3$ simply replaces the projective plane $\PG(2,q)$ by projective $3$-space $\PG(3,q)$.

## The Doubly Sharp Boundary \texorpdfstring{$\alpha_2 = 2$
{alpha\_2 = 2} and \texorpdfstring{$4$}{4}-Connectivity}

Direct-sum dilution relies on a single long line to pull $\avgLine(M)$ down to $2 + \varepsilon$, and therefore cannot reach $\alpha_2 = 2$ (where every line has length $2$ and no diluting line exists) or even $2$-connectivity. To reach the exact double boundary $(\alpha_2 = 2,\; 4\text{-connected})$ of Proposition~(prop:girth), we replace projective geometries by rank-$4$ paving matroids of spherical $3$-designs, where every $3$-subset is independent yet every block forms a large plane.

We assemble two classical off-the-shelf ingredients. First, for every prime power $q \ge 2$ and integer $m \ge 2$, Witt's Miquelian spherical $3$-design~\cite{Witt1938} (see also Dembowski~\cite[Ch.~6]{Dembowski1968} and Colbourn--Dinitz~\cite[Ch.~II.5]{ColbournDinitz2007}) takes $X = \mathbb{P}^1(\F_{q^m}) = \F_{q^m} \cup \{\infty\}$ ($v = |X| = q^m + 1$), $C_0 = \mathbb{P}^1(\F_q) \subset X$, and $\cC = \{g(C_0) : g \in \PGL_2(\F_{q^m})\}$, the orbit of $C_0$ under Möbius transformations. Because $\PGL_2(\F_{q^m})$ acts sharply $3$-transitively on $X$ with $\PGL_2(\F_q)$ acting $3$-transitively on $C_0$, $(X, \cC)$ is a Steiner $3$-design $S(3, q+1, q^m+1)$: every block $C \in \cC$ has size $q + 1$, every $3$-subset of $X$ lies in a unique block of $\cC$ (so distinct blocks intersect in at most $2$ points), and double-counting triples gives
\[
  A = |\cC| = \frac{\binom{v}{3}}{\binom{q+1}{3}} = \frac{(q^m + 1)q^m(q^m - 1)}{(q + 1)q(q - 1)}.
\]
Second, by Hartmanis's correspondence between $3$-partitions and rank-$4$ paving matroids~\cite{Hartmanis1959} (see also Oxley~\cite[Prop.~2.1.24]{Oxley2011}), whenever $q \ge 3$ and $m \ge 2$ we have $|C| = q + 1 \ge 4 > 3$ for every $C \in \cC$ and $v = q^m + 1 > q + 1$, so $\cC$ is a nontrivial $3$-partition of $X$. Consequently,
\[
  r_{M_1}(S) = \begin{cases}
    |S| & \text{if } |S| \le 3,\\
    3 & \text{if } |S| \ge 4 \text{ and } S \subseteq C \text{ for some } C \in \cC,\\
    4 & \text{otherwise}
  \end{cases}
\]
defines a simple rank-$4$ paving matroid $M_1$ on $X$ whose lines are all $\binom{v}{2}$ pairs of $X$ and whose planes are precisely the $A$ blocks in $\cC$.

To lift $M_1$ to arbitrary rank $r \ge 6$ while achieving $4$-connectivity, we add $t$ free elements via $U_{t,t}$ and truncate back to rank $r$. The key trade-off is between the $A$ design planes (size $q + 1$) and the $B$ trivial planes (size $3$) that meet the added free elements: at extension degree $m = 2$ (Miquelian inversive planes, $v = q^2 + 1$), $A \sim q^3$ is overwhelmed by $B \sim \frac{t}{2}q^4$, keeping $\avgPlane$ bounded below $4$; bumping to the sharp threshold $m = 3$ ($v = q^3 + 1$) makes $A = q^6 + q^4 + q^2$ match the order of $B \sim \frac{t}{2} q^6$, forcing $\avgPlane$ to diverge linearly in $q$.

**Proposition.** 
Let $r \ge 6$ be an integer, $q \ge 3$ a prime power, $m \ge 2$ an integer, and $t \in \{r - 4, r - 2, r - 1\}$. Let $M_1$ be the rank-$4$ paving matroid of $S(3, q+1, q^m+1)$ on $X$ \textup{(}$v = q^m + 1$\textup{)}, let $W$ be a disjoint $t$-element set, and let
\[
  M = T_r(M_1 \oplus U_{t,t})
\]
be the rank-$r$ truncation on $E = X \sqcup W$, with rank function $r_M(S) = \min\bigl(r,\; r_{M_1}(S \cap X) + |S \cap W|\bigr)$ \textup{(}\cite[Prop.~7.3.10]{Oxley2011}\textup{)}. Then:

  
- [\textup{(1)}] $M$ is a simple matroid of rank $r$ in which every subset of size at most $3$ is independent. In particular, every line of $M$ has length $2$, so $\avgLine(M) = 2$ \textup{(}and the same holds for every restriction of $M$ of rank at least $2$\textup{)}.
  
- [\textup{(2)}] With $A = \dfrac{(q^m+1)q^m(q^m-1)}{(q+1)q(q-1)}$ and $B = \dbinom{v}{2}t + v\dbinom{t}{2} + \dbinom{t}{3}$,
  \begin{gather*}
    |\cP(M)| = A + B, \qquad \sum_{P \in \cP(M)} |P| = A(q + 1) + 3B, \\
    \avgPlane(M) = 3 + \frac{A(q - 2)}{A + B}.
  \end{gather*}
  
- [\textup{(3)}] $M$ is $3$-connected when $t = r - 2$, and $4$-connected when $t = r - 1$.
  
- [\textup{(4)}] For $m = 2$, $B > qA$ for all $q \ge 3$ and $t \ge 2$, so $\avgPlane(M) < 4$. For $m = 3$, whenever $q \ge \max(3, t + 1)$ \textup{(}in particular, for every $q \ge r$\textup{)}, we have $A = q^6 + q^4 + q^2$ and $2B < tA$, whence
  \[
    \avgPlane(M) > 3 + \frac{2(q - 2)}{t + 2} \ge 3 + \frac{2(q - 2)}{r + 1} \longrightarrow \infty \quad \text{as } q \to \infty.
  \]

**Proof.** 
Because $r(M_1 \oplus U_{t,t}) = 4 + t \ge r$, its rank-$r$ truncation $M$ is a matroid of rank $r$ with the stated rank function.

For~(1), if $|S| \le 3$, then $|S \cap X| \le 3$, so $r_{M_1}(S \cap X) = |S \cap X|$ and $r_M(S) = \min(r, |S|) = |S|$ (since $r \ge 6 > 3$). Thus every triple is independent, every pair is closed, $\cL(M) = \binom{E}{2}$, and $\avgLine(M) = 2$ (and likewise in every restriction of rank at least $2$).

For~(2), set $N_0 = M_1 \oplus U_{t,t}$. Because $r \ge 6 > 4$, the rank functions $r_M$ and $r_{N_0}$ agree on every subset $S$ with $r_{N_0}(S) \le 3$ and on every single-element extension $S \cup \{e\}$ (since $r_{N_0}(S \cup \{e\}) \le 4 < r$). Hence $\cP(M) = \cP(N_0)$. Decomposing $\cP(N_0)$ according to $(r_{M_1}(F_1), |F_2|)$ yields the $A$ design planes $\cC \times \{\emptyset\}$ of type $(3,0)$, each of size $q + 1$, together with the trivial planes $\binom{X}{2} \times \binom{W}{1}$, $\binom{X}{1} \times \binom{W}{2}$, and $\{\emptyset\} \times \binom{W}{3}$ of types $(2,1)$, $(1,2)$, and $(0,3)$, which total $B$ planes each of size $3$. Summing yields $|\cP(M)| = A + B$ and $\sum_{P \in \cP(M)} |P| = A(q + 1) + 3B = 3(A + B) + A(q - 2)$.

For~(3), let $1 \le j \le 3$ and let $(Y,Z)$ be any partition of $E = X \sqcup W$ with $|Y|, |Z| \ge j$. If $\max(r_M(Y), r_M(Z)) = r$, say $r_M(Z) = r$, then by~(1) every subset of size at most $3$ is independent, so $r_M(Y) \ge \min(3, |Y|) \ge j$ and $r_M(Y) + r_M(Z) - r = r_M(Y) \ge j$. Otherwise $r_M(Y) < r$ and $r_M(Z) < r$, so $r_M(Y) = r_{M_1}(Y \cap X) + |Y \cap W|$ and $r_M(Z) = r_{M_1}(Z \cap X) + |Z \cap W|$. Submodularity of $r_{M_1}$ gives $r_{M_1}(Y \cap X) + r_{M_1}(Z \cap X) \ge r_{M_1}(X) = 4$, while $|Y \cap W| + |Z \cap W| = t$, whence
\[
  r_M(Y) + r_M(Z) - r \ge 4 + t - r.
\]
This is at least $2 \ge j$ for $j \in \{1,2\}$ when $t = r - 2$ ($3$-connected), and at least $3 \ge j$ for $j \in \{1,2,3\}$ when $t = r - 1$ ($4$-connected).

For~(4), at $m = 2$ we have $v = q^2 + 1$ and $A = q(q^2 + 1)$, whereas $B > \binom{v}{2}t = \frac{t}{2} q^2(q^2 + 1) \ge q^2(q^2 + 1) = qA$ (as $t \ge r - 4 \ge 2$), giving $\avgPlane(M) < 3 + \frac{q-2}{q+1} < 4$. At $m = 3$, we have $v = q^3 + 1$ and
\[
  A = q^2(q^2 - q + 1)(q^2 + q + 1) = q^2(q^4 + q^2 + 1) = q^6 + q^4 + q^2.
\]
For $q \ge \max(3, t + 1)$, we have $t - 1 \le q - 2$, so $2\binom{v}{2}t = t(q^6 + q^3)$, $2v\binom{t}{2} = t(t-1)(q^3+1) \le t(q-2)(q^3+1) = t(q^4 - 2q^3 + q - 2)$, and $2\binom{t}{3} = \frac{1}{3}t(t-1)(t-2) < tq^2$ (trivially for $t \le 2$, and because $(t-1)(t-2) \le (q-2)(q-3) < 3q^2$ for $t \ge 3$). Summing these three bounds gives
\[
  2B < t(q^6 + q^4 + q^2) - t(q^3 - q + 2) < tA,
\]
since $q^3 - q + 2 > 0$. Therefore $\frac{A}{A + B} > \frac{2}{t + 2}$, yielding $\avgPlane(M) > 3 + \frac{2(q-2)}{t+2} \ge 3 + \frac{2(q-2)}{r+1}$.

Taking $m = 3$, $t = r - 1$, and a sufficiently large prime power $q \ge r$ in Proposition~(prop:alpha2) proves Theorem~(thm:main)(b). (At $m = 4$, the same formula gives $B/A = O(r/q)$, so $\avgPlane(M) = (1 - O(r/q))q$.)

## \texorpdfstring{$3$
{3}-Connected Finite-Field-Representable Counterexamples}

Proposition~(prop:alpha2) produces $4$-connected counterexamples at $\alpha_2 = 2$, but the paving matroids of spherical $3$-designs are in general not representable over finite fields. Conversely, the direct-sum family of Proposition~(prop:pg-direct) is finite-field-representable but disconnected. We settle the finite-field-representable regime for every threshold $\alpha_2 > 2$ by showing that Conjecture~2.6 fails within the class of $3$-connected finite-field-representable matroids in every rank $r \ge 4$ and for every flat rank $3 \le k \le r - 1$ (leaving the finite-field-representable case at $\alpha_2 = 2$ undetermined).

The idea is to replace the disjoint uniform summand $U_{2,n}$ by $n$ external points placed directly on a single $\F_q$-line $L_0$ of $\PG(d, q)$ inside an extension geometry $\PG(d, q^m)$. Because their coordinates lie outside $\F_q$, any external point and any point off $L_0$ span a $2$-point line (diluting $\avgLine$ down to $2 + \varepsilon$), while every rank-$k$ flat still contains a $(k-1)$-dimensional $\F_q$-subspace by a short basis-pigeonhole argument.

**Proposition.** 
Let $d \ge 3$ and $m \ge 2$ be integers, $q \ge 2$ a prime power, and $2 \le n \le q^m - q$. Inside $\PG(d, q^m)$, let $E_0 = \PG(d, q)$ \textup{(}$N = \frac{q^{d+1}-1}{q-1}$ points\textup{)}, let $L_0 = \operatorname{span}(e_1, e_2) \cap E_0$ \textup{(}$q + 1$ points\textup{)}, and let
\[
  E_{\mathrm{ext}} = \bigl\{[1 : \lambda_i : 0 : \dots : 0] : 1 \le i \le n\bigr\}
\]
for $n$ distinct elements $\lambda_1, \dots, \lambda_n \in \F_{q^m} \setminus \F_q$. Define $M = \PG(d, q^m) \mid (E_0 \sqcup E_{\mathrm{ext}})$. Then:

  
- [\textup{(1)}] $M$ is a $3$-connected, simple, $\F_{q^m}$-representable matroid of rank $r = d + 1 \ge 4$.
  
- [\textup{(2)}] With $N' = N - (q + 1) = q^2 + \dots + q^d$ and $\ell_0 = \qbinom{d+1}{2}$,
  \begin{gather*}
    |\cL(M)| = N'n + \ell_0, \qquad \sum_{L \in \cL(M)} |L| = (2N' + 1)n + \ell_0(q + 1), \\
    \avgLine(M) = 2 + \frac{n + \ell_0(q - 1)}{N'n + \ell_0}.
  \end{gather*}
  
- [\textup{(3)}] For every integer $k$ with $3 \le k \le d$, every rank-$k$ flat $F \in \cF_k(M)$ satisfies $|F| \ge \frac{q^{k-1}-1}{q-1} + 1$. In particular, every plane of $M$ has size at least $q + 2$, and $\avgPlane(M) > q + 2$.

**Proof.** 
Set $E = E_0 \sqcup E_{\mathrm{ext}}$ (disjoint since $\lambda_i \notin \F_q$). Because $E \subseteq \PG(d, q^m)$ contains the standard basis $\{[e_1], \dots, [e_{d+1}]\} \subseteq E_0$, $M$ is simple, $\F_{q^m}$-representable, and of rank $d + 1 = r(M \mid E_0)$.

We first record a key $\F_q$-subspace property: *if an $\F_{q^m*$-subspace $U \subseteq \F_{q^m}^{d+1}$ is spanned by vectors in $\F_q^{d+1}$ and contains some point $[1 : \lambda : 0 : \dots : 0] \in E_{\mathrm{ext}}$ \textup{(}$\lambda \in \F_{q^m} \setminus \F_q$\textup{)}, then $\operatorname{span}_{\F_{q^m}}(e_1, e_2) \subseteq U$.} Indeed, since $U$ has a basis in $\F_q^{d+1}$, it is cut out by homogeneous linear equations $\sum_{j=1}^{d+1} c_j x_j = 0$ with $c_j \in \F_q$. Evaluating any such equation on $(1, \lambda, 0, \dots, 0) \in U$ gives $c_1 + c_2 \lambda = 0$; since $\lambda \notin \F_q$, we get $c_2 = 0$ and hence $c_1 = 0$, so every defining $\F_q$-equation of $U$ vanishes on $e_1$ and $e_2$.

For~(1), note first that $N_0 = \PG(d, q) = M \mid E_0$ (whose rank over $\F_{q^m}$ equals its rank over $\F_q$) is $3$-connected: for any partition $(A_0, B_0)$ of $E_0$, if $|A_0| = 1$, then $|B_0| = N - 1 > (q^d - 1)/(q - 1)$ lies in no hyperplane of $\PG(d,q)$, giving $r_{N_0}(A_0) + r_{N_0}(B_0) - (d+1) = 1$; if $|A_0|, |B_0| \ge 2$, then the $\F_q$-spans of $A_0$ and $B_0$ cover all of $\F_q^{d+1}$, and since a vector space cannot be the union of two proper subspaces (if $u \in U \setminus V$ and $v \in V \setminus U$, then $u + v \notin U \cup V$), we have $\max(r_{N_0}(A_0), r_{N_0}(B_0)) = d + 1$ while $\min \ge 2$ by simplicity, giving $r_{N_0}(A_0) + r_{N_0}(B_0) - (d+1) \ge 2$. Now let $(A,B)$ be any partition of $E$ with $|A|, |B| \ge j \in \{1,2\}$, and set $A_0 = A \cap E_0$, $B_0 = B \cap E_0$. If $|A_0|, |B_0| \ge j$, then
\[
  r_M(A) + r_M(B) - r(M) \ge r_{N_0}(A_0) + r_{N_0}(B_0) - r(N_0) \ge j.
\]
Otherwise, without loss of generality $|A_0| \le 1$, so $|B_0| \ge N - 1$ spans $N_0$ ($r_M(B) = d + 1$), while simplicity of $M$ gives $r_M(A) \ge j$, and again $r_M(A) + r_M(B) - r(M) \ge j$. Thus $M$ is $3$-connected.

For~(2), every line $L = U \cap E \in \cL(M)$ ($\dim_{\F_{q^m}} U = 2$, spanned by two points of $E$) falls into one of three disjoint types. First, $U = \operatorname{span}_{\F_{q^m}}(e_1, e_2)$ gives the single line $L^* = L_0 \sqcup E_{\mathrm{ext}}$ of size $q + 1 + n$. Second, if $U \neq \operatorname{span}_{\F_{q^m}}(e_1, e_2)$ is spanned by two points of $E_0$, then the $\F_q$-subspace property forces $U \cap E_{\mathrm{ext}} = \emptyset$ (else $\operatorname{span}(e_1, e_2) \subseteq U$, forcing equality by dimension), giving the remaining $\ell_0 - 1$ lines of $\PG(d,q)$, each of size $q + 1$. Third, if $U = \operatorname{span}_{\F_{q^m}}(x, y)$ with $x \in E_0 \setminus L_0$ and $y \in E_{\mathrm{ext}}$, then $U$ contains no second point $y' \in E_{\mathrm{ext}}$ (else $U = \operatorname{span}(y, y') = \operatorname{span}(e_1, e_2)$, contradicting $x \notin L_0$) and no second point $x' \in E_0$ (else $U = \operatorname{span}(x, x')$ is $\F_q$-spanned and contains $y$, forcing $U = \operatorname{span}(e_1, e_2)$ by the $\F_q$-subspace property); hence $L = \{x, y\}$ has size $2$, yielding $N'n$ lines of size $2$. Summing counts and sizes establishes~(2).

For~(3), let $F = V \cap E \in \cF_k(M)$ ($3 \le k \le d$), where $V = \operatorname{span}_{\F_{q^m}}(F)$ has dimension $k$. Observe that any $s$ points of $F \cap E_0$ that are $\F_{q^m}$-linearly independent are also $\F_q$-linearly independent, so their nonzero $\F_q$-linear combinations produce $\frac{q^s - 1}{q - 1}$ distinct points in $V \cap E_0 = F \cap E_0$. If $|F \cap E_{\mathrm{ext}}| \ge 2$, then two distinct points of $F \cap E_{\mathrm{ext}}$ span $\operatorname{span}_{\F_{q^m}}(e_1, e_2) \subseteq V$, so $\{[e_1], [e_2]\} \subseteq F \cap E_0$ and $E_{\mathrm{ext}} \subseteq F$. Extending $\{[e_1], [e_2]\}$ inside $F$ to a $k$-element basis $B$ of $V$ cannot use any point of $E_{\mathrm{ext}} \subseteq \operatorname{span}_{\F_{q^m}}(e_1, e_2)$, so $B \subseteq F \cap E_0$ and
\[
  |F| = |F \cap E_0| + |F \cap E_{\mathrm{ext}}| \ge \frac{q^k - 1}{q - 1} + n > \frac{q^{k-1} - 1}{q - 1} + 1.
\]
Otherwise $|F \cap E_{\mathrm{ext}}| \le 1$. Choose any $k$-element basis $B \subseteq F$ of $V$. If $|B \cap E_{\mathrm{ext}}| = 0$, then $B \subseteq F \cap E_0$ gives $|F| \ge \frac{q^k - 1}{q - 1} > \frac{q^{k-1} - 1}{q - 1} + 1$ (since $q^{k-1} \ge 4 > 1$); if $|B \cap E_{\mathrm{ext}}| = 1$, then $|B \cap E_0| = k - 1$ gives $|F| \ge |F \cap E_0| + |F \cap E_{\mathrm{ext}}| \ge \frac{q^{k-1} - 1}{q - 1} + 1$. Finally, at $k = 3$ the plane $\operatorname{span}_{\F_{q^m}}(e_1, e_2, e_3) \cap E$ falls in the first case with size $q^2 + q + 1 + n > q + 2$, so $\avgPlane(M) > q + 2$.

To conclude Theorem~(thm:main)(c), given $r \ge 4$ ($d = r - 1 \ge 3$), $\alpha_2 > 2$, and $\alpha_3 \in \R$, choose a prime power $q > \max\bigl(\alpha_3, (2/(\alpha_2 - 2))^{1/d}\bigr)$, set $n = \ell_0(q + 1)$, and choose $m \ge 2$ with $q^m - q \ge n$. Since $N' > q^d$, Proposition~(prop:3conn)(2) yields
\[
  \avgLine(M) = 2 + \frac{n + \ell_0(q - 1)}{N'n + \ell_0} < 2 + \frac{2n}{N'n} = 2 + \frac{2}{N'} < \alpha_2,
\]
while Proposition~(prop:3conn)(3) gives $|F| \ge \frac{q^{k-1}-1}{q-1} + 1 \ge q + 2 > \alpha_3$ for every rank-$k$ flat ($3 \le k \le r - 1$).

## Verification and Acknowledgments

The language model Gemini 4 Neon did the heavy lifting on both the proof and the prose; the author claims no mastery of the subject. A computer-checked Lean proof of the main result is archived at <https://doi.org/10.5281/zenodo.25037455>.

## References

- **[BHMPW2026]** T.~Braden, J.~Huh, J.~P. Matherne, N.~Proudfoot, and B.~Wang,
*Singular Hodge theory for combinatorial geometries*,
J. Amer. Math. Soc. (2026), <https://doi.org/10.1090/jams/1083>, arXiv:2010.06088.

- **[CampbellGeelenKroeker2025]** R.~Campbell, J.~Geelen, and M.~E. Kroeker,
*Average plane-size in complex-representable matroids*,
Combinatorica **45** (2025), Art.~53, <https://doi.org/10.1007/s00493-025-00181-z>, arXiv:2310.02826.

- **[ColbournDinitz2007]** C.~J. Colbourn and J.~H. Dinitz (eds.),
*Handbook of Combinatorial Designs*, 2nd ed.,
Chapman \& Hall/CRC, Boca Raton, FL, 2007.

- **[Dembowski1968]** P.~Dembowski,
*Finite Geometries*,
Ergebnisse der Mathematik und ihrer Grenzgebiete, Band~44, Springer-Verlag, Berlin--New York, 1968.

- **[Hartmanis1959]** J.~Hartmanis,
*Lattice theory of generalized partitions*,
Canad. J. Math. **11** (1959), 97--106.

- **[Hirzebruch1983]** F.~Hirzebruch,
*Arrangements of lines and algebraic surfaces*,
in *Arithmetic and Geometry*, Vol.~II, Progr. Math., vol.~36, Birkh\"auser, Boston, MA, 1983, pp.~113--140.

- **[HuhWang2017]** J.~Huh and B.~Wang,
*Enumeration of points, lines, planes, etc.*,
Acta Math. **218** (2017), no.~2, 297--317.

- **[Kroeker2025]** M.~E. Kroeker,
*Some Sylvester--Gallai-Type Theorems for Higher-Dimensional Flats*,
Ph.D. thesis, University of Waterloo, 2025, <https://hdl.handle.net/10012/21656>.

- **[Lund2018]** B.~Lund,
*Essential dimension and the flats spanned by a point set*,
Combinatorica **38** (2018), no.~5, 1149--1174, arXiv:1602.08002.

- **[Melchior1941]** E.~Melchior,
*\"Uber Vielseite der projektiven Ebene*,
Deutsche Math. **5** (1941), 461--475.

- **[Oxley2011]** J.~Oxley,
*Matroid Theory*, 2nd ed.,
Oxford Graduate Texts in Mathematics, vol.~21, Oxford University Press, Oxford, 2011.

- **[Tutte1966]** W.~T. Tutte,
*Connectivity in matroids*,
Canad. J. Math. **18** (1966), 1301--1324.

- **[Witt1938]** E.~Witt,
*\"Uber Steinersche Systeme*,
Abh. Math. Sem. Univ. Hamburg **12** (1938), 265--275.
