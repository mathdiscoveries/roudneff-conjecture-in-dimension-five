# Target: Roudneff's conjecture in dimension five, with uniqueness

## The published statements (verbatim, arXiv:2303.14212v1)

R. Hernández-Ortiz, K. Knauer, L. P. Montejano, M. Scheucher, *Roudneff's
conjecture in dimension 4*.

> **Conjecture 1.1** ([13, Conjecture 2.2]). Every arrangement of
> n ≥ 2d + 1 ≥ 5 pseudohyperplanes in P^d has at most
> Σ_{i=0}^{d−2} C(n−1, i) complete cells.

> **Question 1.2.** Is it true that every arrangement of n ≥ d + 1 ≥ 3
> pseudohyperplanes in P^d has at most C_d(n) complete cells?

> **Conjecture 4.4.** Every arrangement of n ≥ d + 1 ≥ 3 pseudohyperplanes in
> P^d has at most C_d(n) complete cells. Moreover, among all arrangements of n
> pseudohyperplanes in P^d the cyclic arrangement is (up to isomorphism) the
> only one with C_d(n) complete cells.

The paper adds: "it suffices to verify Conjecture 4.4 for simple arrangements
of pseudohyperplanes in P^d. However, we do not know whether the setting can
also be restricted to n ≤ 2d + 1 without loss of generality."

## Definitions

* An **arrangement of n pseudohyperplanes in P^d** is the projective
  arrangement of an oriented matroid M of rank r = d + 1 on n elements,
  without loops or parallel elements (Folkman–Lawrence representation). In
  particular no point lies on all pseudohyperplanes. Two arrangements are
  **isomorphic** when their oriented matroids agree after relabelling and
  reorienting elements.
* The arrangement is **simple** when M is uniform (every r elements form a
  basis).
* A **tope** of M is a maximal covector, a sign vector in {+,−}^n. The
  d-dimensional cells of the arrangement are the pairs {T, −T} of topes.
* A cell is **complete** if every one of the n pseudohyperplanes bounds it,
  that is, it has exactly n facets. Equivalently, for a tope T of the cell,
  reversing any single coordinate of T gives another tope.
* The **cyclic arrangement** of n pseudohyperplanes in P^d is the arrangement
  of the alternating oriented matroid of rank d + 1 on n elements: its
  chirotope is + on every increasing (d+1)-tuple.
* For n ≥ d + 1,

      C_d(n) = C(d, n−d) + C(d−1, n−d−1) + Σ_{i=0}^{d−2} C(n−1, i),

  where C(a, b) is the binomial coefficient, equal to 0 for b > a. This is the
  number of complete cells of the cyclic arrangement. For n ≥ 2d + 1 the first
  two terms vanish and C_d(n) = Σ_{i=0}^{d−2} C(n−1, i).

## Theorem A

Let 2 ≤ d ≤ 5 and n ≥ d + 1. Every arrangement of n pseudohyperplanes in P^d,
simple or not, has at most C_d(n) complete cells, and an arrangement with
exactly C_d(n) complete cells is isomorphic to the cyclic arrangement.

In particular, for d = 5:

* (Conjecture 1.1, d = 5) every arrangement of n ≥ 11 pseudohyperplanes in P^5
  has at most

      1 + (n−1) + C(n−1, 2) + C(n−1, 3)

  complete cells, with equality only for the cyclic arrangement;
* (Question 1.2, d = 5) the bound C_5(n) holds for all n ≥ 6. Its values for
  n = 9, 10, 11 are 102, 132, 176.

## Theorem B (restriction to n ≤ 2d + 1)

Let d ≥ 3. Suppose that

1. every simple arrangement of m ≥ 2d + 1 pseudohyperplanes in P^{d−1} has at
   most C_{d−1}(m) complete cells, and
2. every simple arrangement of 2d + 1 pseudohyperplanes in P^d has at most
   C_d(2d+1) complete cells, with equality only for the cyclic arrangement.

Then for every n ≥ 2d + 1, every arrangement of n pseudohyperplanes in P^d,
simple or not, has at most C_d(n) complete cells, with equality only for the
cyclic arrangement.

Consequently Conjecture 4.4 holds for all n ≥ d + 1 ≥ 3 if and only if it
holds for all pairs (d, n) with d + 1 ≤ n ≤ 2d + 1 and d ≥ 2.
