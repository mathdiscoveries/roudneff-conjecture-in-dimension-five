# The Lean proof

The Lean proof follows `proof.md` in outline: a deletion–contraction
recursion, a structure theorem for noncyclic arrangements, a finite search and
an induction. Four steps are done differently. This file describes the route
and names the main internal theorems.

Write r = d+1, let κ be the number of complete cells and C_r(n) the cyclic
number in rank r (`cyclic r n`, equal to `cellBound (r-1) n`).

## 1. From chirotopes to sign tables

A uniform chirotope is determined by its values on increasing r-tuples. The
proof stores them as a function on finite sets of labels with values in ZMod 2
(`table`), which satisfies the three-term Grassmann–Plücker condition
(`UniformGP`, theorem `table_gp`). For r ≥ 3, `Noncyclic` tables correspond to noncyclic
chirotopes (`cyclic_iff`), and the counts agree (`cells_uniform`). Let the
chirotope have rank r ≥ 1 on n labels. The table of the contraction of the last
label is `contractLast`. If n > r, deletion of the last label leaves the table
unchanged on the r-sets without that label. If n = r, the last label is a coloop,
and the deletion has rank r−1 and the same table as the contraction.

## 2. Recursion

The compared theorem `recursion` contains Lemma 1 with both of its inequalities.
It holds for any element h of a uniform oriented matroid of any rank on at least
two elements, while Lemma 1 assumes rank r ≥ 2, which implies two elements.
Its proof (`double_bounds`) is the one in `proof.md`, carried out
directly on sign vectors. The minors are defined for every element
(`deletion`, `contraction`). If h is a coloop, M\h has rank r−1 and its
chirotope is x ↦ χ(x,h). If h is a loop, M/h has rank r and is the restriction of
χ. A circuit of a minor is compared with a circuit of M that may contain h
(`last_test`). If (T,s) is complete in M, then T is complete in M\h
(`complete_deletion`). If (T,+) and (T,−) are both complete in M, then T is
complete in M/h (`complete_contraction`). `proof.md` describes all topes of M\h
and M/h as restrictions of topes of M. The two inequalities need only the
implications just stated. The converse, the standard fact that every tope of a
minor arises in this way, is not needed and is not formalized. Let P and Q be the
sets of T whose extension by + and by − is complete. The number of complete topes of M is at
most |P| + |Q| = |P ∪ Q| + |P ∩ Q|, and halving is exact because the complete
topes of M\h come in opposite pairs (`even_complete`).

The induction works on sign tables and uses `last_bound`, which is
κ(M) ≤ κ(M\h) + κ(M/h) for the last label h. `cells_recursion` transfers it to
uniform chirotopes of rank r ≥ 4 on more than r labels. Lemma 2 is
`cellBound_pascal`.

## 3. Structure of noncyclic tables (Lemmas 4 to 6)

`proof.md` recovers a cyclic order from the deletions (Lemma 5) and from the
contractions (Lemma 6, by duality). Lean proves a joint version.

* `glue` assumes r ≥ 2 and n ≥ r+4. Normalized alternating charts on
  at least four deletions, with three distinct common anchors outside
  the deleted labels, agree off the bases containing all deleted labels.
* `dichotomy`: let r and n−r both be at least four. A noncyclic uniform table
  either differs from an alternating table on the r-subsets forming one
  interval error, or has a label whose deletion is noncyclic both in the table
  and in its dual. In the second case the deletion and the contraction at that
  label are both noncyclic.
* `interval_sim`, `mutation_bound`: for r ≥ 4 and n ≥ r+3, a table with one
  interval error is isomorphic to the cyclic table with one basis sign reversed,
  and it has at most C_r(n) − (r−2) complete cells.

Together, for r ≥ 4 and n ≥ r+4, a noncyclic uniform M has κ(M) ≤ C_r(n) − (d−1), or
after relabelling M\h and M/h are both noncyclic for the last label h. This is
the compared theorem `noncyclic_step`. The main proof uses only this statement.

Lemmas 4, 5 and 6 are also compared theorems.

* `cyclic_order` is Lemma 4. For the alternating chirotope, X_eX_f on a circuit
  is given by the parity of the number of its elements between e and f. If e and
  f are not neighbours, exchanging an element between them for one outside
  changes this parity (`positive_neighbours`). A permutation that preserves
  neighbours is a rotation or a reflection (`dihedral`), and the signs of the
  reorientation for each of these are written down (`rotation_alternates`).
* `glue_deletions` is Lemma 5. A cyclic deletion gives an alternating chart of the
  table without one label, and `join_charts`, which rests on `glue`, joins these
  charts. Ranks at most two are `cyclic_low_rank`.
* `glue_contractions` is Lemma 6. It is the dual statement for tables.

## 4. Few elements and rank three

The compared theorem `low_corank_cyclic` is Lemma 3. For r ≥ 3 it is
`corank_two`: a uniform table with n ≤ r+2 is cyclic, by duality and an ordering
in rank two. For r ≤ 2 the ordering applies directly (`cyclic_low_rank`).
`no_rank_three` is Lemma 7: a noncyclic uniform table
of rank three has no complete cell.

## 5. Nonsimple arrangements (Lemmas 8 and 9)

`uniform_perturbation` shows that every chirotope χ has a uniform chirotope η
with the same nonzero signs whose topes include those of χ. This is the part of
the cited fact (Q7) that the proof needs. The statement on circuits in (Q7) is
not proved separately. If η is not cyclic, the bound for η applies. If η is
cyclic, `nonuniform_loss` shows that χ has at most C_r(n) − (r−2) complete
cells: a dependent r-set of χ excludes one sign pattern, and at least r−2
complete alternating words need that pattern at the word or at a neighbour.
This is a quantitative form of Lemma 8. Lemma 8
itself is the compared theorem `pattern_extends`, proved with the same words.

## 6. The finite search (in place of F1 to F9)

`proof.md` starts from cyclic deletions, except in F9, which starts from the
solutions of F7. The Lean search in corank three
begins with rank three on six labels. The contraction at the last label
has rank two on five labels and is cyclic. In `class_three` the proof
puts this contraction in alternating form (`tab 0`) and applies `run_three`
to its extensions. In ranks four through six, `con_last` applies to each
noncyclic uniform table of corank three and gives a label whose
contraction is noncyclic. Moving that label last reduces the search to extensions
of the preceding rank's representatives. The rank-six search on ten
labels instead extends the deletions specified in the last row below.
A certificate directs the search over extensions of each fixed minor.
All tables below satisfy the uniform three-term condition (`UniformGP`).
For 2 to 10 labels, `run_sound` applies to a table of positive rank meeting the
contraction cap and covered by the current search state or a branch on its stack.
A successful run puts its count below the cutoff or identifies it up to
similarity with a listed table. The kernel checks the supplied certificates.

| Rank | Elements | Result | Theorem |
|---:|---:|---|---|
| 3 | 6 | every noncyclic table is equivalent to one of 3 | `class_three` |
| 4 | 7 | every noncyclic table is equivalent to one of 10 | `class_four` |
| 5 | 8 | every noncyclic table is equivalent to one of 134 | `class_five` |
| 5 | 8 | noncyclic tables have at most 28 complete cells | `five_eight` |
| 6 | 9 | each noncyclic table has fewer than 98 complete cells or is equivalent to one of 11 | `class_six` |
| 6 | 9 | noncyclic tables have at most 98 complete cells | `six_nine` |
| 6 | 10 | fewer than 132 if the deletion is one of the 11 and the contraction has at most 34 | `six_ten_last` |

The lists may contain equivalent tables. The proof uses only that they are
complete.

## 7. The bound for ranks three to six (Theorem A)

For r ≥ 3 and n ≥ r+3, `deficit_induction` proves C_r(n) − κ(M) ≥ g_r(n)
for noncyclic uniform M, with g defined by `gap`. It assumes strict bounds
at corank three in ranks 5 through min(r,7) and uses a rank-four check
internally. For Theorem A, r ≤ 6, so Section 6 supplies all the required
bounds. The number g_r(n) is positive for 3 ≤ r ≤ 5 and all n ≥ r+3, and for r
= 6 and n ≥ 13. The remaining
cases are r = 6 with n = 9, 10, 11, 12.

* n = 9 is `six_nine`: 98 < 102.
* n = 10: by Section 3 either four cells are missing, or both minors are
  noncyclic. Then the contraction has at most 34 cells. If the deletion has
  fewer than 98 cells, κ ≤ 97 + 34 = 131. Otherwise `six_ten_last` applies.
* n = 11: κ ≤ max(176 − 4, 131 + 43) = 174 < 176.
* n = 12: κ ≤ max(232 − 4, 174 + 53) = 228 < 232.

`conjecture_six` combines this with Sections 4 and 5. The compared theorem
`finite_bounds` collects upper bounds for T(d,n). For (5,11) it gives
T(5,11) ≤ 174, which improves the bound 175 in `proof.md`.

## 8. Theorem B

Assume the two hypotheses of Theorem B for d ≥ 3. Let M be uniform
and noncyclic of rank r = d+1 on n+1 ≥ 2d+2 elements. By
Section 3 either d−1 ≥ 1 cells are missing, or M\h and M/h are noncyclic. In
the second case κ(M\h) < C_r(n) by induction and κ(M/h) ≤ C_{r−1}(n) by
assumption 1. Since `pascal` gives C_r(n) + C_{r−1}(n) = C_r(n+1),
the sum of the minor counts is strictly below C_r(n+1). Thus
κ(M) < C_r(n+1). `restriction` is this induction, together with Section 5 for
nonsimple arrangements. `restriction_iff` gives the equivalence in
`small_cases_suffice`.

## 9. The cyclic count

For d ≥ 2 and n ≥ d+1, `cyclic_count` proves (Q6). The topes of the
alternating table are the words with at
most r−1 sign changes, and `cyclic_all_sizes` counts the complete ones. Real
points on the moment curve give the arrangement in `cyclic_exists`.
