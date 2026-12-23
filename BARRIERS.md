# Scope of the formalization

Theorems A and B are proved for arrangements given by oriented matroids. No
compared theorem carries an unproved published result as a hypothesis. The
two hypotheses `one` and `two` of `theorem_B`, and the hypothesis `simple` of
`nonsimple_lt`, belong to those statements.

## Representation of arrangements

An arrangement of n pseudohyperplanes in projective d-space is represented by
a chirotope of rank d+1 on n elements in which any two elements lie in a
common basis. This excludes loops and parallel elements. The topological
representation theorem of Folkman and Lawrence identifies these oriented
matroids with arrangements of topological pseudospheres. It is not in Mathlib
and is not formalized here. It is used only to pass from the topological
picture to the definition.

For real hyperplanes the link is proved: `signs_chirotope` shows that the
determinant signs of spanning normal vectors form a chirotope, and
`tope_iff_point` shows that its topes are the sign vectors of the points off
all the hyperplanes.

## The finite searches

The searches classify or bound the noncyclic uniform tables of corank three
in ranks three to six, and one family in rank six on ten elements. Lean checks
them by kernel evaluation of a checker that is proved sound for every
certificate. The program that produced the certificates is not trusted and is
not part of the proof.

## What is not claimed

The conjecture is not proved for d ≥ 6. The bound with cyclic uniqueness for
every d ≥ 2 and n ≥ d+1 is equivalent to the same assertion for every
d ≥ 2 and d+1 ≤ n ≤ 2d+1.
