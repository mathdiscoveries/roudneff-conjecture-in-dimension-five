# RoudneffConjectureDim

Lean 4 (`v4.35.0` + Mathlib `v4.35.0`) formalization of **Roudneff's conjecture in dimension five, with uniqueness of the cyclic arrangement** (`arxiv-2303-14212-roudneff-s-conjecture-in-dimens-prove`).

A cell of an arrangement of n pseudohyperplanes in projective d-space is complete if every pseudohyperplane bounds it. Write

    C_d(n) = C(d, n−d) + C(d−1, n−d−1) + Σ_{i=0}^{d−2} C(n−1, i).

- **Theorem A** (`theorem_A`). For 2 ≤ d ≤ 5 and n ≥ d+1, every arrangement of n pseudohyperplanes in projective d-space, simple or not, has at most C_d(n) complete cells. Equality holds only for the cyclic arrangement.
- **Dimension five** (`dimension_five`). For n ≥ 11 the bound is 1 + (n−1) + C(n−1,2) + C(n−1,3).
- **Theorem B** (`theorem_B`, `small_cases_suffice`). Fix d ≥ 3. Assume the bound for simple arrangements in dimension d−1 at every size m ≥ 2d+1. Assume also the bound with cyclic uniqueness for simple arrangements in dimension d at size 2d+1. Then the bound with cyclic uniqueness holds for every arrangement in dimension d at every size n ≥ 2d+1. Across all d ≥ 2, the full assertion for n ≥ d+1 is equivalent to its restriction to d+1 ≤ n ≤ 2d+1.

The reduction does not establish the all-size result above dimension five. AI systems generated and checked the proofs.

## What is checked

- **Compared statements:** 23 of 23 compared statements (5 main and 18 supporting) are proved (`0 sorry` outside `Challenge.lean`, `0 native_decide`, axioms `propext`, `Classical.choice` and `Quot.sound` only).
- **External inputs:** none. The count of complete cells of the cyclic arrangement, the uniform perturbation of an oriented matroid and the finite searches are all proved in Lean.
- **Verification:** the Lean kernel (`lake build`), the axiom list in `RoudneffConjectureDim/Verify.lean`, and the Palomar Comparator files (`Challenge.lean`, `Solution.lean`, `comparator.json`). No human mathematician has yet refereed the proof.
- **Companion archive:** https://mathdiscoveries.org/results/roudneff-conjecture-in-dimension-five

An arrangement is given by its oriented matroid, as explained in `BARRIERS.md`.

## Where to look

| File | Content |
|---|---|
| `Challenge.lean` | All definitions and compared statements |
| `RoudneffConjectureDim/Final.lean` | The main theorems |
| `RoudneffConjectureDim/Five.lean` | Induction for ranks up to six |
| `RoudneffConjectureDim/Recursion.lean` | Deletion and contraction of one element |
| `RoudneffConjectureDim/Order.lean` | The cyclic order of a cyclic arrangement and its sign patterns |
| `RoudneffConjectureDim/Gluing.lean` | Gluing of cyclic deletions and of cyclic contractions |
| `RoudneffConjectureDim/Restrict.lean` | Restriction to n ≤ 2d+1 |
| `RoudneffConjectureDim/Dichotomy.lean` | The structure theorem for noncyclic tables |
| `RoudneffConjectureDim/Perturb.lean` | Uniform perturbation of a chirotope |
| `RoudneffConjectureDim/Search.lean`, `Check.lean` | The verified search |
| `RoudneffConjectureDim/Certificate01.lean` to `Certificate20.lean` | Its certificates |
| `RoudneffConjectureDim/Sanity.lean` | Tests of the definitions and examples for the hypotheses |

## Prior Work

Roudneff already reduced the upper bound for n ≥ 2d+1 in each fixed dimension d ≥ 2 to simple arrangements of size 2d+1 (Hernández-Ortiz et al., [Proposition 3.1](https://arxiv.org/pdf/2303.14212#page=4)). That reduction leaves the equality case open. Theorem B propagates cyclic uniqueness under the two hypotheses above. Induction on dimension then gives the equivalence for the full range of sizes in Conjecture 4.4.

Folkman and Lawrence (1978), *Oriented matroids*, doi:10.1016/0095-8956(78)90039-4, supply the topological interpretation. Ramírez Alfonsín (1999) treated dimension three. Forge and Ramírez Alfonsín (2001) obtained the cyclic count. Montejano and Ramírez-Alfonsín (2015) proved the bound for acyclic Lawrence oriented matroids. Hernández-Ortiz, Knauer, Montejano and Scheucher (2025) proved the dimension-four upper bound. Hernández-Ortiz, Knauer and Montejano (2024) gave the deletion and contraction inequality and strictness in the uniform noncyclic rank-six case on nine elements. Here equality is treated at every size through dimension five.

- Rangel Hernández-Ortiz, Kolja Knauer, Luis Pedro Montejano, and Manfred Scheucher, *Roudneff's Conjecture in Dimension 4*, arXiv:2303.14212 (Experimental Mathematics 34, 67–71, doi:10.1080/10586458.2024.2334379).
- Rangel Hernández-Ortiz, Kolja Knauer, and Luis Pedro Montejano, *On k-neighborly reorientations of oriented matroids*, arXiv:2306.00414.
- Rangel Hernández-Ortiz and Luis Pedro Montejano, *New results on k-Roudneff's conjecture*, arXiv:2509.20255.
- Jean-Pierre Roudneff, *Cells with many facets in arrangements of hyperplanes*, Discrete Mathematics 98 (1991), 185–191, doi:10.1016/0012-365X(91)90375-C.
- Steven N. Karp, *Sign variation, the Grassmannian, and total positivity*, arXiv:1503.05622 (doi:10.1016/j.jcta.2016.08.003).
- Luis Pedro Montejano and Jorge Luis Ramírez-Alfonsín, *Roudneff's Conjecture for Lawrence Oriented Matroids*, doi:10.37236/4811.
- J. L. Ramírez Alfonsín, *Cyclic arrangements and Roudneff's conjecture in the space*, doi:10.1016/S0020-0190(99)00115-5.
- D. Forge and J. L. Ramírez Alfonsín, *On Counting the k-face Cells of Cyclic Arrangements*, doi:10.1006/eujc.2000.0462.

Note: Checksums printed in the paper or companion dossier identify the audited source files as of that document's build. `READER_CHECKSUMS.json` maps each shipped file whose bytes differ from those digests to the copy supplied here: `reader_sha256` is the digest of the shipped file in this repository, `source_sha256` is the pre-export source digest before reader-copy edits, and `dossier_sha256` records the pre-edit dossier digest for Lean files whose comments changed after the dossier was built while their Lean code stayed identical. Verification receipts and fidelity manifests (`receipt.json`, `fidelity.json`) are reissued on recertification and do not carry `dossier_sha256` entries in `READER_CHECKSUMS.json` (and appear there only when reader-copy sanitization modifies them), so their digests can differ from the printed ones.
