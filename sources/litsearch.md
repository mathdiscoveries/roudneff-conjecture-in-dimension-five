# Search log

> This package omits the external script described here.

Claim: Roudneff's conjecture in dimension five, with uniqueness of the cyclic arrangement
Pod: arxiv-2303-14212-roudneff-s-conjecture-in-dimens-prove; role: novelty.
Written with the external script (the literature-search skill).

## Budget

## Searches

| time_utc | engine | pod | role | query | total | returned | out |
|---|---|---|---|---|---|---|---|
| 2026-12-22T02:09:43Z | hexagon |  |  | Roudneff complete cells | 0 | 0 | records/20261222T020943Z-hexagon-roudneff-complete-cells.json |
| 2026-12-22T02:09:48Z | datacite |  |  | Knauer AND (Roudneff OR pseudohyperplanes OR "complete cells") | 2 | 2 | records/20261222T020948Z-datacite-knauer-and-roudneff-or-pseudohyperplanes.json |
| 2026-12-22T02:09:54Z | oeis |  |  | complete cells | 10+ | 10 | records/20261222T020954Z-oeis-complete-cells.json |
| 2026-12-22T02:09:59Z | zbmath |  |  | Roudneff complete cells | 4 | 4 | records/20261222T020959Z-zbmath-roudneff-complete-cells.json |
| 2026-12-22T02:11:53Z | scholar | arxiv-2303-14212-roudneff-s-conjecture-in-dimens-prove | novelty | Roudneff conjecture complete cells dimension five |  | 10 | records/20261222T021005Z-scholar-roudneff-conjecture-complete-cells-dimen.json |
| 2026-12-22T02:12:05Z | core | arxiv-2303-14212-roudneff-s-conjecture-in-dimens-prove | novelty | Roudneff complete cells | 9100655 | 10 | records/20261222T021204Z-core-roudneff-complete-cells.json |
| 2026-12-22T02:12:48Z | datacite |  |  | Montejano AND (Roudneff OR Roudenff OR "neighborly reorientations") | 7 | 7 | records/20261222T021248Z-datacite-montejano-and-roudneff-or-roudenff-or-ne.json |
| 2026-12-22T02:13:32Z | datacite |  |  | Roudneff OR "complete cells" AND pseudohyperplanes | 1 | 1 | records/20261222T021332Z-datacite-roudneff-or-complete-cells-and-pseudohyp.json |

## Candidates

| id | engine | source | title | verdict | passage |
|---|---|---|---|---|---|
| C1 | datacite | arXiv:2303.14212 | Roudneff's Conjecture in Dimension 4 | relative | Abstract: “validity of Roudneff's conjecture for d=4.” §4: “for d = 3 and n ≤ 7, and for d = 4 and n ≤ 9.” Uniqueness posed in Conj. 4.4. |
| C2 | datacite | arXiv:2306.00414 | On k-neighborly reorientations of oriented matroids | relative | Thm 4.1(c): “if r = 6 and n = 9, then m(M, 1) < c6(9, 1)” outside the alternating class. Thm 4.4 treats k=2. |
| C3 | datacite | arXiv:2509.20255 | New results on k-Roudneff's conjecture | relative | “holds asymptotically as n → ∞” (Cor. 3.10). Error of order n² at r=6, k=1. |
| C4 | zbmath | 10.1016/0012-365X(91)90375-C | Cells with many facets in arrangements of hyperplanes | relative | Conj. 2.2 as cited by 2303.14212 Prop. 3.1: “it suffices to verify it” at n=2d+1. Reduction only. |
| C5 | core | EJC 22(2) P2.3 (2015) | Roudneff's conjecture for Lawrence oriented matroids | relative | “we show the validity of this conjecture for arrangements arising from Lawrence oriented matroids” |
| C6 | web | Information Processing Letters 71 (1999) 179–182 | Cyclic arrangements and Roudneff’s conjecture in the space | relative | 2303.14212 introduction: “Ramírez Alfonsín [12] proved the case d = 3” |
| C7 | datacite | 10.5281/zenodo.25404374 | The two largest counts of 2-neighborly reorientations in Lawrence oriented matroids | relative | “at least three entries of each sign on every circuit” concerns k=2 and Lawrence only. |
| C8 | datacite | 10.5281/zenodo.25316193 | Counting 2-neighborly reorientations of alternating oriented matroids | relative | “makes the rank-r alternating oriented matroid 2-neighborly” counts k=2 for one family. |
| C9 | web | https://github.com/manfredscheucher/supplemental-roudneff4 | Supplemental data | relative | “computations on roudneff's conjecture in dimension 4” |
| C10 | web | EJC 22(3) 307–312 (2001) | On counting the k-face cells of cyclic arrangements | relative | 2303.14212 §1 credits [8] with “the exact number of complete cells of cyclic arrangements” only. |

## Unavailable

## Not searched

<!-- every source not reached: books in print, paywalled sources, sites that refused -->

- arXiv API and OpenAlex skipped during cooldown. The supplied walk had no edges. Manual bibliography and follow-up checks cannot guarantee complete citation coverage.
- Unindexed PRs, private repositories, print-only sources and seminar notes were outside coverage. Older results C4, C6 and C10 checked via the source paper.

## arXiv (web search fallback)

| time_utc | query | returned | outcome |
|---|---|---|---|
| 2026-12-22T02:09Z | domain:arxiv.org Roudneff conjecture complete cells dimension five | 1 relevant | ok |
| 2026-12-22T02:09Z | site:arxiv.org Roudneff conjecture Knauer cyclic arrangements uniqueness 2303.14212 | 1 relevant (shared result) | ok |
| 2026-12-22T02:11Z | site:arxiv.org "Roudneff" "reorientations" 2026 conjecture solved | 0 | ok |
| 2026-12-22T02:12Z | site:arxiv.org "New results" "Roudenff" Montejano | 0 | ok |

## Manual reference and citation checks

Times rounded to minutes. Read arXiv PDFs 2303.14212, 2306.00414 and 2509.20255. The last two cite the original as [18] and [14]. C1 includes the EuroComb abstract and journal version (10.1080/10586458.2024.2334379). C2's 91 exceptions concern o, not cumulative m. C7 and C8 include their concept DOI records. No relevant OEIS identifier surfaced.

- site:github.com and inurl:pull searches for 2303.14212, 2306.00414, Roudneff and Lean including lefttosolve2/open-math-agents and google-deepmind/formal-conjectures returned C9 only as relevant. Additional site:github.com "2509.20255" OR "k-Roudneff" Lean pull returned none. Supplied local screen reported zero hits across 13 repositories.
- site:zenodo.org Roudneff conjecture complete cells cyclic returned no pertinent result. DataCite recovered C7 and C8.
