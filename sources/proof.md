# Proof of Theorems A and B

> This package omits the external script described here.

The definitions and statements are in `target.md`. The proof has a structural
part (Sections 1–4), a finite computation (Section 5, carried out by
the external script) and the conclusion (Section 6).

**Idea.** For a uniform arrangement on at least two elements, deleting h
loses at most as many complete cells as the contraction at h has. For d ≥ 3
and n ≥ 2d+2 the cyclic bounds satisfy the corresponding equality. Under
the hypotheses of Theorem B, the induction in Section 6 then forces each
deletion of an extremal uniform arrangement to attain its bound. For a
uniform oriented matroid of rank r ≥ 2 on at least r+4 elements, cyclicity
of all deletions implies cyclicity of the matroid. The same comparison,
applied to an arrangement that is not cyclic,
shows that near-extremal arrangements have near-extremal deletions, which makes
the remaining finite cases small enough to search exhaustively.

## 0. Conventions and quoted facts

r = d+1 is the rank. All oriented matroids on n elements have rank r ≤ n and no
loops. χ is a chirotope, 𝒯(M) the set of topes, and T^e is T with coordinate e
reversed. T ∈ 𝒯(M) is *complete* if T^e ∈ 𝒯(M) for all e. κ(M) is half the
number of complete topes, that is, the number of complete cells. "(d,n)" means
rank d+1 on n elements. A uniform oriented matroid is **cyclic** if it becomes
the alternating matroid A_r(n) after relabelling and reorientation. κ and
cyclicity are invariant under relabelling and reorientation. Minors of cyclic
matroids are cyclic, by (Q4) below for contractions and trivially for deletions.

Facts used (reference [B]: Björner, Las Vergnas, Sturmfels, White, Ziegler,
*Oriented Matroids*):

* (Q1) A sign vector T ∈ {±}^E is a tope iff no circuit X has T|_X = ±X
  (orthogonality).
* (Q2) Every tope is a composition of cocircuits conformal to it. A cocircuit
  composed with a tope is a tope.
* (Q3) A chirotope of a uniform oriented matroid satisfies the three-term
  Grassmann–Plücker sign conditions: for an (r−2)-tuple X and distinct
  a, b, c, z outside X, the three signs χ(X,a,b)χ(X,c,z), −χ(X,a,c)χ(X,b,z),
  χ(X,b,c)χ(X,a,z) are not all equal.
* (Q4) Duality of oriented matroids, and (M\h)* = M*/h. The dual of A_r(n) is
  cyclic: the cocircuit of A_r(n) vanishing on an (r−1)-set S has, up to a
  global sign, sign (−1)^{#{s∈S : s>e}} at e. If e is the j-th element of
  E∖S, then #{s∈S : s<e} = e−j, so this exponent is r−1−e+j. After reorienting
  e by (−1)^e the sign is (−1)^{r−1+j}, which alternates in j. Contractions
  of cyclic matroids are therefore duals of deletions of cyclic matroids,
  hence cyclic.
* (Q5) Uniform oriented matroids of rank 2 are realizable by vectors in the
  plane.
* (Q6) κ(A_{d+1}(n)) = C_d(n) for d ≥ 2 and n ≥ d+1 (Forge and Ramírez Alfonsín, quoted in
  arXiv:2303.14212v1, Section 1). The external script recounts all instances with
  d ≤ 5, n ≤ 11.
* (Q7) Every oriented matroid M is a weak-map image of a uniform oriented
  matroid M′ of the same rank on the same elements [B, Section 7.7,
  Corollary 7.7.9]: for every circuit X of M′ there is a circuit Y of M with
  Y⁺ ⊆ X⁺ and Y⁻ ⊆ X⁻.

## 1. The recursion

**Lemma 1.** Let M be uniform on a set E of at least two elements and let h ∈
E. Let two(h) be the number of pairs ±T
of complete topes T of M\h for which both extensions (T,+), (T,−) are complete
in M. Then

    κ(M) ≤ κ(M\h) + two(h)   and   two(h) ≤ κ(M/h).

*Proof.* Here n ≥ r ≥ 2. The matroid M\h is uniform of rank min(r, n−1) ≥ 1, and
M/h is uniform of rank r−1 ≥ 1. So neither minor has a loop, its topes are
vectors in {±}^{E∖h}, and κ(M\h) and κ(M/h) are defined. (For r = 1 every
element of M/h would be a loop.)

The topes of M\h are the restrictions T|_{E∖h} of topes of M. The
topes of M/h are the restrictions T|_{E∖h} for which T and T^h are both topes
of M. Indeed, the covectors of M/h are the restrictions of the covectors of M
that vanish at h. If U ∈ {±}^{E∖h} and (U,0) is a covector of M, take a cocircuit
Y of M with Y(h) ≠ 0; then (U,0)∘Y and (U,0)∘(−Y) are the topes (U,±) of M.
Conversely, eliminating h between two topes (U,+) and (U,−) of M gives the
covector (U,0). If T is complete in M, then each (T|)^e = (T^e)|, e ≠ h, is a tope of
M\h, so T| is complete in M\h. This restriction map has fibres of size at most
2, and two(h) counts the fibres of size 2 up to sign. This gives the first
inequality. If T and T^h are both complete, then for e ≠ h both T^e and
(T^h)^e = (T^e)^h are topes, so (T|)^e is a tope of M/h, as is T|. Hence T| is
complete in M/h. ∎

**Lemma 2.** For d ≥ 3 and n ≥ d+2,

    C_d(n−1) + C_{d−1}(n−1) − C_d(n) = C(d−1, n−d−2) + C(d−2, n−d−3),

with C(a,−1) = 0. The right side is 0 for n ≥ 2d+2.

*Proof.* By Pascal's rule Σ_{i≤d−2} C(n−1,i) =
Σ_{i≤d−2} C(n−2,i) + Σ_{i≤d−3} C(n−2,i), so the sums cancel. With k = n−d−1 the
left side is

    C(d,k) + C(d−1,k−1) + C(d−1,k+1) + C(d−2,k) − C(d,k+1) − C(d−1,k).

Substituting C(d,k+1) = C(d−1,k+1)+C(d−1,k) and C(d,k) = C(d−1,k)+C(d−1,k−1)
gives 2C(d−1,k−1) + C(d−2,k) − C(d−1,k) = 2C(d−1,k−1) − C(d−2,k−1) =
C(d−1,k−1) + C(d−2,k−2). For n ≥ 2d+2 we have k−1 > d−1 and k−2 > d−2. ∎

## 2. Recognizing cyclic oriented matroids from minors

**Lemma 3.** A uniform oriented matroid of rank r on n ≤ r+2 elements is cyclic.

*Proof.* Its dual has rank n−r ≤ 2. In rank 2, by (Q5), reorient the vectors
into an open half-plane and order them by angle; then χ = + on increasing
pairs. Ranks 0 and 1 are trivial. Apply (Q4). ∎

Call distinct e, f *inseparable* in N if X_eX_f takes the same value on all circuits X
containing both. This does not depend on the reorientation.

**Lemma 4.** Let N be cyclic of rank r ≥ 2 on m ≥ r+2 elements, with order
1,…,m in which some reorientation is alternating. Then distinct e, f are
inseparable iff
they are neighbours in the cyclic order 1,2,…,m,1. Hence N determines this
cyclic order up to reversal. Moreover, for every linear order obtained by
cutting the cyclic order at any place, in either direction, there is a
reorientation of N that is alternating for it, unique up to reorienting all
elements.

*Proof.* In A_r(m) the circuits are all (r+1)-subsets, with signs alternating
along the order. For e < f and a circuit with k elements strictly between them,
X_eX_f = (−1)^{k+1}. Let p elements lie between e and f and q = m−2−p outside.
The possible k are all integers from max(0, r−1−q) to min(p, r−1). There is
only one possible value iff these ends agree. If the lower end is 0, this means
p = 0. If the lower end is r−1−q > 0, it equals r−1 iff q = 0, and it equals p
iff m = r+1, which is excluded. So X_eX_f is constant iff p = 0 or q = 0; if at
least two values occur, consecutive k give opposite signs. The graph of
inseparable pairs is thus an m-cycle, m ≥ 4, which determines the cyclic order
up to reversal.

Moving the last element m to the front changes an alternating signature on
circuits containing m into one that is alternating after multiplying the sign
of m by (−1)^{r+1}. This factor is the same for all circuits, so a
reorientation of m (if needed) works. Reversing the order keeps signatures
alternating. If two reorientations of N are alternating for the same order,
their quotient s ∈ {±}^m satisfies s_e s_f = 1 whenever some circuit contains e
and f, which holds for all e, f. So s is constant. ∎

**Lemma 5 (gluing deletions).** Let M be uniform of rank r ≥ 2 on n ≥ r+4
elements. If M\e is cyclic for every e, then M is cyclic.

*Proof.* Let σ_e be the cyclic order of M\e, determined up to reversal. For
e ≠ f, both σ_e − f and σ_f − e are cyclic orders of M\{e,f}, which has
n−2 ≥ r+2 elements, so by Lemma 4 they agree up to reversal. Fix a and a
direction of σ_a, and direct every other σ_e so that it agrees with σ_a on
E∖{a,e}. For e, f ≠ a, the directed orders σ_e and σ_f agree up to reversal on
E∖{e,f} and agree as directed orders on E∖{a,e,f}, which has n−3 ≥ 3 elements.
Hence they agree on E∖{e,f} as directed orders.

For distinct x, y, z put [x,y,z] if this triple is in directed cyclic order in
σ_e for some, equivalently every, e ∉ {x,y,z}. The axioms of a cyclic order
(cyclic symmetry, asymmetry, totality, transitivity) involve at most four
elements each. As n ≥ 6, each instance can be read in some σ_e. So [·,·,·] is a
cyclic order σ on E with σ − e = σ_e for all e.

Cut σ to a linear order. By Lemma 4 there is s^e ∈ {±}^{E∖e}, unique up to a
global sign, such that reorienting M\e by s^e makes it alternating for this
order. For e ≠ f the restrictions of s^e and s^f to E∖{e,f} both do this for
M\{e,f}, hence agree up to a global sign. Normalize every s^e (e ≠ a) to agree
with s^a on E∖{a,e}. Then s^e and s^f agree on the nonempty set E∖{a,e,f},
hence on E∖{e,f}. So there is s ∈ {±}^E with s|_{E∖e} = s^e for all e. After
reorienting M by s, every M\e is alternating for the linear order. Every
circuit of M has r+1 < n elements, so it is a circuit of some M\e and
alternates. So M is A_r(n) after reorientation. ∎

**Lemma 6 (gluing contractions).** Let M be uniform of rank r ≥ 4 on n ≥ r+2
elements. If M/h is cyclic for every h, then M is cyclic.

*Proof.* M* has rank n−r ≥ 2 on n ≥ (n−r)+4 elements, and M*\h = (M/h)* is
cyclic by (Q4). By Lemma 5, M* is cyclic, hence so is M. ∎

Lemma 6 is used as follows: *a non-cyclic uniform M of rank r ≥ 4 on n ≥ r+2
elements has an element h with M/h non-cyclic.*

## 3. Rank three

**Lemma 7.** Let M be uniform of rank 3 on n ≥ 4 elements with κ(M) > 0. Then M
is cyclic. In particular κ(M) = 0 for non-cyclic M, and Theorem A holds for
simple arrangements with d = 2.

*Proof.* Reorient so that (+,…,+) is a complete tope. By (Q1), applied to this
tope and to its n neighbours, no circuit X has all signs equal, and none has
exactly one sign different from the others. So every circuit (four elements)
has two + and two −. Take the element 1. Since (+,…,+) and its neighbour at 1
are topes, (+,…,+) is a tope of the rank 2 matroid M/1. By (Q5), M/1 is given
by vectors in an open half-plane; label the other elements 2,…,n by angle so
that χ(1,i,j) = + for 2 ≤ i < j. For 2 ≤ i < j < k the circuit on {1,i,j,k} has
signs, up to a global sign,

    (χ(i,j,k), −χ(1,j,k), χ(1,i,k), −χ(1,i,j)) = (χ(i,j,k), −, +, −),

so χ(i,j,k) = +. Thus χ = + on all increasing triples and M is A_3(n).

For n ≥ 5, C_2(n) = 1, so every simple arrangement has at most C_2(n) complete
cells by (Q6), with equality iff it is cyclic. For n = 3, 4 use Lemma 3. ∎

## 4. Non-simple arrangements

**Lemma 8.** Let r ≥ 3, n ≥ r+1, let Z be an r-subset of {1,…,n} and
p ∈ {±}^Z. Then there is a complete tope T of A_r(n) such that T, or T^e for
some e, restricts to p on Z.

*Proof.* By (Q1), the topes of A_r(n) are the sign vectors with at most r−1
sign changes along 1,…,n. One reversal creates at most two new changes, so
every sign vector with at most r−3 changes is a complete tope. For q ∈ {±}^Z
let T_q ∈ {±}^n extend q by giving each e ∉ Z the sign of the largest element
of Z below e, or the sign of min Z if there is none. T_q has as many changes as
q. Let c ≤ r−1 be the number of changes of p.

* c ≤ r−3: take T = T_p.
* c = r−1: the signs of p alternate. As r ≥ 3, Z has an interior element z.
  Reversing it gives q with r−3 changes. T_q is complete and (T_q)^z restricts
  to p.
* c = r−2: p has r−1 ≥ 2 blocks of equal signs on r elements, so exactly one
  block has two elements and some block is a singleton {z}. Reversing z removes
  at least one change, so q has at most r−3 changes. T_q is complete and
  (T_q)^z restricts to p. ∎

**Lemma 9.** Let d ≥ 2 and n ≥ d+1. Suppose every uniform M′ of type (d,n) has
κ(M′) ≤ C_d(n), with equality only if M′ is cyclic. Then every non-uniform
oriented matroid M of type (d,n) has κ(M) < C_d(n).

*Proof.* If n = r then M is uniform, so n ≥ r+1. Take M′ from (Q7). If
T ∈ 𝒯(M) and X is a circuit of M′, choose a circuit Y of M conformally
contained in X. T is orthogonal to Y, so T agrees with Y somewhere on Y and
disagrees with it somewhere on Y; the same holds for X. By (Q1) T ∈ 𝒯(M′).
So 𝒯(M) ⊆ 𝒯(M′), every complete tope of M is complete in M′, and
κ(M) ≤ κ(M′) ≤ C_d(n).

Suppose κ(M) = C_d(n). Then M′ is cyclic and M, M′ have the same complete
topes. Relabel and reorient M and M′ simultaneously so that M′ = A_r(n). Since
M is not uniform, some r-set Z is dependent and contains the support of a
circuit Y of M. No tope of M restricts to Y on its support. But if T is a
complete tope of A_r(n), it is a complete tope of M, so T and all T^e are topes
of M. By Lemma 8 (r = d+1 ≥ 3) these restrict onto all of {±}^Z, including
patterns that extend Y. This is a contradiction. ∎

(Arrangements with repeated pseudohyperplanes, if allowed, have no complete
cell: a tope cannot be reversed in one of two parallel elements only.)

## 5. The finite computation

Write T(d,n) for the maximum of κ(M) over non-cyclic uniform M of type (d,n).

### 5.1 The search and why it is exhaustive

Let N be a uniform oriented matroid of rank r ≥ 2 on m = n−1 elements, and M a
uniform one-element extension, M\h = N. M is determined by N and the signs
σ(S) = χ_M(S,h), S running over the (r−1)-subsets of E(N). Reorienting h
replaces σ by −σ, so we fix the sign of one σ(S). Given N, K and t, the search
lists all σ for which κ(M) ≥ K and κ(M/h) ≤ t. It uses only these necessary
conditions.

1. (Q3) with z = h: a condition on three values of σ for every (r−2)-set X and
   a, b, c ∉ X.
2. *Topes of M.* Let U be a tope of N and s a sign. For an (r−1)-set S let Y_S
   be the cocircuit of N vanishing exactly on S, with Y_S(e) = χ(S,e). Then
   (U,s) is a tope of M **iff** there are S and ε ∈ {±} such that εY_S agrees
   with U outside S and εσ(S) = s. Indeed, the cocircuit of M with zero set S
   is Ŷ_S = (Y_S, σ(S)). If S, ε are as stated, choose a tope of M of the form
   (U,s′); then εŶ_S ∘ (U,s′) = (U,s) is a tope by (Q2). Conversely, if (U,s)
   is a tope, it is a composition of conformal cocircuits of M, and one of
   them is nonzero at h. Its zero set is an (r−1)-set S ⊆ E(N), so it is εŶ_S
   for some ε, and it has the required properties.
3. *Counting.* By Lemma 1 every complete tope of M restricts to a complete tope
   of N. For U complete in N, (U,s) is complete in M iff (U,+), (U,−) and all
   (U^e, s), e ∈ E(N), are topes of M. When σ is partially known, a side (U,s)
   is *dead* if for one of these m+2 sign vectors every pair (S,ε) in item 2 is
   already assigned the wrong sign. Let `one` and `both` be the numbers of
   complete cells ±U of N with at least one, respectively two, sides not dead.
   Since the number of cells with two complete sides is two(h) ≤ κ(M/h) ≤ t,

       κ(M) ≤ one + min(both, t).

   The branch is dropped if this is less than K.

The search assigns the σ(S) one after another (both signs each time), closes
under condition 1 after each step (when two of the three signs are equal the
third is forced to be opposite), and drops branches only by conditions 1 and 3.
When all σ(S) are assigned, `one + both` equals κ(M). So the list contains every
M with κ(M) ≥ K and κ(M/h) ≤ t.

For N = A_r(m), inserting h before position j gives σ_j(S) = (−1)^{#{s∈S: s≥j}},
j = 0,…,m−1, the element positions being 0,…,m−1. These extensions are cyclic.
Any solution not among ±σ_j is recorded as possibly non-cyclic.

### 5.2 Results

Each line is the output of the external script. The base N is the cyclic matroid with
n−1 elements unless stated otherwise.

| | (d,n) | κ(N) | K | t | recorded solutions |
|---|---|---|---|---|---|
| F1 | (3,7) | 8 | 6 | none | none |
| F2 | (3,8) | 7 | 7 | 0 | none |
| F3 | (3,9) | 8 | 8 | 0 | none |
| F4 | (4,8) | 29 | 29 | 5 | none |
| F5 | (4,9) | 31 | 35 | 6 | none |
| F6 | (4,10) | 37 | 44 | 7 | none |
| F7 | (5,9) | 80 | 98 | 28 | 912 (up to the sign of h), all with κ = 98 |
| F8 | (5,10) | 102 | 132 | 34 | none |
| F9 | (5,10), N any solution of F7 | 98 | 132 | 34 | none |

For F9 the 912 solutions are first sorted by explicit isomorphisms (choose
another element as h, read off the cyclic order of the deletion by Lemma 4,
reorient it to A_6(8), read off σ). Solutions are identified only when such an
isomorphism has been constructed. This leaves 11 representatives, and F9 is run
for each of them.

### 5.3 Consequences

**Proposition 10.** T(3,7) ≤ 5, T(3,8) ≤ 6, T(3,9) ≤ 7, T(4,8) ≤ 28,
T(4,9) ≤ 34, T(4,10) ≤ 43, T(5,9) ≤ 98, T(5,10) ≤ 131.

*Proof.* Let M be non-cyclic, uniform of the given type. In each case r ≥ 4 and
n ≥ r+2, so Lemma 6 gives h with M/h non-cyclic. Then κ(M/h) ≤ T(d−1,n−1), and
κ(M\h) ≥ κ(M) − T(d−1,n−1) by Lemma 1. For d = 3, κ(M/h) = 0 by Lemma 7.

* (3,7): M\h has 6 = r+2 elements and is cyclic (Lemma 3). F1 gives κ(M) ≤ 5.
* (3,8): if κ(M) ≥ 7, then κ(M\h) ≥ 7 > T(3,7), so M\h is cyclic. This
  contradicts F2.
* (3,9): if κ(M) ≥ 8, then κ(M\h) ≥ 8 > T(3,8), so M\h is cyclic. This
  contradicts F3.
* (4,8): M\h has 7 = r+2 elements and is cyclic, and κ(M/h) ≤ T(3,7) ≤ 5. F4
  gives κ(M) ≤ 28.
* (4,9): if κ(M) ≥ 35, then κ(M/h) ≤ T(3,8) ≤ 6 and κ(M\h) ≥ 29 > T(4,8), so
  M\h is cyclic. This contradicts F5.
* (4,10): if κ(M) ≥ 44, then κ(M/h) ≤ T(3,9) ≤ 7 and κ(M\h) ≥ 37 > T(4,9), so
  M\h is cyclic. This contradicts F6.
* (5,9): M\h has 8 = r+2 elements and is cyclic, and κ(M/h) ≤ T(4,8) ≤ 28. By F7
  κ(M) ≤ 98. Moreover every non-cyclic M of type (5,9) with κ(M) = 98 is
  isomorphic to one of the solutions of F7.
* (5,10): suppose κ(M) ≥ 132. Then κ(M/h) ≤ T(4,9) ≤ 34 and κ(M\h) ≥ 98. If M\h
  is cyclic, this contradicts F8. Otherwise κ(M\h) = 98 and M\h is isomorphic to
  a solution of F7. This contradicts F9. ∎

**Proposition 11.** T(5,11) ≤ 175.

*Proof.* Let M be non-cyclic of type (5,11) with κ(M) ≥ 176 = C_5(11). Take h
with M/h non-cyclic (Lemma 6). Then κ(M/h) ≤ T(4,10) ≤ 43, so
κ(M\h) ≥ 133. But every uniform matroid of type (5,10) has κ ≤ 132: cyclic ones
have C_5(10) = 132, and the others at most 131. ∎

## 6. Conclusion

**Proof of Theorem B.** Let d ≥ 3 and assume (1) and (2). We show by induction
on n ≥ 2d+1 that every uniform M of type (d,n) has κ(M) ≤ C_d(n), with equality
only if M is cyclic. For n = 2d+1 this is (2). Let n ≥ 2d+2 and let M be
uniform with κ(M) ≥ C_d(n). For every h, assumption (1) with m = n−1 ≥ 2d+1 and
Lemmas 1 and 2 give

    κ(M\h) ≥ κ(M) − κ(M/h) ≥ C_d(n) − C_{d−1}(n−1) = C_d(n−1).

By the induction hypothesis κ(M\h) = C_d(n−1) and M\h is cyclic. This holds for
every h, and n ≥ 2d+2 ≥ d+5 = r+4, so M is cyclic by Lemma 5. Then
κ(M) = C_d(n) by (Q6). This completes the induction. Non-simple arrangements
have strictly fewer than C_d(n) complete cells by Lemma 9.

For the last statement of Theorem B, assume Conjecture 4.4 for all pairs with
d+1 ≤ n ≤ 2d+1, d ≥ 2. We prove it for all n ≥ d+1 by induction on d. For d = 2
it is Theorem A. For d ≥ 3, assumption (1) is the induction hypothesis (as
2d+1 ≥ d) and assumption (2) is the case n = 2d+1, so the first part of
Theorem B gives all n ≥ 2d+1. The converse is trivial. ∎

**Proof of Theorem A.** By Lemma 9 it is enough to treat uniform M. Lemma 9
applies for every (d,n) in the range, since the uniform case is proved below for
the same (d,n).

* *d = 2*: Lemma 7.
* *d = 3*: for n ≤ 6 = r+2 all uniform M are cyclic (Lemma 3). For n = 7,
  T(3,7) ≤ 5 < 7 = C_3(7). For n ≥ 8 use Theorem B; its assumption (1) is the
  case d = 2 and (2) is n = 7.
* *d = 4*: n ≤ 7 by Lemma 3; T(4,8) ≤ 28 < 31 = C_4(8);
  T(4,9) ≤ 34 < 37 = C_4(9); n ≥ 10 by Theorem B, with (1) from d = 3.
* *d = 5*: n ≤ 8 by Lemma 3; T(5,9) ≤ 98 < 102 = C_5(9);
  T(5,10) ≤ 131 < 132 = C_5(10); T(5,11) ≤ 175 < 176 = C_5(11); n ≥ 12 by
  Theorem B, with (1) from d = 4.

In every case cyclic matroids attain C_d(n) by (Q6). For n ≥ 2d+1 this value is
Σ_{i=0}^{d−2} C(n−1,i), which is Roudneff's bound. ∎

There is no circularity: the d = 2 case of Theorem A used in Theorem B is
Lemma 7 with Lemma 9, and neither depends on Theorem B.

## 7. What the external script checks

* F1–F9, with the recorded solutions compared to the explicit cyclic ones.
* A control: for (4,9), K = 35 and no bound t, the search finds exactly the 8
  cyclic extensions.
* The search routine against plain enumeration of all sign vectors σ for rank 3,
  5 → 6 elements, with κ recounted directly from the circuits.
* κ = 98 for the 11 representatives, recounted directly from the circuits.
* Lemma 2 for 3 ≤ d < 60, the values C_d(n) for d ≤ 5 and n ≤ 11, Lemma 8 for
  small r and n, and the numerical inequalities of Section 5.3.

Sections 1–4 and 6 are proved by hand; only Proposition 10 depends on the
computer search.

## 8. Relation to the source

The source proves the bound for d = 4 by examining all 9,276,595 reorientation
classes of type (4,9), and verifies uniqueness for d = 2, n ≤ 10; d = 3, n ≤ 7;
d = 4, n ≤ 9. Theorem A adds the bound for d = 5 and uniqueness for
2 ≤ d ≤ 5 at every n ≥ d+1.

The cutoff 2d+1 already occurs in Roudneff’s reduction for the upper bound
(Conjecture 1.1 and Proposition 3.1 of Hernández-Ortiz, Knauer, Montejano
and Scheucher, arXiv:2303.14212). For fixed d ≥ 2, checking the bound for
simple arrangements at size 2d+1 suffices for the bound at every n ≥ 2d+1.
This leaves open which arrangements attain it.

Theorem B carries the equality case through the induction in Section 6.
For d ≥ 3 it uses the bound for simple arrangements in dimension d−1 at
every m ≥ 2d+1 and the bound with cyclic uniqueness for simple arrangements
in dimension d at size 2d+1. It gives both conclusions for all arrangements
in dimension d at every n ≥ 2d+1. Thus Conjecture 4.4 for every d ≥ 2 and
n ≥ d+1 is equivalent to its restriction to d+1 ≤ n ≤ 2d+1 in every such
dimension. The general conjecture remains open for d ≥ 6.
