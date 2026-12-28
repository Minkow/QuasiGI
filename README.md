# Finite quasigroup isomorphism

Lean 4 companion to *Finite quasigroup isomorphism in $n^{O((\log n)^{1-\varepsilon})}$ time*, by Minyu Chen and Guoqiang Li.

**The paper proves Theorem 1.1 unconditionally.** For two quasigroup tables of order $n$, the algorithm computes the full isomorphism coset in deterministic time $2^{O((\log n)^{2-\varepsilon})}$ for an absolute $\varepsilon>0$. If the coset is empty, the paper gives a certificate with length and verification time within the same bound.

## What Lean verifies

The [current Lean proof](order/Conclusion.lean) takes a single order bound as an explicit input. The [two published theorems below](#external-group-theory) supply it. The [archived proof of Theorem A.1](#reading-the-frozen-proof) uses the five inputs listed in the paper.

| Part of the argument | Scope of the proof |
| --- | --- |
| [Search correctness](Supplement/AllOrders/Output.lean) | Lean checks exact rejection, the returned isomorphism, generators of the full source automorphism group and the coset membership test. The [specifications](Supplement/AllOrders/Conclusion.lean) also cover Latin square isotopy, main-class equivalence and groups given by Cayley tables. |
| [Group theory used by the search](Supplement/SimpleOrders/Bound.lean) | Lean derives the primitive linear law needed at coefficient 40 from the order bound below. The [projective law](Supplement/Realization/Conclusion.lean) is proved independently of that bound. |
| [Operation counts](#operation-counts) | Lean bounds the specified calls, scans, comparisons and sifts, including work on failed candidates. The concrete saving $10^{-12}$ applies to this count. |
| [Colors](#additional-colors) and [rejection records](#structural-rejection-records) | For every positive order and fixed arity bound, Lean checks array validation, joint color ranks for finite families, the length of structural rejection records and the [operation count for their readers](#verification-counts). |
| Bit complexity of Theorem 1.1 | The paper accounts for implementing the operations in bits and for verifying full computation transcripts. The Lean operation counts alone do not establish these time bounds. |

## External group theory

For a finite nonabelian simple group $T$, let $\mu(T)$ be the least index of a proper subgroup. The premise [`SimpleOrders.Residual`](Supplement/SimpleOrders/Bound.lean) of [`OrderBounds.finiteColors`](order/Conclusion.lean) requires

$$
|\operatorname{Aut}(T)|\le\mu(T)^{16}
$$

only for groups left after excluding alternating groups, the [explicit models](Supplement/Residual.lean) and the groups satisfying [`Supported`](Supplement/SimpleOrders/Bound.lean). Two published results imply a stronger bound for every nonalternating $T$ outside the classical families.

1. Choose a subgroup $B$ of index $\mu(T)$. Minimality makes $B$ maximal, and simplicity makes its core trivial. The action of $T$ on $T/B$ is therefore primitive and faithful. Since $T$ is neither alternating nor classical, the action is non-standard. [Burness, Liebeck and Shalev, Corollary 1](https://www.ma.imperial.ac.uk/~mwl/basefinal.pdf#page=2) gives a base of at most seven points. Their images determine an element of $T$, so $|T|\le\mu(T)^7$.
2. [Jaikin-Zapirain and Pyber, Lemma 2.6](https://annals.math.princeton.edu/wp-content/uploads/annals-v173-n2-p04-p.pdf#page=6) gives $|\operatorname{Out}(T)|\le\mu(T)$.

Since $T$ is centerless, $|\operatorname{Aut}(T)|=|T|\,|\operatorname{Out}(T)|\le\mu(T)^8$. The two published results are external to this formalization. Lean checks [the deduction of the order bound](Supplement/StandardSocles/Inputs.lean) from their restricted statements and [the search theorem from those statements](order/Conclusion.lean). See [the precise hypotheses and their use](order/README.md#the-link-to-published-group-theory).

## Which version to check

* **Current proof.** Start with [`OrderBounds.search` and `OrderBounds.finiteColors`](order/Conclusion.lean). The [replay instructions](#checking-the-lean-proofs) include the separate build for the single order bound.
* **Theorem A.1 in the paper.** The paper links to the [archived snapshot](https://github.com/Minkow/QuasiGI/tree/a1-ecd901d72fde1fd1). The [sources of its five inputs](#reading-the-frozen-proof) include three published results and two propositions proved in Appendix B.
* **Alternative proof.** [`Inputs.finiteColors`](Supplement/Ranking/Conclusion.lean) uses [four inputs](#representation-laws-in-the-four-field-build), or [three via a common base bound](#a-common-hypothesis-for-both-order-estimates). The independent [table bound](#a-table-coefficient-of-12) needs only a bound on the nonabelian part of each outer group.

## Operation counts

For mathematical tables, [Inputs.allOrders](Supplement/AllOrders/Conclusion.lean) gives a [common bound](Supplement/AllOrders/Threshold.lean) on the search count and the structural record length. For fixed arity bound $k$ it has the form

$$
A_k\,2^{B(\log_2 n)^{2-10^{-12}}}.
$$

[OperationBound.lean](Supplement/OperationBound.lean) identifies $B=6(8\cdot10^{15})+68+F(40)$, with $F(c)=5569+32\max(c,6)$. The proof verifies the shift $F(\max(c,6)+1)=F(c)+32$ for every $c$. For sufficiently large orders, `Inputs.range` gives the original and colored search specifications and structural records for every saving satisfying $0<16\varepsilon<25/10^{12}$. Only the fixed saving in the display above is used in the all-orders and array statements.

The proof chooses a uniform threshold by existence. Below it, [direct comparison](Supplement/AllOrders/Direct.lean) charges a predicate test and two arrays of color positions per candidate, plus the [actual compression sifts](Supplement/AllOrders/Cost.lean). Above it, the bound is inherited from the large-order search. The threshold is not computed. These proofs do not establish a bit-time bound.

### Matrix requests in a position comparison

One count measures the calls of a solver with a new budget. Another bounds the requests recorded by the original comparison. The distinction matters on a block whose reserve is only partly spent.

Let $a=\dim_{\mathbb F_p}M$. In [Mixed.Actions](lean/Quasigroup/MixedData.lean) two commuting actions give the action of the source group via two homomorphisms. The second ambient group is finite soluble and its operators satisfy the [product identity](lean/Quasigroup/CycleIdentity.lean) $\prod_{i=1}^N(g^i-1)=0$. On a permutation module of degree at most $N$, each coordinate has period at most $N$, giving the identity. It persists on sections. The source need not be soluble or project onto the two groups independently. For a [supplied matrix solver](lean/Quasigroup/MixedProblem.lean), [MixedDimension.complete](Supplement/MixedDimension/Conclusion.lean) returns the full solution coset within $(1+N)a^{10}$ calls. The bound includes the reserves assigned to visited blocks. `agrees` identifies solution sets, leaving the counters, representatives and generators free to differ. `original_bound` needs no positivity assumption on $N$. At $N=0$ the empty product forces $M=0$.

At the stopping test of the [original search](Supplement/MixedDimension/Search.lean), let $Q$ be the current linear image modulo its free cyclic subgroup $Z$. Its growing abelian normal subgroup $R$ satisfies $[Q:C_Q(R)]\le |R|^4$ by [conjugation on the chief factors](Supplement/MixedDimension/Chief.lean) and [the soluble linear bound](Supplement/TableWeight/Soluble.lean). Distinct elements of $C_Q(R)$ label independent nonzero subspaces of the additive endomorphism space of $M$. Hence $|R|\le |C_Q(R)|\le a^2$. Since $|Z|\le N$, the enumeration costs at most $Na^2(a^2)^4=Na^{10}$. For $k$ permuted summands of dimension $b$, the [permutation traversal](Supplement/MixedDimension/Bill.lean) visits at most $k^6$ leaves and $k^7$ nodes, so $k^6 b^{10}\le (kb)^{10}$.

[Requests.measured](Supplement/MixedDimension/Replay.lean) bounds the unmodified `MatrixCost.replay` by $Na^{10}$ matrix requests. Given a charge of at most $b$ internal units per request, their total is at most $bNa^{10}$. A [single potential](Supplement/MixedDimension/Flag.lean) covers the whole flag for each representative. A failed comparison itself counts. Its unvisited suffix contributes nothing.

Write $U=\lceil(Ld)^{2-\sigma}\rceil$, $I=\lfloor 2Ld^2/z\rfloor$ and $S=\lceil(Ld)^\sigma\rceil$. In a section of a permutation module $a\le N\le 2^U$. The natural index costs at most $2^{28U}$ and the first restriction costs at most $2^I$. A matched row supplies the prime bound for an active call. The [soluble and unmatched cases](Supplement/MixedDimension/Policy.lean) require no such match.

[DigitRequests.requests](Supplement/MixedDimension/Receipt.lean) covers arbitrary terminal data. [ShearRequests.at_order](Supplement/ShearRequests/Order.lean) gives both estimates on **the same comparison instance**. With the data selected by the shear plan, each representative contributes its internal digits followed by its outer digits. [Projecting those rows](Supplement/ShearRequests/Projection.lean) recovers the original outer list in order, including prefixes cut short by failure. The mixed fees, matrix requests and internal work add exactly. The terminal charge occurs once. For either log with $k$ executed digits the bounds are

$$
r_m\le k\,2^{I+39U},\qquad
w_m\le 2^{22U}r_m\le k\,2^{I+61U}.
$$

For the grouped comparison, put $\beta=\max(c,6)+5$ and $E_0=I+(\beta+30)U$. Even retaining the old mixed fees $F$, the terminal count $t_0$ and this log satisfy

$$
t_0+k+F+r_m+w_m\le 2^{E_0+I+1+S+112U}.
$$

The [rank condition](Supplement/MixedDimension/Order.lean) gives $d\ge43$, hence $U+1\le(9/8)L^2(\log_2 n)^{2-\varepsilon}$ in the stated range. These local counts still require the stated scale, position data and window hypotheses. [OrderBounds.position](order/Conclusion.lean) supplies both group-theoretic inputs from the same residual inequality as the search. The frozen search keeps its existing reserves and global coefficient.

## Raw arrays

[Inputs.grids](Supplement/Grids/Conclusion.lean) covers [two entry points](Supplement/Grids/Run.lean) that first check the dimensions, entries and both cancellation laws of each multiplication array. A [marker vector](Supplement/Grids/Line.lean) detects repetitions along a row or column. The exact [charge for a valid array](Supplement/Grids/Validate.lean) is $1+n+8n^2$. It counts the dimension tests, marker initialization, entry and range checks, marker tests and updates. On failure the test stops. The second array is skipped if the first fails. Colors are supplied on their specified domains.

[The contract](Supplement/Grids/Contract.lean) distinguishes three outcomes for each entry point.

| Outcome | Search | Record reader |
| --- | --- | --- |
| An array is invalid | `none` | `none` |
| Both arrays are valid and the coset is empty | `some none` | `some true` for the unique prescribed stream, `some false` for every other stream |
| Both arrays are valid and a solution exists | `some (some (a,L))` | `some false` for every stream |

Here $a$ is a representative and $L$ generates the source stabilizer. With both array checks included, the [bounds](Supplement/Grids/Cost.lean) are 21 times the displayed bound for search and 22 times for reading any stream. Both constants also cover order one. These charges count operations on arrays of natural numbers. They omit serialization and bit costs.

## Representation laws in the four-field build

[Inputs.concrete](Supplement/Search.lean) proves the search specification of Theorem A.1 at coefficient 40 under four explicit hypotheses. The proof of the primitive law uses only the fourth input. The [standalone primitive law](Supplement/Threshold/Primitive.lean) also follows from one test on abstract simple groups. **The projective law is proved independently of all four.**

The four hypotheses exclude the alternating groups $A_n$ for $n\ge5$ and every [explicit model](Supplement/Residual.lean) treated here. These include **all classical models** in every dimension over finite fields, the [Suzuki groups](#suzuki-groups), the [small Ree groups](#small-ree-groups), [split and cubic hexagon presentations](#deriving-the-actions-from-the-interval-inclusions), [simply laced fork presentations](#from-the-fork-relations-to-the-order-estimates), [rank-four presentations with two root lengths](#a-rank-four-presentation-with-two-root-lengths), [eight-root presentations](#eight-roots-with-a-suzuki-panel) and [actions on 11, 12, 22, 23 and 24 letters](#actions-on-11-12-22-23-and-24-letters). A classical model is the derived group of one of the specified matrix groups modulo its center. Every nonabelian simple [quotient](Supplement/LinearPair/Quotients.lean) of $\mathrm{SL}_n(K)$ [has a classical presentation](Supplement/PolarIndex/Reduction.lean). The [two-generator proof](Supplement/Residual.lean) uses no assumption on the other simple groups.

For the permutation estimate the acting group must also have order above $2^{26}$. For the fourth input, write $\mu(T)$ for the least index of a proper subgroup and put $h(t)=\max(2^{40},\mu(T),\operatorname{ord}(t))$. The [additional test](Supplement/Threshold/Tests.lean) excludes any $T$ for which $|\operatorname{Aut}(T)|\le h(t)^{40}$ for some $t\in T$. Given the second input, $|T|\le h(t)^{20}$ suffices. These exclusions are invariant under abstract isomorphisms.

| Parameter | Remaining hypothesis |
| --- | --- |
| [Permutation](Supplement/Index/Residual.lean) | The order estimate below for a faithful primitive coset action of an almost simple group with socle $T$ |
| [Generation](Supplement/Residual.lean) | Two generators for $T$ outside the [hexagon](#two-generators-from-a-hexagon-pinning), [fork](#two-generators-at-a-simply-laced-fork), [two-length path](#two-generators-along-a-path-with-two-root-lengths) and [linear–Suzuki](#eight-roots-with-a-suzuki-panel) presentations |
| [Outer groups](Supplement/Residual.lean) | Solvability of $\operatorname{Out}(T)$ outside the [positive root](#the-stabilizer-of-opposite-chambers) and [arbitrary-rank chamber](#a-chamber-criterion-in-arbitrary-rank) presentations |
| [Automorphism order](Supplement/Threshold/Input.lean) | $\lvert\operatorname{Aut}(T)\rvert\,(\lvert D\rvert-1)\le \lvert V\rvert^{40}$ for a faithful dense $D$-linear action of a quasisimple group $G$ with $G/Z(G)=T$ and $\dim_D V\ge40$ |

**Primitive linear groups alone.** In `primitive_of_automorphisms` the order hypothesis excludes every explicit model. A sufficient [abstract group bound](Supplement/Threshold/Input.lean), `SimpleOrderInput`, gives `primitive_of_test` for every prime. It excludes `Hexagon.Covered` in addition to the explicit models. The proofs construct the generating pairs they use after identifying the relevant family. The second hypothesis is still used by the permutation group arguments in the frozen search.

The first three statements concern finite nonabelian simple groups. In the last, $D$ and $V$ are finite, and density means that the ring generated by the group contains all $D$-linear endomorphisms. These four inputs are parameters of the alternative Lean proof. `Inputs.of_simple_order` accepts the purely group-theoretic alternative that every remaining simple group passes the test. `Inputs.of_linear_order` accepts the previous bound $|G|\le |V|^{19}$ and `Inputs.of_full` accepts the original four broad hypotheses.

* **Primitive law.** [SectionCost.lean](Supplement/SectionCost.lean) uses successive centralizers in a maximal normalized scalar field to isolate a normal quasisimple group $G$. [Threshold/Primitive.lean](Supplement/Threshold/Primitive.lean) works on a single simple submodule. The same comparison proves the index bound and gives the additive embedding. For alternating central quotients the proof constructs the permutation subquotient and recovers the [fully deleted module](Supplement/PermutationModel.lean). For a [classical group](Supplement/ClassicalPresentation.lean) it proves [perfection](Supplement/NaturalPerfect.lean) of the derived image and [descends the natural representation](Supplement/ScalarDescent.lean) from a common extension field.
* **Projective law.** [Recognition](Supplement/Recognition/Conclusion.lean) proves the numerical identification needed by the [common-coordinate construction](Supplement/RowIdentification.lean). [Realization](Supplement/Realization/Conclusion.lean) proves the automorphism statement for the specified rows. [ScalarCenter.lean](Supplement/ScalarCenter.lean) identifies its projective matrices. [ProjectiveGenerators.lean](Supplement/ProjectiveGenerators.lean) lifts the actions of individual generators, [AutomorphismClosure.lean](Supplement/AutomorphismClosure.lean) composes them, and [FormDual.lean](Supplement/FormDual.lean) removes the dual alternative for the form groups. The remaining dual action is transported to the [prime field](Supplement/PrimeDual.lean).
* **Characteristic two.** [OddLift.lean](Supplement/OddLift.lean) proves that the odd orthogonal action fixes its polar radical pointwise and induces the full symplectic group on the quotient. The primitive reduction uses the fixed line to exclude the original odd-dimensional action. [DeletedRefinement.lean](Supplement/DeletedRefinement.lean) proves the criterion for an invariant binary quadratic refinement on the fully deleted permutation module.

### A common hypothesis for both order estimates

[Inputs.of_bases](Supplement/Search.lean) takes three external results. The hypotheses on generating pairs and outer automorphisms stay the same. [BaseInput](Supplement/Bases/Reduction.lean) replaces both remaining hypotheses. For a residual simple group $T$, take any $\operatorname{Inn}(T)\le J\le\operatorname{Aut}(T)$ of order greater than $2^{26}$. In each faithful primitive action of $J$ on $d>1$ points, assume there is a set with trivial pointwise stabilizer and size at most

| Degree | Base size bound |
| --- | --- |
| $d\le24$ | 7 |
| $25\le d<32$ | 5 |
| $32\le d$ | 6 |

Lean checks the following implications.

* A [base](Supplement/Bases/Tuple.lean) of size $k$ gives $|J|\le d^k$ by restriction to the base. Faithfulness and the order cutoff force $d\ge11$. Up to degree 24 the two-copy charge pays for seven points. At degrees 25 and 32 the one-copy charge pays for five and six points respectively.
* Take $J=\operatorname{Inn}(T)$ and [a maximal subgroup of least index](Supplement/Bases/Minimum.lean). Above the cutoff, $|T|\le\mu(T)^7$. Below it, $2^{40}$ in the height suffices. The residual generating pair gives $|\operatorname{Aut}(T)|\le|T|^2$, proving the abstract test. This step does not require extending the least-index action to all of $\operatorname{Aut}(T)$.

**Literature boundary.** The base bounds are hypotheses in Lean. In the terminology of [Burness, *J. Algebra* 516 (2018), 38–74](https://doi.org/10.1016/j.jalgebra.2018.08.032), the excluded alternating and classical socles contain the standard actions. For the other actions the [introduction and Theorem 1](https://seis.bristol.ac.uk/~tb13602/docs/basesix_3.pdf#page=2) give the bound seven, equality only in degree 24, and the list for size six. The $M_{23}$ case has order [below the cutoff](https://brauer.maths.qmul.ac.uk/Atlas/v3/spor/M23/). Each of [$Co_3$](https://brauer.maths.qmul.ac.uk/Atlas/v3/spor/Co3/), [$Co_2$](https://brauer.maths.qmul.ac.uk/Atlas/v3/spor/Co2/) and [$Fi_{22}$](https://brauer.maths.qmul.ac.uk/Atlas/v3/spor/F22/) has order greater than $2^{30}$, so a base of six forces degree at least 32 even for an almost simple extension. The remaining size-six cases have socle $E_6(q)$ or $E_7(q)$ and degree at least 65 by the exceptional-group bound used in [Moscatiello and Roney-Dougal, §3.3](https://doi.org/10.1007/s00605-021-01599-5). These identifications and the cited classifications remain outside the formal proof.

### Orbit labels and the table weight bound

The following results can be checked independently of the four-field search. The [one-bound search](order/README.md) uses the same orbit labels and a coarser weight estimate.

**One simple factor.** At a simple layer take the orbit of the batch mark under the product of all factors except the one at position $i$. A lift transports both the tag $i$ and the orbit. [Equality for a common base](Supplement/OrbitLabels/Detection.lean) detects the correcting element at $i$ without choosing a generating pair. The product used here need not be normal in the whole group. [Numbering](Supplement/OrbitLabels/Numbering.lean) uses one orbit table per position. The [width invariant](Supplement/OrbitLabels/Route.lean) pays for the auxiliary set once per position, even if the position set is empty. The [same fourth power](Supplement/OrbitLabels/Limit.lean) of the scale bounds the number of labels.

**Composition factors.** Suppose a table group $J$ maps onto a product $D$ of nonabelian simple groups with soluble kernel $R$. For $H$ the image of $J_x$, the [orbit identity](Supplement/JointWeight/Orbit.lean) gives $[D:H]|Rx|=|Jx|$. For the sum of log least indices, [averaging](Supplement/JointWeight/Product.lean) gives

$$
4\log_2 n + 2(c_1-2)\log_2 b
$$

when all $R$-orbits have size at most $b$. Here $n$ is the table order and $c_1=\max(c_*,6)+4$. The [socle argument](Supplement/JointWeight/Socle.lean) combines each simple weight with the nonabelian part of the corresponding outer group and the cost of permuting the factors. For an alternating group on fewer than ten letters keep the full group. Otherwise use [disjoint five-letter blocks](Supplement/JointWeight/Blocks.lean). Only $\Xi$ is used monotonically on sections. The [resulting bound](Supplement/JointWeight/Tables.lean) is $10c_1\log_2 n$, with twice that bound for autotopisms and paratopisms. This gives 440 when $c_*=40$.

The [two order estimates](Supplement/JointWeight/Bounds.lean) used for this bound and the [soluble restriction](Supplement/JointWeight/Restriction.lean) follow from $|\operatorname{Out}(T)|\le\mu(T)$, where $\mu(T)$ is the least proper subgroup index. See [Jaikin-Zapirain and Pyber, Lemma 2.6](https://annals.math.princeton.edu/wp-content/uploads/annals-v173-n2-p04-p.pdf#page=6). [JointWeight.facts](Supplement/JointWeight/Criteria.lean) needs the outer order hypothesis only outside the indicated presentations. Its other hypothesis concerns short bases on the [remaining coset actions](Supplement/Fusion/Cosets.lean). Neither the cited classification result nor a bit cost for computing the orbit tables is proved by this reduction.

### A table coefficient of 12

For a finite group $J$, write $\Xi(J)$ for the sum of the binary logarithms of the orders of its nonabelian composition factors, counted with multiplicity. In $\Omega(J)$ an alternating factor contributes its degree and each other factor contributes the logarithm of its least proper subgroup index. For every faithful action on a quasigroup of order $n$ by automorphisms, [TableWeight.bound](Supplement/TableWeight/Interfaces.lean) proves

$$
\Omega(J)\le12\log_2 n.
$$

This result can be checked by importing `Supplement.TableWeight.Interfaces` alone. The [matrix application](Supplement/TableWeight/Kernel.lean) and the [natural-module recognition](Supplement/SmallIndexProof.lean) both lie outside this import.

Its only external group assumption is $\Xi(\operatorname{Out}(T))\le\log_2\mu(T)$ for each nonabelian finite simple group $T$. Either the solubility of these outer groups or the order estimate of [Jaikin-Zapirain and Pyber, Lemma 2.6](https://annals.math.princeton.edu/wp-content/uploads/annals-v173-n2-p04-p.pdf#page=6) [suffices](Supplement/JointWeight/Bounds.lean).

1. **Permutation actions.** Put $\lambda(T)=\min(\log_2|T|,3\log_2\mu(T))$, and sum this weight with multiplicity to get $\Lambda$. Both $\Lambda$ and $\Omega$ cost at most $2(m-1)$ in degree $m$. In the [primitive case](Supplement/TableWeight/OuterPerm.lean) a nonregular minimal normal subgroup $T^r$ in degree at least seven satisfies [$r\max(7,\mu(T))\le m$](Supplement/TableWeight/Width.lean). The [conjugation images](Supplement/TableWeight/Image.lean) leave room for induction on the $r$ factors.
2. **Linear actions.** If a primitive irreducible linear group $P$ on a space of size $m$ has order above $m^4/4$, [centralizer descent](Supplement/SectionCost.lean) gives a normal quasisimple subgroup $R$ with $|C_P(R)|\le m$. Write $C=C_P(R)$ and $\mu=\mu(R/Z(R))$. In fact [the restriction](Supplement/TableWeight/Conjugation.lean) gives $\mu^2|C|\le m^2$. With at least two copies of a simple summand $U$, use $\mu\le |U|$ and $|U|^2\le m$. With one copy, $C$ is abelian and acts freely on nonzero vectors. Some $C$-orbit is moved by $R$, since otherwise each element of $R$ acts by translation on each such orbit and $R$ is abelian. The stabilizer of that orbit contains $Z(R)$ but misses some element of $R$. Thus $\mu|C|\le m$. In either case the kernel, inner image and outer image have combined weight at most $\log_2|C|+4\log_2\mu\le4\log_2 m$. For the elementary weight estimate it suffices to use $|P|\le m^4$ below the original cutoff. For $m\ge16$ this leaves two bits within $(9/2)\log_2 m$. Below 16 use three generators of the space, and below four just one. The [two-bit saving](Supplement/TableWeight/Linear.lean) pays for a permuted decomposition.
3. **Table actions.** In a simple product quotient with soluble kernel, mark points moved by the last derived subgroup of the preimage of a factor. If a mark survives in the stabilizer image, a [nontrivial stabilizer](Supplement/TableWeight/Lifts.lean) fixes both the common fixed set and its [disjoint translate](Supplement/TableWeight/Fixed.lean). At least three quarters of the points are then marked. Otherwise at least half are marked and every mark is missing. The [two projection orders](Supplement/TableWeight/Cuts.lean) charge missing factors at most $3\log_2[D:H]$ for the stabilizer image $H$ in the product $D$. If one cut projects onto a whole factor, the other projects normally and must be trivial there. Otherwise both cuts pay at least one minimum index each. [Averaging](Supplement/TableWeight/Product.lean) with multipliers $4/3$ and $2$ gives $6\log_2 n$ for $\Lambda$ on the product. Indeed $(4/3)(9/2)=2\cdot 3=6$, and the orbit of the kernel has size $b$ with $b[D:H]\le n$ by the [orbit formula](Supplement/JointWeight/Orbit.lean). [Blocks of five to nine letters](Supplement/TableWeight/Letters.lean) let twice this amount cover [all three socle contributions](Supplement/TableWeight/Socle.lean). The [cell action](Supplement/TableWeight/Tables.lean) gives $24\log_2 n$ for autotopism and paratopism groups.

With the stronger outer **order** bound, [primitive_index](Supplement/TableWeight/LinearThreshold.lean) gives $[P:R]\mu(R/Z(R))\le m^2$ whenever $4|P|>m^4$. Indeed $[P:R]\le |C|\,|\operatorname{Out}(R/Z(R))|\le |C|\mu$. This estimate uses no recognition of natural representations. The same outer order bound pays for cyclic factors in the permutation estimate. The [matrix kernel](Supplement/TableWeight/Kernel.lean) has coefficient $5\cdot12=60$ under the additional [simple factor square estimate](Supplement/SimpleOrders/Conversion.lean). The two restricted [action statements](Supplement/StandardSocles/Inputs.lean) suffice for this last estimate. On the excluded groups the development proves the required solubility internally. The search still uses $c_*=40$ for representation recognition and its previous bounds for charging table actions. Neither verification requires the coefficient 12.

### The soluble restriction in a quotient

Let $f:P\to G$ be onto, $D=\ker f$ and $N\triangleleft G$. Take arbitrary lifts $T$ of generators of $N$. For a lift $g\in P$ let $C$ be the normal closure in $P$ of the commutators $[g,t]$ for $t\in T$. Write $J$ for the greatest normal subgroup of $G$ with $J\cap N$ soluble. The [membership test](Supplement/QuotientGate/Probe.lean) is

$$
f(g)\in J \quad\Longleftrightarrow\quad C^{(b)}\le D,\qquad |P|<2^{b+1}.
$$

Here $C^{(b)}$ denotes the $b$-th derived subgroup. Normal closure commutes with the surjection. Every derived step commutes with taking the image. Thus the test works even for a nonsoluble denominator and does not require the lifts to generate $f^{-1}(N)$.

The [scan](Supplement/QuotientGate/Scan.lean) uses only operations on the cover. It compresses both lists once, produces generators of $f^{-1}(J)$ and gives exactly one representative of each coset after projection. For $s$ ambient generators it uses at most $2s(r+1)r^2$ pair tests with $r=[G:J]$. The [combined theorem](Supplement/QuotientGate/Price.lean) bounds the recorded table reads by $t^{32}$ when $t\ge2$ bounds the degree, base length, three input lengths and $r$. The simple-group order hypothesis is used for the upper bound on $r$. The membership equivalence and the traversal given the restriction specification are independent of it. This separate result leaves both search programs unchanged.

### Soluble linear and permutation groups

The [soluble bounds](Supplement/TableWeight/Soluble.lean) require no finite-group hypotheses beyond those on the groups in their statements.

* If $E$ is a nontrivial elementary abelian group and $H\le\operatorname{Aut}(E)$ is soluble and irreducible, then $4|H|\le |E|^4$ and $16|H|\le |E|^5$.
* If $J$ is a soluble primitive permutation group of degree $m\ge2$, then $4|J|\le m^5$ and $16|J|\le m^6$.

In the primitive linear case, a larger group would contain a [quasisimple subgroup](Supplement/SectionCost.lean), contradicting solubility. In a decomposition into $k$ blocks, saving two bits per block covers the permutation cost of at most $2(k-1)$ bits and leaves two. This proves the fourth-power estimate. For $|E|\ge4$ it also gives the fifth-power estimate. Otherwise one basis vector determines the operator. A primitive soluble permutation group has a regular elementary abelian normal subgroup, so applying both estimates to the point stabilizer gives the second assertion.

### Fewer base assumptions from central subgroups

[Inputs.of_fusion](Supplement/Fusion/Reduction.lean) keeps the same pair and outer-group inputs. It restricts the base hypothesis to the indicated coset actions, and only on socles failing the following [power estimate](Supplement/Fusion/Power.lean).

Let $A$ be finite, $C\le Z(A)$ and $R\le A$. Suppose all commutators lie in $C$, and $[A,x]$ takes every value in $C$ for each $x\notin R$. Let $|R|r^2\le |A|$. Under a homomorphism $A\to T$, suppose the nonidentity elements of $C$ map to a single nonidentity conjugacy class. The map may have a kernel. Then every faithful permutation action of $T$ has [degree at least](Supplement/Fusion/Line.lean) $r|C|$.

* A supported nontrivial character of $C$ gives a point with stabilizer $H$ in $A$ and $[A:HC]\ge r$ by the [commutator pairing](Supplement/Unital/Index.lean). Put $D=H\cap C$. Throughout that orbit $O$, the $C$-stabilizer equals $D$.
* Write $q=|C|$, $h=|D|$, and let each nonidentity element of $C$ fix $k$ and move $m$ points. The [stabilizer sums](Supplement/Fusion/Counts.lean) for $C,D$ are $qk+m,hk+m$. At every point $y$, $h|C_y|\le q|D_y|$. On $O$ the difference is $h(q-h)$. [Summation](Supplement/Fusion/Mass.lean) gives $|O|h\le m$, so $m\ge rq$. Equal fixed point counts suffice. The conjugators need not normalize either subgroup.

If $2^e\le d\le r|C|$, $5\le e<40$ and $|\operatorname{Aut}(T)|\le d^{e+1}$, the two order estimates follow. With a generating pair, $|T|^2\le d^{e+1}$ suffices. For the permutation estimate restrict to the inner group. For the other estimate apply the degree bound to a [least-index action](Supplement/Index/Least.lean).

One way to supply the data uses [directions](Supplement/Paired/Directions.lean) $x_i(t)$ over a field of order $q$, and an injective central additive parameter $z$. Require $[x_i(t),x_j(u)]=z(t\,b_j(u)_i)$ and the above conjugacy condition on $z$. If the columns $b_j(u)$ include each vector supported on one coordinate, the [coefficient homomorphism](Supplement/Paired/Coefficients.lean) has [full image](Supplement/Paired/Columns.lean). Its kernel serves as $R$. With at least $2s$ directions this gives [degree at least](Supplement/Paired/Degree.lean) $q^{s+1}$, including on any image where $z(1)$ survives. The proof assumes no additivity of the $x_i$. In particular, for $s\ge4$, $|T|\le q^a$ and $2a\le(s+1)\min(40,s+2)$, a generating pair suffices for both estimates. This implication does not classify the groups admitting such directions.

### Central characters and paired directions

A second [degree certificate](Supplement/Fusion/Evidence.lean) works when some central directions disappear from the commutator form. Suppose an elementary abelian group $V$ acts through a homomorphism to $T$ commuting with the image of $A$. A map $j:J\to V$ from a group of order $q>1$ has nontrivial image in $T$ contained in the image of $C$. No injectivity is required. Use characters of $V$ with values in a group of order $p$, the characteristic of $V$.

In a faithful action on $X$, call a character visible if it kills a point stabilizer in $V$ and detects $j$. At least one exists by [separation](Supplement/Shears/Transport.lean). If there are $N$ such characters, then

$
rqN\le(q-1)|X|.
$

To [count them](Supplement/Amplification/Index.lean), use orbits of $A\times V$. Stabilizers in $V$ are constant on each orbit. At a point carrying a visible character, $C$ moves the point. Choose a nontrivial character of $C$ killing its stabilizer there. Enlarge the full stabilizer by the central factor $V$ in the [pairing argument](Supplement/Unital/Index.lean). Each such orbit contains at least $r$ orbits of $V$. Only a [fraction](Supplement/Shears/Restricted.lean) at most $(q-1)/q$ of the stabilizer index in $V$ can contribute visible characters. This argument allows the images of $A$ and $V$ to overlap. If each character detecting $j$ yields at least $(q-1)k$ distinct such characters by [ambient conjugations](Supplement/Amplification/Growth.lean), the degree is at least $rqk$.

**Characteristic two.** In the [quadratic case](Supplement/QuadraticLabels/Moves.lean), write $L$ for the detecting line over a field of order $q$, $Y$ for an auxiliary coordinate and $(U_i,X_i)$ for the free pairs. A [normalization](Supplement/QuadraticLabels/Start.lean) makes the restriction on $Y$ nontrivial and all restrictions on $U_i$ trivial, preserving the character on $L$. The order of the next two changes matters.

1. Send $X_i(x)$ to $X_i(x)+U_i(t_i x)+L(t_i x^2)$. Only the last term changes the character value. Squaring permutes the finite field, so the new restrictions distinguish all $t_i$.
2. Send $U_i(x)$ to $U_i(x)+Y(a_i x)$ while fixing every $X_i$. The restrictions now [recover](Supplement/QuadraticLabels/Code.lean) both tuples. The character on $L$ distinguishes all nonzero scales.

With two free pairs and eight independent commutator columns, $k=q^4$ and $r=q^4$ suffice. Thus [degree at least $q^9$](Supplement/QuadraticLabels/Degree.lean) pays for automorphism order up to $q^{90}$ even at $q=2$. The [ambient version](Supplement/CentralCoordinates/Free.lean) starts with a central line and at least three pairs of commuting additive images. A [pair of conjugations](Supplement/CentralCoordinates/Read.lean) transfers the anchor to either coordinate of another pair. Each quadratic move contributes the same central term in both directions, so the terms cancel. The [collection argument](Supplement/QuadraticLabels/Collect.lean) combines single-coordinate changes without requiring commuting conjugators. The local conjugations and an upper bound for the order must still be supplied. No identification of a simple group by family name enters this test.

### Primitive permutation groups

Take a finite nonabelian simple group $T$ outside the alternating family, $\operatorname{Inn}(T)\le J\le\operatorname{Aut}(T)$ and a maximal subgroup $B$ of $J$ missing at least one inner automorphism. Put $d=[J:B]$ and $b(d)=(1+\log_2 d)\log_2 d$. The [component estimate](Supplement/Primitive/Budget.lean) asks for $\log_2 |J|\le b(d)$ if $d\ge25$, and $1+2\log_2 |J|\le b(d^2)$ if $d\le24$.

[The reduction](Supplement/Primitive/Reduction.lean) proves the original [permutation alternative](lean/Quasigroup/SimpleSize.lean) from this estimate alone. A minimal normal subgroup acts transitively. If its action is nonregular, it splits as $T^r$ for a nonabelian simple group $T$. When its point stabilizer projects onto every factor, [projections in opposite orders](Supplement/Primitive/Subdirect.lean) give $|T|^r\le n^2$. With at most three factors a [short generating set](Supplement/Primitive/Short.lean) also saves half a bit in the generator bound. When the projections are proper, a [maximal subgroup of the local image](Supplement/Primitive/Component.lean) gives $d^r\le n$ for $r$ factors and degree $n$, with equality for $r=1$. [Alternating factors](Supplement/Primitive/Alternating.lean) give the product alternative or a separate order estimate for $A_6$.

[The converse](Supplement/Primitive/Compatibility.lean) uses the action on $J/B$ in large degrees. For $5\le d\le24$ the [wreath square](Supplement/Primitive/SquarePrimitive.lean) acts primitively on two coordinates, with degree $d^2\ge25$ and order $2|J|^2$. A [simple section](Supplement/Primitive/Section.lean) excludes a large alternating product. The equivalence uses neither two-generation nor solvability of outer groups.

### Classical order and permutation degree

[LinearImage.order and ClassicalFrom.order](Supplement/Index/Classical.lean) give $d\ge25$ and $\log_2|\operatorname{Aut}(T)|\le b(d)$ for **every** faithful permutation action of a simple linear image ($n\ge5$) or a classical model ($n\ge7$). In dimensions five and six [ClassicalFrom.component](Supplement/Index/SmallClassical.lean) gives the component estimate for every faithful action of the actual almost simple group. The [application](Supplement/Index/Residual.lean) restricts the coset action to the inner automorphisms. Let $q$ be the matrix field order.

For any faithful acting group of order at most $2^{26}$ and degree at least five, the [small-action estimate](Supplement/Index/SmallActions.lean) suffices. Use $d!$ through degree ten. At $d\ge11$ the inequality $11^5\ge2^{17}$ pays for two copies, and $25^8\ge2^{37}$ pays for a single copy at $d\ge25$.

For simple linear images in all dimensions, [SLImage.order](Supplement/Index/AllLinear.lean) proves the component estimate for every faithful action of $J$ containing the inner automorphisms. In the low-dimensional argument the left side uses $|J|$. When $d\le6$, the bound $|J|\le6!$ avoids any claim about an extension of this particular action to the full automorphism group.

* In [dimension two](Supplement/Index/LineDegree.lean) the translation subgroup is the additive group of the field. Every nonzero square multiplier is realized by conjugation. Take the disjoint union with a [second copy](Supplement/Index/TwoCopies.lean) whose action is twisted by a generator of the multiplicative group. Even powers act within copies and odd powers interchange them, so all nonzero translations are conjugate on the union. The fixed point count gives $q\le 2d$.
* From [dimension three](Supplement/Index/LinearDegree.lean) on, the nonidentity translations of a [single column](Supplement/Index/ColumnMoves.lean) have equal support sizes. Burnside's identity gives $d\ge q^{n-1}$. For $q=2$ and $n\ge5$, a degree below $2^n-2$ forces a [single free orbit](Supplement/Index/Stabilizers.lean) on the moving points. Indeed, a nontrivial stabilizer there would give at least $2^{n-1}-1$ distinct stabilizers by the [incidence rank bound](Supplement/Index/Incidence.lean), each occurring twice or more. [Duality](Supplement/Index/BinaryColumn.lean) now gives common support for transvections with a fixed axis. Commuting transvections force a suitable [affine offset](Supplement/Index/Offsets.lean) to lie on its axis, giving a fixed point on that support. Thus $d\ge2^n-2$ and $\log_2 d\ge n-1/4$.
* The [field twist](Supplement/Index/Implementations.lean) is determined by the image of a generator of the multiplicative group. For a fixed twist, [counting matrices](Supplement/Index/MatrixOrder.lean) with all their nonzero scalar multiples absorbs the factor $q-1$. With the two orientations this gives $|\operatorname{Aut}(T)|\le2q^{n^2}$. In dimensions two to four the [order calculation](Supplement/Index/LowCost.lean) uses the two degree ranges in the component estimate.
* For the [polar rows](Supplement/Index/PolarDegree.lean), a nonzero character trivial on a point stabilizer has at most $d$ conjugates by the [character bound](Supplement/Index/Support.lean). At an isotropic point, the paired root groups give $d\ge q^{\max(2,n-6)}$ for $n\ge7$. The [full orbit estimate](Supplement/FullDegree/Conclusion.lean) gives $d\ge(q-1)q^{n-4}$ from dimension six, $9d\ge8q^{n-3}$ if $n\ge7$ and $q\ge3$, and $16d\ge15q^{n-3}$ for every field if $n\ge9$. Fixing vectors successively gives a [triangular exponent](Supplement/Index/Isometries.lean) for the isometry group. Counting [all scalar representatives](Supplement/Index/MatrixOrder.lean) offsets the multiplier. Including field automorphisms and an index of at most three gives $|\operatorname{Aut}(T)|^2\le q^{n(n+1)+4}$. The [logarithmic inequalities](Supplement/Index/LogBounds.lean) then apply. In dimensions 7 and 8 the [nonbinary estimate](Supplement/Index/Classical.lean) uses the full orbit bound. For the ternary seven-space the normalized second endpoint has a unique scalar coordinate. [Removing a pair](Supplement/SmallDegree/Endpoints.lean) at a time gives $|\operatorname{Isom}(O)|^2\le q^{n^2+2}$ [at width one](Supplement/SmallDegree/Narrow.lean). Thus $|\operatorname{Aut}(T)|^2\le2^{87}$ while $d\ge72$.
  * If some vector is nonsingular or the characteristic is odd, use the [full translation group](Supplement/FullDegree/Translations.lean) including parameters in the anisotropic summand. The [scalar calculation](Supplement/FullDegree/Scalar.lean) makes each character descend to the orthogonal complement of a hyperbolic plane. [Duality](Supplement/FullDegree/Dual.lean) represents it by a vector. From residual dimension four, its [orbit](Supplement/FullDegree/Orbit.lean) contains all nonzero vectors of the same self-pairing and quadratic value. [Prescribing two pairings and the norm](Supplement/FullDegree/Values.lean) [connects the endpoints](Supplement/FullDegree/Connectivity.lean) in at most three changes of pivot. If every vector is singular and the characteristic is odd, the whole residual space contributes and $d\ge q^{n-2}$. The [count](Supplement/FullDegree/Levels.lean) uses a totally singular subspace of size at least 16 whenever available. The remaining [binary case](Supplement/FullDegree/Binary.lean) has residual dimension eight. A totally singular three-space gives at least 112 vectors off its perpendicular and a coset of size eight inside. When the level includes zero, that vector represents the trivial character in the support.
  * If every vector is singular in characteristic two, there is a complete hyperbolic decomposition. Count on all pairs using a [return to the pivot](Supplement/Index/Return.lean). Keep one row with the original nonzero pivot when all other entries vanish. This avoids any assumption on the scalar commutator in the symplectic case in characteristic two.
  * For $q=2$ the polar form is alternating, hence $n$ is even. At $n=8$ use the [binary action argument](Supplement/SmallDegree/Conclusion.lean) below. At $n=10$, both counts give $d\ge120$. The field and multiplier contribute no factors. The [last hyperbolic plane](Supplement/Index/LastPlane.lean) has at most six images after fixing its perpendicular pointwise. Thus $|\operatorname{Aut}(T)|\le 3\cdot2^{53}$. The inequalities $3^{32}\le 2^{51}$ and $120^{32}\ge 2^{221}$ give the logarithmic comparison directly.

In dimension four [the reduction](Supplement/Residual.lean) leaves split symplectic and unitary spaces over fields of size $q>2$. The binary symplectic quotient is alternating, and the [orthogonal cases](Supplement/LowPolar/Ends.lean) reduce to linear images or fail the nonabelian simplicity condition. [RankTwo.Image.component](Supplement/RankTwo/Component.lean) bounds the order of the actual almost simple group.

* **Symplectic.** If a supported character is constant on scalar fibres, [transvections in the complement](Supplement/RankTwo/Transvections.lean) give all $q^2$ vector labels, including zero. Otherwise the characteristic is two. One [companion character](Supplement/SmallDegree/Directions.lean) per direction agrees with the given character on long roots. Conjugation by square diagonals multiplies long-root parameters by [fourth powers](Supplement/RankTwo/Fourth.lean). The [translated families are disjoint](Supplement/RankTwo/Separate.lean), giving $d\ge q^2-1$. The [order](Supplement/RankTwo/Bound.lean) is at most $2(q-1)q^{10}$ and at most $2^{26}$ for $q\le5$. Above this cutoff $2q^{11}\le d^6$.
* **Unitary.** Write $q=r^2$. The [support estimate](Supplement/Unital/Moving.lean) uses the square root of the index of the scalar kernel in the translation group. This is $q$ on the four-space, giving [degree](Supplement/RankTwo/Unitary.lean) at least $rq=r^3$. Counting ordered hyperbolic pairs gives [at most](Supplement/RankTwo/Isometries.lean) $(r+1)r^{15}$ isometries. The similitude multiplier lies in the fixed field. Dividing out the [scalar multiples](Supplement/RankTwo/Matrices.lean) thus leaves at most $r^{15}$ projective linear representatives. Including field and graph factors gives [order](Supplement/RankTwo/Fields.lean) at most $2^{26}$ for $r\le3$ and at most $2r^{16}\le d^6$ for $r\ge4$.

In [dimension five](Supplement/FiveDegree/Degree.lean), keep the additive subgroup of [labels](Supplement/FiveDegree/Labels.lean) at each point. [Restriction of characters](Supplement/FiveDegree/Restriction.lean) bounds its size below by the orbit size divided by the width. A [single pivot](Supplement/FiveDegree/Pivots.lean) fills a row in the three-dimensional residual space.

* With identity involution, the regular residual line forces odd characteristic. Fixing two coordinates on a level leaves at most [two vectors](Supplement/FiveDegree/Fibre.lean). Hence one full nonzero row requires at least $(q-1)/2$ active columns. At equality each active row meets the zero column. This gives [at least](Supplement/FiveDegree/Half.lean) $(q^2-1)/2$ nonzero vectors per represented level without assuming transitivity on the singular cone.
* Translation orbits of size at most $q$ give $2d\ge q(q+1)$ by counting the repeated trivial character. A larger orbit supplies an additive subgroup meeting [two distinct levels](Supplement/FiveDegree/Distinct.lean). Over a prime field, all scalar multiples of one nonzero label occur, giving $d\ge q(q-1)$.
* For a nonidentity involution the [finite-field norm](lean/Quasigroup/HyperbolicNorm.lean) is onto the fixed field. Even a one-dimensional complement suffices to prescribe two pairings and the norm. Counting the full level gives $d\ge(q-1)qw+q$, where $w$ is the number of admissible scalar parameters.

For the [five-dimensional order estimate](Supplement/FiveDegree/Conclusion.lean), the [last line](Supplement/FiveDegree/Odd.lean) gives $|I|\le2q^{10}$ for the full isometry group with identity involution. The prime-field case has no field factor. For nonprime $q$, either $q=9$ with [at most two field maps](Supplement/FiveDegree/Fields.lean), or $q\ge16$. With a twist, [the width satisfies $w^2=q$](Supplement/FiveDegree/Width.lean). At $q=4$, excluding zero from the two singular levels leaves [495 and 27 choices](Supplement/FiveDegree/Quartic.lean) and $d\ge28$. At $q\ge9$ we have $d\ge216$ and $|\operatorname{Aut}(T)|^2\le q^{34}\le d^{17}$. All [comparisons](Supplement/FiveDegree/Cost.lean) use integer powers before taking logarithms.

In dimension six, [the uniform estimate](Supplement/SmallDegree/BeyondTwo.lean) suffices for $q\ge6$. Over a [prime field](Supplement/SmallDegree/Prime.lean) there is no field factor. This already works for $q=5$. The [level recurrence](Supplement/SmallDegree/Recurrence.lean) for a hyperbolic pair in dimension $n$ is
$$N_n=(q-1)q^{n-2}w+qN_{n-2},$$
where $w$ is the number of admissible scalar parameters. Here $N_i$ counts vectors of a given level, including zero if applicable. Each nonzero coordinate leaves $w$ choices per residual vector and the zero coordinate leaves one free scalar. For the [order estimate](Supplement/SmallDegree/Shape.lean), use the singular level twice and bound the remaining plane separately. At width one over the ternary field this gives $|\operatorname{Aut}(T)|\le 3\cdot261\cdot3^4\cdot33\cdot3^2\cdot3^3$.

In the binary six-space the automorphism order is at most $2^{23}$. Over the [field of order four](Supplement/SmallDegree/Quartic.lean), the recurrence gives $d\ge52$ at width one and $d\ge100$ at larger width when some vector is nonsingular. When every vector is singular, a character constant on scalar fibres contributes the entire residual space. Otherwise, express a detected scalar as a [difference of nonzero scalars](Supplement/SmallDegree/Central.lean). On any given direction a slide with a nonzero scalar is then detected. [Conjugation](Supplement/SmallDegree/Conjugate.lean) by a transvection in that direction changes the character while preserving its values over the perpendicular hyperplane. Since two distinct hyperplanes span the space, the changed character [determines its direction](Supplement/SmallDegree/Directions.lean). Thus $4^4\le 1+3d$.

Over a prime field [two estimates](Supplement/SmallDegree/Weights.lean) apply. If each orbit has at most $r$ points, [count the trivial character just once](Supplement/Index/Support.lean). With $s$ supported characters one gets $r(s-1)\le(r-1)d$. A [larger orbit](Supplement/SmallDegree/Annihilator.lean) gives a subspace of [character labels](Supplement/SmallDegree/Labels.lean) from the annihilator of the projected stabilizer. Only the scalar kernel is lost in this projection.

* In the [ternary six-space](Supplement/SmallDegree/Three.lean) every residual level has at least 21 vectors. At width one take $r=3$, giving $d\ge30$ for short orbits. A larger orbit gives a plane of labels. If all its nonzero vectors have one value, the [parallelogram identity](Supplement/SmallDegree/Constant.lean) forces it to be totally singular. The [saturated set](Supplement/SmallDegree/Ternary.lean) then contains at least $24+9$ vectors, or two disjoint levels if the values differ. The alternating case gives $d\ge81$ directly.

For the binary eight-space the two cases are as follows.

* In the [unmarked case](Supplement/SmallDegree/Flat.lean), orbits of size at most two give $d\ge54$ using 28 supported characters on the paired roots. A larger translation orbit gives all 64 labels. The automorphism order is at most $3\cdot 2^{36}$.
* In the [marked case](Supplement/SmallDegree/Marked.lean), the scalar kernel is trivial. Every [quadratic level in six dimensions](Supplement/SmallDegree/Six.lean) has at least 28 vectors. Orbits of size at most four give $d\ge36$. A larger orbit supplies a three-space whose nonzero vectors meet levels containing at least 36 vectors in total. Transvections at singular vectors distinguish at least 120 [quadratic refinements](Supplement/SmallDegree/Refinements.lean), giving the sharper automorphism order bound $2^{31}$.

### Simplicity of the matrix sections

[ClassicalFrom.simple](Supplement/Residual.lean) proves simplicity from dimension 5, with no simplicity hypothesis on the abstract group. The [linear proof](Supplement/Simplicity/Linear.lean) also covers all dimensions at least three and the projective line for $q>3$. A nonabelian quotient of the matrix special linear group has central kernel. Surjectivity transfers this to the determinant-one group on an arbitrary space. Perfection and a nonidentity displacement give a nontrivial simple central quotient.

For a [polar group](Supplement/Simplicity/Polar.lean) write $D$ for the derived group of all isometries. None of the following steps assumes simplicity.

1. The full group is [generated](Supplement/SmallGeneration.lean) by elements with displacement on a line and short roots. For an alternating displacement pairing, normalize a cross pairing to one. Two perpendicular displacements give a short root. Otherwise an [admissible shift](Supplement/IsometryPivot.lean) permits a rank-one correction. Both fixes preserve the old fixed space. For a generator $a$ supported on a line and an isometry $b$, a product $c$ of translations can [agree with $b$ on that line](Supplement/Simplicity/Transport.lean). Hence $c^{-1}b$ [commutes with $a$](Supplement/Simplicity/Generation.lean). This gives $[a,b]=[a,c]$. Since short roots are themselves translations, the translations generate $D$.
2. A normal subgroup moving one singular point is [transitive](Supplement/Simplicity/Normal.lean). Ordered pairs of distinct points are classified by perpendicularity. Each of the two relations connects every pair in at most two steps. An element fixing all singular points is scalar.
3. If a quotient kernel moves a point, every translation has an [image at one fixed line](Supplement/Simplicity/Image.lean). Their commutators are central. Perfection forces this quotient to be trivial. A pair of opposite points can be interchanged. Thus the perfect group is nontrivial and its center is proper.

### Two generators and solvable outer groups

For $A_n$, fix letters $a,b$. The [cycles](Supplement/AlternatingGroup/Generation.lean) $(a\, b\, i)$ generate $A_n$. A cycle on the other letters, corrected by $(a\, b)$ if necessary, transports any one of these cycles to the others up to inversion. This gives [two generators](Supplement/AlternatingGroup/Pair.lean).

A [class-size comparison](Supplement/AlternatingGroup/Classes.lean) shows that an automorphism carries a three-cycle to a three-cycle except possibly in degree six, where the product of two disjoint three-cycles is also possible. Every [commutator](Supplement/AlternatingGroup/Stability.lean) still preserves the three-cycles. In their images the products of distinct generators square to one. This recovers a [common directed edge](Supplement/AlternatingGroup/Edge.lean) and hence a [permutation of the letters](Supplement/AlternatingGroup/Letters.lean). Its commutator with any other such permutation is even. Thus the [outer group](Supplement/AlternatingGroup/Outer.lean) has derived length at most two, and at most one outside degree six.

For $\mathrm{SL}_n(K)$ over a finite field, [SL.pair](Supplement/LinearPair/Generators.lean) has **no dimension restriction**. For $n\ge2$ let $P$ lift a cycle by a signed permutation, $U$ be the elementary subgroup on one edge and $D$ the diagonal with entries $a,a^{-1}$ on that edge, where $a$ generates $K^\times$. If $a^2=1$, every nonzero scalar is a sign, and $P,U(1)$ suffice. Otherwise take $D$ and $Y=U(1)P$. If $D$ and $PDP^{-1}$ act on $U$ by $\lambda$ and $\mu$, then $[D,YDY^{-1}]$ [isolates](Supplement/LinearPair/Isolate.lean) the nonzero coefficient $(\lambda-1)(1-\mu)$. [Differences of squares](Supplement/LinearPair/Squares.lean) recover all of $U$, hence also $P$. Conjugation around the cycle and [commutators along directed paths](Supplement/LinearPair/Cycle.lean) give every elementary matrix. The result passes to every quotient.

For the symplectic, unitary and orthogonal rows in dimension at least 7, [PolarPair.derived_pair](Supplement/PolarPair/Generators.lean) generates the full derived group. A [maximal hyperbolic decomposition](Supplement/PolarPair/Maximal.lean) supplies at least three pairs with at most two anisotropic coordinates. A signed cycle acts on the pairs. The second generator combines a two-coordinate matrix with a [conjugated translation](Supplement/PolarPair/Packet.lean) at the third pair. In a nonzero anisotropic summand choose a [spanning pair with nonzero pairing](Supplement/PolarPair/Nonzero.lean). These are the parameters of the conjugating and conjugated translations. In a split space use the two endpoints of a fourth pair. The translation lowers a [three-step filtration](Supplement/PolarPair/Filtration.lean), so the square of the field order kills it even in characteristic two.

Let $a$ generate the multiplicative group of the field. When $a^2\ne4$, the same power [recovers a rotation of trace $a$](Supplement/Rotation/Block.lean). The discrepancy in the [braid relation](Supplement/Rotation/Braid.lean) for two neighboring rotations is an elementary matrix of parameter $a(2-a)$. Conjugation [multiplies the parameter by $a$](Supplement/Rotation/Generation.lean). If $a^2=4$, doubling and negation supply multiplication by $a$. Trace one now works unless the characteristic is three. There the [product of opposite shears](Supplement/Rotation/Ternary.lean) has square $-I$ on the pair. On three successive positions $i,j,k$, squaring the product of two adjacent blocks gives displacement $(e_i+e_k)(e_i^*+e_j^*-e_k^*)$. Two sign changes [isolate](Supplement/Rotation/TernaryRoot.lean) the elementary matrix of parameter $4$. In every case the same power [separates](Supplement/PolarPair/Support.lean) a two-coordinate matrix from any unipotent factor killed by that power and fixing those two pairs.

For each [visible component](Supplement/PolarPair/Detection.lean), conjugation by a [mixed shear](Supplement/PolarPair/Probe.lean) at a reserved position recovers a pure short root group. The pivot and parameter have an [invertible pairing matrix](Supplement/PolarPair/Values.lean) against the third pair. Subtract a multiple of the first endpoint from the second to [expose the pivot](Supplement/PolarPair/Bundle.lean), then recover the parameter. The [long root calculation](Supplement/PolarPair/Central.lean) uses a commutator if some vector is nonsingular. Otherwise there is no residual space and removing the short roots exposes the long root. The [norm argument](Supplement/PolarPair/Norm.lean) includes the case of zero trace in characteristic two. The resulting subgroup has full translations at opposite points. Conjugating gives [full translations at every singular line](Supplement/PolarPair/Orbit.lean). The [criterion](Supplement/PolarPair/Criterion.lean) now yields the entire derived group before passage to the central quotient. The generation proof does not use simplicity.

For a nonabelian simple image of $\mathrm{SL}_n(K)$ the [kernel is the center](Supplement/LinearQuotient/Central.lean). If a kernel element moves a line, conjugating it by [determinant-one shears](Supplement/LinearQuotient/Orbit.lean) gives transitivity on lines. All elementary matrices would then have representatives with the same displacement line, fixing that line pointwise. Their images would commute. The [faithful point action](Supplement/LinearQuotient/Faithful.lean) forces $q>3$ in dimension two, before using perfection.

In dimension two every automorphism is [directly semilinear](Supplement/ProjectiveLine/Direct.lean). A large normal $p$-subgroup in the point stabilizer [identifies the projective line](Supplement/ProjectiveLine/Match.lean). Normalize the images of infinity, zero and one. A conjugate of a nontrivial translation is affine and has no fixed affine point, hence is a translation. The induced map is additive. [Square multipliers](Supplement/ProjectiveLine/Field.lean) and differences of squares give the field automorphism. The outer group has derived length at most two.

The corresponding length is at most three for [projective linear groups](Supplement/Outer/Linear.lean) in dimension at least three and for the [classical models](Supplement/Outer/Classical.lean) in dimension at least 9. In the linear case successive commutators remove [duality](Supplement/Outer/Duality.lean), the [field automorphism](Supplement/Outer/Field.lean) and the remaining linear action modulo inner automorphisms. In the polar cases the form already realizes duality. The extra step removes the [multiplier](Supplement/Outer/Multiplier.lean). In characteristic two the error in the [quadratic refinement](Supplement/Outer/Refinement.lean) is additive and invariant. It vanishes on the singular vectors, which span the space. These proofs require no simplicity assumption on the classical quotient.

For the binary symplectic four-space take the [three nonzero vectors](Supplement/BinaryFour/Letters.lean) in each of two perpendicular hyperbolic planes. No nonzero translation permutes these six letters. Each transposition [lifts to an isometry](Supplement/BinaryFour/Swaps.lean) up to a common translation, which is nonzero for letters from different planes. The lifting subgroup surjects onto $S_6$. The full group has order at most $2^{10}<2\cdot 6!$, so both the index and the kernel are trivial. The derived group is $A_6$, which identifies [every nontrivial projectivization](Supplement/BinaryFour/Alternating.lean) in this case. Together with the index bound below, this proves [solvability of the outer group](Supplement/Residual.lean) for every nonabelian simple classical model, in all dimensions.

In a [split four-space](Supplement/RankTwo/Range.lean) with matrix field of order greater than two the [index is at most two](Supplement/Faces/Semilinear.lean). Here split means a nonidentity involution or identically zero norm. A [dilation commutator](Supplement/RankTwo/Short.lean) replaces the spare coordinate for a short root. Each two-dimensional residual space contains a hyperbolic pair, and a third singular direction gives a [pivot](Supplement/Faces/Neighbor.lean) even in the last extension. Thus each of the two possible label dimensions determines one orbit.

In the affine chart an additive endomorphism preserving the singular directions of a two-space need not be scalar. For the matched actions, [interchange the origin and a residual direction](Supplement/AffinePolar/Balanced.lean) and commute with a dilation. The normalized ratio runs over the nonzero squares. [Differences of squares](Supplement/AffinePolar/Squares.lean) give linearity on one axis. A [third singular line](Supplement/AffinePolar/Plane.lean) determines the other. For the multiplier in this dimension we compare actions with the **same involution**, as holds for every automorphism of the given quotient. The involution then commutes with the recovered field map and the adjoint is linear. The argument in larger dimension does not require this identification.

In dimensions 5 through 8 we prove [derived length at most five](Supplement/Outer/Linear.lean). In these dimensions a point action need not be characteristic. The [subgroup of semilinear automorphisms](Supplement/Faces/Semilinear.lean) has index at most **three**. Its cosets carry an action on at most three letters, so the second derived group lies in it. This permits triality without assuming that the subgroup is normal.

* Pull every twisted point stabilizer back to the same derived group. It is [maximal](Supplement/Faces/Maximal.lean) since each orbital connects any two points in two steps. The [local subgroup argument](Supplement/Faces/Labels.lean) makes it the stabilizer of a totally singular space of dimension $r$. After fixing a line $W$ in that space $U$, count [projective directions](Supplement/Recognition/ProjectiveStep.lean). The stabilizer can carry a vector to the required direction up to scale. A single coset accounts for at most $|U|-|W|$ vectors. This yields $r=1$ or $2r\le n\le 2r+1$, including the case $n=6$, $r=2$ in the exclusion.
* For $2r+1\le n$ the space has [one orbit](Supplement/Faces/Orbits.lean) under the derived group. Align one direction at a time by translations. In the last step with $2r=n$, take any three candidate extensions. A perpendicular pair of them has a common opposite. If no two are perpendicular, the third is already opposite to both. Hence there are at most two orbits at this step. Conjugate stabilizers yield equivalent actions and the [coordinate argument](Supplement/Realization/Conclusion.lean) then realizes the relative automorphism.

For [perfection](Supplement/IsometryPerfect.lean) in dimension at least five, repeat the short-root commutator inside $D$. Two singular directions and a third root separate the long translation from the mixed term. Singular directions span every perpendicular hyperplane, so the two kinds of roots account for every translation. The [subspace version](Supplement/Simplicity/Transport.lean) of the transport argument also moves singular extensions in the recognition proof. It requires a spare hyperbolic pair perpendicular to the fixed subspace and one more vector. A regular plane in dimension seven already meets this condition.

### Alternating central quotients

[Alternating.large_deleted](Supplement/Alternating/Conclusion.lean) takes a quasisimple group $G$ with $G/Z(G)\cong A_n$, a faithful action on a finite space $V$ over $D$, and the density of its prime algebra in $\operatorname{End}_D(V)$. If $\dim_D V>35$ and $|G|>|V|^{19}$, it proves $Z(G)=1$ and constructs a permutation constituent. It assumes no small-base or classification result.

1. The [order bound](Supplement/Alternating/Size.lean) gives $n\ge84$ and $r$ with $7r+2\le n$ and $\dim_D V<\binom r2$. A [lift on seven letters](Supplement/Alternating/Lift.lean) has order three or five prime to the characteristic and admits an inverter on the same letters.
2. If two disjoint conjugates had a nonzero product of displacements, [every disjoint pair](Supplement/Alternating/Displacements.lean) in a family of size $r$ would have one. Over a splitting field, independently inverting coordinates produces [distinct joint weights](Supplement/Alternating/PairBound.lean) for all pairs, contradicting the dimension bound. This works in characteristic two.
3. The kernel acts freely on nonzero vectors. A local subgroup leaving seven letters unused fixes a nonzero displacement there, so [its projection is faithful](Supplement/Alternating/Local.lean). Comparing representatives on at most sixteen letters [proves global faithfulness](Supplement/Alternating/Splitting.lean). A [two-letter displacement](Supplement/Alternating/Edge.lean) then gives [equivariant coordinate differences](Supplement/Alternating/Differences.lean) and a [surjection from the augmentation module](Supplement/Alternating/Augmentation.lean), even when the characteristic divides $n$.

### Linear central quotients

[LinearModel.large_linear](Supplement/LinearModel/Conclusion.lean) takes the same faithfulness, density, dimension and order hypotheses. If $G/Z(G)$ is a quotient of $\mathrm{SL}_n(K)$ for a finite field $K$ and $n\ge5$, then the image of $G$ is exactly $\mathrm{SL}_D(V)$. Neither classification nor the other three group inputs occur in this proof.

1. The [central lift](Supplement/LinearModel/Lift.lean) gives a surjection onto $G$. A commuting family of additive operators of common exponent prime to the characteristic generates a [ring of size at most $|V|$](Supplement/Abelian/Periodic.lean). A [rectangular subgroup](Supplement/LinearModel/Rectangle.lean) therefore forces the defining characteristic.
2. Write $q=|K|$. If two disjoint root displacements have nonzero product, propagation forces the same for every disjoint pair of nonidentity roots. For $q>2$, signed interchanges [read independent parameters](Supplement/LinearModel/SplitBound.lean) on all pairs of $n-3$ coordinates. Two sums of diagonal operators would give $(q-1)^{\binom{n-3}{2}}\le |V|^2$. When $q=2$, [order-three blocks](Supplement/LinearModel/Binary.lean) give $2^{\binom{\lfloor n/2\rfloor}{2}}\le |V|$. Both violate the [integer margins](Supplement/LinearModel/Margins.lean).
3. The [vanishing products](Supplement/LinearModel/Parallel.lean) give the matrix-unit bracket. After [choosing the orientation](Supplement/LinearModel/Orientation.lean), the proof [constructs an additive equivalence](Supplement/LinearModel/Natural.lean) with the natural module. [Transport of scalars](Supplement/LinearModel/Transport.lean) identifies the image on the given space using only density and perfection.

### Polar central quotients

[PolarModel.large_polar](Supplement/PolarModel/Conclusion.lean) starts with a faithful dense $D$-linear action of a finite quasisimple group $G$ on a nonzero finite space $V$, with $|G|>|V|^{19}$. Suppose an isomorphism $G/Z(G)\simeq S/Z(S)$ is given, where $S$ is the derived group of a polar model over $K$ of dimension $n>35$. The proof identifies the characteristics, lifts the **given** isomorphism to $G\simeq S$ and constructs a semilinear equivalence of the actions over an isomorphism $K\simeq D$. There is no lower bound on $\dim_D V$ in this theorem.

1. Write $q=|K|$ and $m=\lfloor(n-3)/2\rfloor$. The [central scalar bound](Supplement/PolarModel/Center.lean) and the [isometry order estimate](Supplement/PolarModel/Order.lean) give $|V|^{36}<q^{(2m+4)(2m+5)}$. A [lift of the Levi subgroup](Supplement/PolarModel/Levi.lean) restricts the problem to $\mathrm{SL}_m(K)$.
2. The [integer bounds](Supplement/LinearModel/Slack.lean) start at $m=16$. On $m-3$ split coordinates two sums record the [individual parameters](Supplement/LinearModel/Point.lean) in addition to the pair parameters. A single sum records one bit per pair for $q=3,4$. For $q=2$ set $r=\lfloor m/2\rfloor$. Independent inversion of the cubic blocks reads either [one bit per pair and two per coordinate](Supplement/Toric/Independent.lean) or [two bits per pair on $r-1$ coordinates](Supplement/Toric/Common.lean). These estimates force [vanishing of the parallel products](Supplement/LinearModel/Levi.lean).
3. [Unique lifts](Supplement/PolarModel/Cover.lean) of the singular shears preserve their commutator relations. [Spare hyperbolic pairs](Supplement/PolarModel/Propagation.lean) propagate the vanishing to all totally singular supports, including dependent endpoints. The argument retains the [quadratic test](Supplement/Recognition/PolarRoot.lean) in characteristic two.
4. A [product of three displacements](Supplement/PolarModel/Entry.lean) is independent of its auxiliary planes. The [action formula](Supplement/PolarModel/Action.lean) keeps the conjugate of the shape parameter. It extends [one nonzero column](Supplement/PolarModel/Column.lean) to an additive intertwiner, which [identifies the full action](Supplement/PolarModel/Transport.lean). A [rank-one product](Supplement/PolarModel/Scalar.lean) recovers the field. The [two charts](Supplement/PolarModel/Charts.lean) then give equality even before taking projective images.

[LargeClassical.representation](Supplement/Nonalternating.lean) combines the linear and polar cases.

### Polar quotients below the module threshold

For $7\le n\le31$ the [minimum index comparison](Supplement/PolarIndex/Minimum.lean) gives $|T|\le\mu(T)^{20}$. For $7\le n\le72$ the [direct estimate](Supplement/PolarIndex/Automorphisms.lean) gives $|\operatorname{Aut}(T)|\le\mu(T)^{40}$. The [reduction](Supplement/PolarIndex/Reduction.lean) uses the direct bound from 7 through 35, and the natural-module comparison from dimension 36 onward.

Below dimension 7 the [small-dimensional reduction](Supplement/LowPolar/Ends.lean) gives a linear image or the intrinsic test $|\operatorname{Aut}(T)|\le h(t)^{40}$. If $|T|\le2^{42}$, [a short list](Supplement/SmallRank/Count.lean) suffices. Above $2^{40}$ the smallest index is at least 11. Starting with an element of order at least three and doubling up to 37 times gives at most 38 generators in this range. For larger orders, use two generators whenever the fixed field has at least four elements. Write $q$ for the matrix field order.

* With two pairs over a field of order $q>4$, a [determinant-one matrix of order $q+1$](Supplement/SmallRank/Quadratic.lean) commutes with the [common diagonal](Supplement/SmallRank/Weights.lean) on the positive directions. Write $r$ for the number of nonzero fixed scalars. A central power of their product forces $q+1$ to divide twice the exponent and $r$ to divide eight times the exponent. Since $r\mid q-1$, the [projective order](Supplement/SmallRank/Product.lean) is at least $(q+1)r/16$. For $n\le6$, we have $|T|^2\le q^{42}$ and $q^3\le(32h(t))^2$. Thus the [two-generator bound](Supplement/LowPolar/Six.lean) gives $|\operatorname{Aut}(T)|\le h(t)^{40}$.
* On one hyperbolic pair, [two different partners](Supplement/LowPolar/Detect.lean) of the same singular vector detect a diagonal modulo the center. With $s$ the fixed field order, $s\le5h(t)$ for some $t$. In dimension 3 use $q\le s^2$ and $|T|^2\le q^{12}$. In dimension 4 the absence of a second hyperbolic pair gives $q=s$ and $|T|^2\le q^{20}$. [Both estimates](Supplement/LowPolar/RankOne.lean) give $|T|^2\le(5h(t))^{24}$.
* For fixed fields of order 2 or 3, $q\le9$. Through dimension 4 the bound $|T|\le q^{10}$ suffices. For dimensions 5 and 6, $q\le4$ gives $|T|\le2^{42}$. For $4<q\le9$ use [three generators](Supplement/SmallRank/Split.lean) and $|T|\le q^{21}$. This argument does not supply a generating pair in this last range.
* In dimension two, [every nonabelian simple projectivization is a linear image](Supplement/LowPolar/Ends.lean). In the polar case the involution is nontrivial or the norm is identically zero. Otherwise the [orientation calculation](Supplement/BinaryForm/Orientation.lean) forces an abelian derived group. In either split case, the [kernel of the action on singular lines](Supplement/RankOne/Small.lean) is diagonal in a suitable basis. Solvability on four points forces at least five singular lines and a fixed field $F$ of order at least four. With $B(v,u)=1$, take any nonzero admissible long coefficient $d$. In [coordinates](Supplement/RankOne/Coordinates.lean) $B(v,-),d B(u,-)$ the elementary matrices over $F$ give the two long-root groups. The [induced map](Supplement/RankOne/Plane.lean) from $\mathrm{SL}_2(F)$ to the given simple quotient is onto.

The [generation argument](Supplement/SmallRank/Ready.lean) first shows that the generated subgroup contains all the translations in the derived group. Their normal closure has nontrivial image in the simple quotient. This uses no simplicity or perfection assumption on the covering group.

### Two generators on one or two hyperbolic pairs

In a twisted three-space over a field of order $r^2$, the [stabilizer of a nonzero singular vector](Supplement/Unital/Order.lean) acts regularly on the $r^3$ normalized singular partners. The derived group has order $(r^2-1)(r^3+1)r^3$. For $r=2$ this gives [solvability in order 216](Supplement/Unital/SmallOrder.lean) using the action on the conjugates of a Sylow 3-subgroup. Hence a nonabelian simple projectivization requires $r\ge3$.

For these remaining [unitary three-spaces](Supplement/Unital/Pair.lean), take a generator of the [cyclic two-line stabilizer](Supplement/RankOne/Diagonal.lean) and a translation times an [exchange](Supplement/RankOne/Flip.lean). [Every nonzero first weight](Supplement/RankOne/AllScales.lean) occurs. A fixed weight different from 0 and 1 works even for $r=3$, where its square is 1. Comparing diagonal conjugates [recovers the translation parameter](Supplement/RankOne/Recover.lean) up to a nonzero fixed factor. For a nontrivial involution $\sigma$, [ratios of exchange coefficients](Supplement/RankOne/Scales.lean) realize a first weight $a$ with $a^3$ nonfixed. The second weight is $1/\sigma(a)$, so the [third](Supplement/RankOne/Determinant.lean) is $\sigma(a)/a$. The induced weight $\sigma(a)^2/a$ on translation parameters supplies a [second independent direction](Supplement/RankOne/Line.lean) over the fixed field.

In the [ternary symplectic four-space](Supplement/Pivot/Symplectic.lean) a quarter turn on one plane commutes with the long roots on the other. Separate a turn and a root by taking ninth powers. The second generator combines a translation with an opposite long root. [Two differences](Supplement/Pivot/Difference.lean) recover a nonzero multiple of one basis vector as a translation direction. The turn supplies the other direction.

For the [unitary four-spaces](Supplement/Mirror/Four.lean) and [all five-spaces](Supplement/Mirror/Result.lean) over small fixed fields, choose perpendicular axes of a common nonzero polar length in the complement of a hyperbolic plane. In the unitary case [ratios of lengths](Supplement/Mirror/Hermitian.lean) are fixed even with an unnormalized symmetry scalar. In the ternary orthogonal case the remaining line gives the [common length](Supplement/Mirror/Ternary.lean). Correct a residual reflection by [exchanging the endpoints](Supplement/Mirror/Opposite.lean) on the plane. The proof of [transfer](Supplement/Mirror/Plane.lean) keeps track of the marked form even at zero polar length.

A diagonal commutator and its monomial conjugate give [two nonzero differences](Supplement/Mirror/Recover.lean) on one axis. Recover its whole parameter space using the [fixed field](Supplement/Mirror/Fixed.lean), then remove the translation. In dimension four [both root groups](Supplement/Mirror/Return.lean) return the transported axis to the original pivot. In dimension five the square of a [signed cycle](Supplement/Mirror/Cycle.lean) preserves the pivot line and permutes the residual lines transitively. In characteristic two the [plane exchange](Supplement/Mirror/Sign.lean) is a long root on the unmarked form.

On [three hyperbolic planes](Supplement/RankThree/Conclusion.lean) all field sizes work. A single extra direction in the [perpendicular hyperplane](Supplement/RankThree/Spread.lean) propagates under the linear subgroup. When a nontrivial long root exists, [tilt its axis](Supplement/RankThree/Tilt.lean) in the third plane. Without long roots, [two opposite short roots](Supplement/RankThree/Orthogonal.lean) commute with a linear block on the same two positions. In either construction powers separate the local linear generator from the chosen unipotent. In the binary symplectic case, use a linear shear and a [rotation of order three](Supplement/RankThree/Turn.lean). The short roots with perpendicular parameters $e,f,e+f$ supply the [nonzero scalar](Supplement/RankThree/Scalar.lean) by their product.

For a [nonsplit six-space](Supplement/MinusSix/Conclusion.lean) over the fields of orders two and three, the four-dimensional complement of a hyperbolic plane contains [five points](Supplement/MinusSix/Simplex.lean) of common nonzero quadratic distance. The four differences from one vertex span since [five is invertible](Supplement/MinusSix/Star.lean). Label the points modulo five. The translation $h$ by one fixes both endpoints of the first plane. Doubling lifts to $j$ exchanging their lines. Thus $jhj^{-1}=h^2$ [on the whole space](Supplement/MinusSix/Normalizer.lean), so $h$ is a commutator. Multiply $j$ by a [specific translation](Supplement/MinusSix/Seed.lean) whose two differences give five times an edge. The $h$-orbit supplies all edge directions. The argument checks the [quadratic form](Supplement/MinusSix/Quadratic.lean) in characteristic two.

In dimensions 5 and 6 with at least three nonzero fixed scalars the [two-generator construction](Supplement/FixedPair/Conclusion.lean) needs just one reserved pair. Multiply the conjugated translation by a square diagonal on that pair. A power separates them. Take a mixed shear times a signed cycle as the other generator. [Conjugating the diagonal](Supplement/FixedPair/Extract.lean) first by this product and then comparing with another diagonal conjugate isolates the shear up to a nonzero fixed scalar.

The available parameters now include a line over the fixed field. For a nonidentity involution we need an independent line. On a triangle of positions, commutators multiply three coefficients around the cycle. On two positions, [five opposite shears](Supplement/FixedPair/Word.lean) produce an upper triangular matrix with a nonfixed square diagonal. [Two excluded choices](Supplement/FixedPair/Choose.lean) account for the fixed-field threshold. The resulting linear group and the translation generate the given simple image. Simplicity of the central quotient in dimension at least five follows independently from `ClassicalFrom.simple`. The covering group may have a nontrivial center.

In [dimension 4 with two pairs](Supplement/FixedPair/Second.lean), the same fixed-field threshold suffices. If a nonzero long coefficient is allowed, take a singular $w=f+c e$ in the second plane with $c\ne0$ and a fixed scalar $a$ with $a^2\ne1$. Write $b=c(a^2-1)$. A balanced diagonal sends $w$ to $a^{-1}(w+b e)$, and the [long root](Supplement/FixedPair/Tilt.lean) at $w$ of coefficient $-b^{-1}$ sends $w+b e$ to $b e$. Thus the subgroup recovers a nonzero long root at $e$, including in characteristic two. If only zero is allowed, the other two root groups [centralize the linear block](Supplement/FixedPair/Commuting.lean). The [normalizer](Supplement/FixedPair/Normalizer.lean) of its image is the full simple quotient, so the nontrivial block image is onto.

For the [split orthogonal four-space](Supplement/SplitFour/Conclusion.lean) over $q\le3$, exchanging the two ends of one hyperbolic pair gives [two commuting linear blocks](Supplement/SplitFour/Product.lean). Their product is solvable and [transitive on ordered hyperbolic pairs](Supplement/SplitFour/Flags.lean). The [pointwise stabilizer](Supplement/SplitFour/Stabilizer.lean) of a pair has order at most $2(q-1)$, so the product has index at most four. The [action on its cosets](Supplement/SplitFour/Solvability.lean) proves solvability of the full group without assuming normality. Thus there is no nonabelian simple projectivization in this case.

For the untwisted three-space and the nonsplit four-space there is a [special linear cover](Supplement/Conic/Cover.lean) over $F=K$ and the [quadratic extension](Supplement/NormCircle/Algebra.lean) of $K$, respectively. The [anisotropic summand](Supplement/NormCircle/Basis.lean) carries a multiple $mN$ of the norm on $F$, with $N(x)=x^2$ on a line. If $\tau B$ is the polarization, use [cone coordinates](Supplement/Conic/Coordinates.lean) $(-mN(x)/\tau,N(y),x\overline y)$. For each [elementary shear](Supplement/Conic/Shears.lean), singularity determines the missing axial coefficient off the fixed axis. The cone spans the whole space, giving [uniqueness of the lift](Supplement/Conic/Action.lean) and hence multiplicativity. Perfection over $|F|\ge4$ and a direct commutator over a base field of odd order put the lifts in the derived group. This includes the nonsplit binary four-space.

### Unitary three-spaces

Write $r$ for the fixed field order. The translation group $U$ maps [onto the residual line](Supplement/Unital/Fibre.lean) with scalar kernel $Z$ of order $r$. It [meets the center trivially](Supplement/Unital/Endpoint.lean) and projects onto a [Sylow subgroup](Supplement/Unital/Sylow.lean) in the defining characteristic. The [normalizer](Supplement/Unital/Normalizer.lean) remembers its singular line. Translations are transitive on the other Sylow subgroups, and the [pointwise stabilizer](Supplement/Unital/Diagonal.lean) of two opposite points is cyclic of order at most $r^2-1$.

Every outer class has a representative preserving the ordered pair. Those representatives that centralize its cyclic stabilizer act [by a scalar](Supplement/Unital/Linear.lean) on $U/Z$. The [norm-one diagonal](Supplement/Unital/Conjugation.lean) fixes $Z$ and can act by a weight different from 1 on $U/Z$, including in characteristic two. Consequently the [central error](Supplement/Unital/Rigidity.lean) between two lifts inducing the same scalar vanishes. This proves [solvability of the outer group](Supplement/Unital/Automorphisms.lean) and $|\operatorname{Aut}(T)|\le(1+r^3)^2r^4$.

[Norm dilations](Supplement/Unital/Dilation.lean) conjugate any nonidentity scalar translation to any other. The [support estimate](Supplement/Unital/Support.lean) with $C=R=Z$ and $[U:Z]=r^2$ gives [degree](Supplement/Unital/Degree.lean) at least $r^2$. For $r\le6$ the automorphism bound is at most $2^{26}$. For $r\ge7$ it is at most $4r^{10}\le d^6$, giving the [component cost](Supplement/Unital/Result.lean).

### Suzuki groups

A [Suzuki presentation](Supplement/Suzuki/Image.lean) gives a finite field $K$ of characteristic two, $q=|K|>2$, an automorphism $\theta$ with $\theta^2(x)=x^2$, and an isomorphism to the [permutation group](Supplement/Suzuki/Group.lean) on $(K\times K)\cup\{\infty\}$. It is generated by right translations and the reciprocal involution. The [diagonals](Supplement/Suzuki/Short.lean) with weights $1,1+\theta$ are recovered by squaring. The [odd-degree construction](Supplement/RootAction/Frobenius.lean) gives such an automorphism over every field of order $2^{2m+1}$ with $m>0$. The coordinates agree with [De Medts, §4.4.1](https://algebra.ugent.be/~tdemedts/notes/moufsetexamples.pdf#page=21) for $L=K$. The reference fixes the convention only.

* [Two generators](Supplement/Suzuki/Pair.lean) suffice without a simplicity assumption. Conjugating an inverse torus generator by a translated involution and cancelling the diagonal gives a root element with nonzero first coordinate. Scaling fills the first coordinate. Squares then fill the center.
* The [norm identities](Supplement/Suzuki/Norm.lean) give anisotropy and the reciprocal formula. An element fixing $\infty$ and zero scales the [alternating pairing](Supplement/Ovoid/Restriction.lean) and the norm by a common constant. A [second difference](Supplement/Suzuki/Axes.lean) separates their weights and forces a diagonal map. The [order](Supplement/Suzuki/Action.lean) is $(q^2+1)q^2(q-1)$.
* The [ordered pair of Sylow subgroups](Supplement/RootAction/Pair.lean) gives a solvable outer group. An automorphism stabilizing the pair and fixing its cyclic diagonal pointwise [acts on the root group by a scalar](Supplement/Suzuki/Fixed.lean). A nonzero additional central term would make $x\mapsto x^{1+\theta}$ additive.
* [The bounds](Supplement/Suzuki/Bounds.lean) give $|\operatorname{Aut}(T)|\le q^6$. All nontrivial central translations are conjugate, so their common support in a faithful action is a positive multiple of $q$. The [same argument](Supplement/Suzuki/Cost.lean) at the least index gives the intrinsic test. Above the order cutoff $2^{26}$ the power of two $q$ is at least 32, sufficient for the component estimate.

### Small Ree groups

A [small Ree presentation](Supplement/Ree/Image.lean) consists of a finite field $K$ of characteristic three with $q=|K|>9$, an automorphism $\theta$ squaring to cubing and an isomorphism onto the permutation group generated by [right translations](Supplement/Ree/Translations.lean) and [reversal](Supplement/Ree/Reversal.lean) on $K^3\cup\{\infty\}$. The [standard twist](Supplement/Ree/Field.lean) works for $q=3^{2m+1}$ with $m>0$. For the coordinate convention see [De Medts and Weiss, Theorem 1.1, (1.2)–(1.5)](https://cage.ugent.be/~tdemedts/preprints/reenorm.pdf#page=1). No classification or simplicity assertion is imported from that reference.

* The [trace identities](Supplement/Ree/Traces.lean) imply [anisotropy](Supplement/Ree/Norm.lean) and the reciprocal formulas. First adjoin all diagonal maps. A permutation fixing infinity and zero scales the norm and its associated pairing. The [axis argument](Supplement/Ree/AxisCover.lean) uses $q>9$ to rule out an injection into two copies of the prime field. A [Gram determinant](Supplement/Ree/Distinguish.lean) distinguishes the two axes. [Varying the first coordinate](Supplement/Ree/Rigidity.lean) then forces the diagonal weights. The [group order](Supplement/Ree/Action.lean) is $(q^3+1)q^3(q-1)$.
* [Squares of diagonals](Supplement/Ovoid/Squares.lean) are generated by translations and reversal. The [sign word](Supplement/Ree/Word.lean) supplies the diagonal at $-1$, a [nonsquare](Supplement/Ree/Short.lean). Thus adjoining the diagonals leaves the group unchanged. The [two-generator proof](Supplement/Ree/Pair.lean) fills the three coordinates successively, using cubes for the center.
* A pair of Sylow subgroups determines the torus. An automorphism stabilizing the pair and centralizing the torus [acts by a scalar](Supplement/Ree/Outer.lean) on the root group. This gives solvability of the outer group and $|\operatorname{Aut}(T)|\le q^8$.
* In any faithful action, a character detecting the last coordinate has [distinct translates](Supplement/Shears/Direction.lean) indexed by $K^\times\times K$. In each orbit at most a [fraction $(q-1)/q$](Supplement/Shears/Restricted.lean) of the characters trivial on a point stabilizer can detect this coordinate. Thus the [degree](Supplement/Ree/Degree.lean) is at least $q^2$, giving $|\operatorname{Aut}(T)|\le d^4$ for [both estimates](Supplement/Ree/Cost.lean).

### Simplicity of the two permutation groups

The presentations imply finiteness, noncommutativity and simplicity. In a [quotient with nontrivial kernel](Supplement/Ovoid/Quotient.lean), reversal has an affine representative. It inverts the torus, while conjugation by the affine representative fixes the torus modulo the root group. Each diagonal square therefore has image of order dividing both the torus and the root group orders. These orders are coprime.

A [fixed-point-free square](Supplement/Ovoid/Simplicity.lean) on the nonzero points makes the commutator map onto the root group, so every translation also vanishes. For [Suzuki](Supplement/Suzuki/Simple.lean) all parameters are squares. For [small Ree](Supplement/Ree/Simple.lean), a word with three reversals and two translations has trivial diagonal part. Reversal therefore vanishes too. The proofs apply directly to the groups generated by translations and reversal.

These permutation models address the Suzuki and small Ree families with the stated parameters. They do not cover the large Ree family $^2F_4$.

### Two generators along a path with two root lengths

Take four [rank-one axes](Supplement/MixedPair/Rotation.lean) $A,B,C,D$ over $F,F,K,K$. Write $n=s_A s_B s_C s_D$. The [path conditions](Supplement/MixedPair/Path.lean) require generation by the eight signed groups, an exponent reversing the four positive simple groups, commuting nonneighbors and the signed rank-two identities on $AB$ and $CD$. The latter follow from [images of adjacent blocks in degree three](Supplement/MixedPair/Edge.lean). They give $nX_A n^{-1}=X_B$ and $n^{-1}X_D n=X_C$ for the positive subgroups. Thus $n$ and the two positive end groups suffice.

For a nonidentity primitive unit $a$ of $K$, use $tX_A(1)$ and $X_D(1)n$. In the split case $K=F$ take $t=h_A(a)h_B(a^2)h_C(a)h_D(a)$. For the field extension take $t=h_C(a)h_D(a)$. Under the respective [Cartan relations](Supplement/MixedPair/Cartan.lean), the four multipliers are $(1,a,a^{-1},a)$ and $(1,N(a)^{-1},a,a)$, where $N$ is the field norm. Taking the $|K|$-th power of the first generator isolates $t$. The [commuting diagonals](Supplement/MixedPair/Torus.lean) allow a [commutator](Supplement/MixedPair/Extraction.lean) to recover a nonzero element in $X_D$. Its conjugates give $X_D$, hence $n$. The multiplier on $X_B$ spreads the first transported element over all nonidentity elements of $X_B$, even if $|F|=2$.

If both fields are binary, put $t=X_D(1)s_D$ and use $X_A(1)t,n$. The factors have coprime orders dividing two and three. The first end and its images under powers of $n$ recover $s_A,s_B$, hence $w=s_Cs_D$. Write $x=X_C(1),y=X_D(1)$ and $\delta=[x,y]$. The [two words](Supplement/MixedPair/Words.lean) $(tw^{-1})^2$ and $w(t^{-1}w^{-1})^2w^{-1}$ equal $y\delta$ and $\delta x$. Taking their commutator in reverse order [isolates](Supplement/MixedPair/Small.lean) $\delta$, hence $y$. This case uses no diagonal data. The [conclusion](Supplement/MixedPair/Conclusion.lean) concerns the stated presentations. It does not identify groups by type.

### Two generators at a simply laced fork

Take a [positive definite integral form](Supplement/Lattice/Form.lean) in a finite basis of simple roots of squared length two. The [root data](Supplement/Fork/Roots.lean) assign a subgroup $A_x$ to each vector of squared length two. The signed simple roots give a generating family of rank-one pairs. Their standard reflections permute the labels by integral reflections. Require $A_{x+y}\le [A_x,A_y]$ when the inner product is $-1$.

Order the simple roots along a stem ending at a vertex $a$, followed by arms $b$ and $c,d$. The [step condition](Supplement/Lattice/Step.lean) specifies the orthogonalities that let the ordered product $n$ carry a root to the next one along the stem. After removing the stem reflections, the operator $T=s_b s_c s_d$ satisfies $T^3a=a+b$. Thus the first simple root and its forward images [generate the integral lattice](Supplement/Lattice/Fork.lean).

For a subgroup containing $n$, the labels of the root groups it contains form a [stable set](Supplement/Lattice/Orbit.lean). Their sum is fixed, hence zero. Each negative is therefore a sum of available labels. A [shortening argument](Supplement/Lattice/Sums.lean) recovers every root in their lattice by the commutator inclusion.

Over the binary field, $n$ and the first root element $X_i(1)$ suffice. Otherwise require two initial steps $i,j,k$ and the [Cartan weights](Supplement/Fork/Cartan.lean) on distinct simple pairs. For a primitive unit $u$, set $t=h_i(u)h_j(u)$. Then $t$ and $ntn^{-1}$ commute and act on $X_i$ by [multipliers](Supplement/Fork/Torus.lean) $u$ and $u^{-1}$, including over the field of three elements. A [commutator](Supplement/Fork/Extraction.lean) in $\langle t,X_i(1)n\rangle$ recovers a nonzero root element, and powers of $t$ give the first root group. The [two-generator criterion](Supplement/Fork/Pair.lean) requires the specified data. No identification by abstract family name is asserted.

### A criterion using only pairs of simple axes

Use a positive definite integral form with diagonal two and nonpositive off-diagonal entries. At each vertex take a homomorphism from $\mathrm{SL}_2(K)$ to the same nontrivial group, with $K$ a common finite field. Require the images of the upper and lower root groups to generate. Across distinct vertices opposite signs commute, as do like signs on nonedges. At each ordered edge $i,j$, for each sign, write $X_i,X_j$ for the groups of that sign and $Y_i$ for its opposite at $i$. The remaining [rank-two conditions](Supplement/RankOneKernel/Maps.lean) are

$$
[X_i,[X_i,X_j]]=1,\qquad [Y_i,[X_i,X_j]]=X_j.
$$

The homomorphisms are [automatically injective](Supplement/RankOneKernel/Connected.lean) on the fork. Connectivity and generation make every simple root group nontrivial. The two subgroups $X_j$ and $[X_i,X_j]$ are distinct. Upper translations preserve the latter, whereas a [reflection word](Supplement/RankOneKernel/Neighbor.lean) interchanges the two. Hence a kernel element must be upper triangular, since two upper translations [reduce any other element](Supplement/RankOneKernel/Cell.lean) to such a word. Applying the test to conjugates leaves [only scalars](Supplement/RankOneKernel/Central.lean).

Only $-I$ in odd characteristic needs further consideration. If it maps to the identity, the standard reflection and its inverse give [inverse commutator components](Supplement/RankOneKernel/Remainder.lean) modulo a factor in $X_j$. Then every square in the reflected subgroup lies in $X_j$. [Squaring is onto](Supplement/RankOneKernel/Faithful.lean) there, contradicting the second displayed relation and $[Y_i,X_j]=1$. This argument also covers the fields of orders two and three.

No other root group is supplied. In $X_j\vee [X_i,X_j]$, taking commutators with $X_i$ and $Y_i$ [recovers both factors](Supplement/Amalgam/Blocks.lean). Every rank-one reflection word at $i$ with nonzero parameter [exchanges them](Supplement/Amalgam/Edge.lean). Along an edge, two reflections transport the pair at $i$ to the pair at $j$. Conjugating the first reflection therefore gives [a reflection word at $j$](Supplement/Amalgam/Transport.lean). This proves the [braid relation on generated subgroups](Supplement/Amalgam/Braid.lean).

Grow a positive root by successive simple steps, transporting the subgroup by the corresponding reflections. [Path independence](Supplement/Amalgam/Uniqueness.lean) follows by height induction. Adjacent final steps force a root of height two. Orthogonal final steps can be removed in either order. The braid relation handles [a simple reflection orthogonal to the root](Supplement/Amalgam/Orthogonal.lean). This constructs [both signs with the prescribed reflection action](Supplement/Amalgam/Reflection.lean).

For a root pair of inner product $0$ or $-1$, maximize the height of its sum over the finite orbit to [make both roots positive](Supplement/Amalgam/Dominant.lean). Among positive images, minimizing that height [makes both roots simple](Supplement/Amalgam/Pair.lean). Thus the [remaining commutators](Supplement/Amalgam/Rotate.lean) follow from the simple relations, reversing one sign for inner product $1$. Conversely, [restriction](Supplement/Amalgam/Restriction.lean) recovers the two displayed relations from [local root data](Supplement/Split/Data.lean) with reflection action and just upper commutator inclusions at inner product $-1$.

### An edge criterion from images of SL(3)

There is also a [sufficient condition](Supplement/Planes/Presentation.lean) formulated just with two subgroups per vertex. Require generation and commutation between vertices off the edges. On every edge require a homomorphism $\mathrm{SL}_3(K)\to G$ sending the two standard pairs $(U_{12},U_{21})$ and $(U_{23},U_{32})$ to the given pairs, in either order. Here $U_{ij}$ consists of the matrices $I+tE_{ij}$. These are equalities of images as subgroups. No injectivity, global parametrization or identification of the ambient group by name is required.

The [elementary matrix relations](Supplement/Planes/Elementary.lean) give the double commutators in [both orientations](Supplement/Planes/Edges.lean). Restricting [one incident homomorphism](Supplement/Planes/Axis.lean) at each vertex supplies the simple maps. The [four consequences](Supplement/Planes/Conclusion.lean) hold under the same nontriviality, finiteness and simplicity hypotheses as for the fork model. This gives an alternative way to establish membership in that model. The converse for the edge criterion is not used.

### Recovering the Cartan action

For adjacent $i,j$ the rank-one word $X_i(a)Y_i(-1/a)X_i(a)$ sends $X_j(t)$ by conjugation to [the commutator](Supplement/Pinning/String.lean) $[X_i(a),X_j(t)]$. Pull back along the reflection at $a=1$ to read a coordinate $F_a(t)$ on $X_j$. The maps are [additive in $a$ and compose multiplicatively](Supplement/Pinning/Coordinate.lean). For $a\ne0$ the inducing diagonal normalizes both root subgroups. Semilinearity gives $F_a(t^2)F_a(1)=F_a(t)^2$, also true at zero. Applying this to $a$ and $a+1$ yields $[F_a(t)-F_a(1)t]^2=0$, [including in characteristic two](Supplement/Pinning/Scalar.lean).

The automorphisms $a\mapsto F_a(1)$ on reversed edges are inverse. [Peeling leaves](Supplement/Pinning/Coherence.lean) gives a compatible field change at every vertex. The [resulting parametrization](Supplement/Pinning/Conclusion.lean) has the Cartan weights and keeps the labelled root groups and simple reflections fixed.

### A degree bound from local commutator inclusions

There is a second route to the [generating pair](Supplement/Split/Diagram.lean). Require nonpositive off-diagonal entries and a [path of at least three vertices](Supplement/Lattice/Shape.lean), ending at a vertex with two further arms of lengths one and two. The path and the arms exhaust the simple roots. The [nonedges](Supplement/Lattice/Path.lean) and [step conditions](Supplement/Lattice/Steps.lean) follow. Use either the [local data](Supplement/Split/Data.lean) or the equivalent rank-two conditions above.

[Rank one](Supplement/Split/Separation.lean) excludes commuting nonidentity elements in the first case. For each fixed nonidentity element of $A_x$, the commutator map from $A_y$ to $A_{x+y}$ is [bijective](Supplement/Split/Bracket.lean). For a root $z$ let $M(z)$ be the roots pairing to one with $z$. Only pairs $x,z-x$ can interact in $M(z)$. As soon as $|M(z)|\ge3$, a [third direction](Supplement/Lattice/Partners.lean) gives a diagonal fixing the second group and scaling the first and the central group by the same multiplier. This proves [linearity](Supplement/Split/Linear.lean), [independence and fusion](Supplement/Split/Directions.lean).

Let $r$ be the rank, $q$ the field size and $N$ the number of positive roots. A [weighted path](Supplement/Lattice/Rank.lean) gives $6\le r\le8$. The [trace identity](Supplement/Lattice/Trace.lean) and a [root of height $2r-1$](Supplement/Lattice/Tall.lean) show that $m=\max_i|M(e_i)|$ satisfies

$$
4r\le m+4,\qquad 4N\le r(m+4).
$$

Thus every faithful permutation action has [degree at least $q^{2r-1}$](Supplement/Split/Budget.lean). The [integer comparison](Supplement/Lattice/Budget.lean) proves the stronger power criterion with target $q^{3N+3r}$. The next argument bounds the order of the automorphism group by this target.

### From the fork relations to the order estimates

The [fork model](Supplement/Bruhat/Model.lean) uses the path and the rank-two conditions. It derives reflection action and the Cartan weights before applying the degree bound. For a finite simple group these suffice for all four reductions. In particular the model does not ask for a Sylow subgroup, a list of relative positions or the order of the group.

Write $U$ for the subgroup generated by the positive root groups. [Deleting a root of minimum height](Supplement/Bruhat/Closed.lean) proves that $U$ is a [group of order at most $q^N$](Supplement/Bruhat/Positive.lean) and a $p$-group for the field characteristic $p$. A [long word](Supplement/Lattice/Longest.lean) carries $U$ to the opposite subgroup $V$. Their intersection lies in every [remainder](Supplement/Bruhat/Remove.lean) obtained by deleting a simple root. It is [normal](Supplement/Bruhat/Disjoint.lean) and hence trivial by simplicity.

Let $H$ fix the root labels and centralize the simple diagonals. The multiplier on each simple root group is determined by [one value](Supplement/Bruhat/Scalar.lean), so $|H|$ [divides](Supplement/Bruhat/Torus.lean) $(q-1)^r$. Rank-one [folding](Supplement/Bruhat/Borel.lean) gives the [cover](Supplement/Bruhat/Cover.lean) by $UnB$ with $B=UH$ and $n$ a word of reflections. The [normalizer](Supplement/Bruhat/Normalizer.lean) of $U$ equals $B$. Its $p$-part proves [Sylow maximality](Supplement/Bruhat/Sylow.lean). This constructs the [chamber data](Supplement/Bruhat/Chambers.lean) needed for outer solvability.

The lattice action of a word is determined by its [inversion set](Supplement/Lattice/Uniqueness.lean). Equal actions have [lifts differing by an element of $H$](Supplement/Bruhat/Faithful.lean). Thus at most $2^N$ words suffice. The [two order bounds](Supplement/Bruhat/Order.lean) are

$$
|G|\le q^{3N+r},\qquad |\operatorname{Aut}(G)|\le |G|q^{2r}\le q^{3N+3r}.
$$

The proof of the second bound uses the stabilizer of a pair of opposite chambers. It does not use two-generation. The conclusions apply to any group equipped with the stated data. The construction of those data from an abstract classification is outside this argument.

### Two generators from a hexagon pinning

[Pinning](Supplement/Hexagon/Pinning.lean) specifies two embedded rank-one groups over $K$ and $F$, with $K/F$ finite and $|K|>2$. It gives two independent torus characters, generation by the two pairs of opposite simple root groups, and a rotation $n$ whose cube carries each simple root group onto its opposite. Only one torus conjugation by $n$ is required.

$$n\,d(a,1)\,n^{-1}=d(a^{-1},N_{K/F}(a)).$$

Take $a$ generating $K^\times$. The [two generators](Supplement/Hexagon/Pair.lean) are $d(a,1)X_2(1)$ and $X_1(1)n$. Raising the first to $|K|$ yields the torus element. A [commutator](Supplement/Hexagon/Rotation.lean) with its conjugate by the second gives a nonzero first-root element. Scaling recovers $X_1(K)$ and then $n$. Norm surjectivity gives the second root group even over the two-element field.

[Coroots](Supplement/Hexagon/Coroots.lean) derives the pinning from the simple reflections and their weights. The [coordinate change](Supplement/Hexagon/Cartan.lean) uses the long root first for the split convention and the short root first for the cubic convention. See [Kantor and Magaard, §3.1, (3.1)–(3.2)](https://pages.uoregon.edu/kantor/PAPERS/kantormagaard.pdf#page=27) for the root fields and norm in $G_2$ and $^3D_4$. Their [rank-two algorithm](https://pages.uoregon.edu/kantor/PAPERS/kantormagaard.pdf#page=26) assumes $q>9$. The Lean implications use only the stated root data. They do not infer a presentation from a family name.

### From positive root data to the order test

[Gallery](Supplement/Gallery/Data.lean) adds a positive subgroup $U$. The local hypotheses specify normalization by the torus, the two rank-one diagonals, the braid relation modulo the torus, disjointness of opposite positive subgroups, the sign of a simple root at each ascent and a factorization at each simple reflection. The resulting predicate is [Covered](Supplement/Gallery/Test.lean).

Write $k=|K|$ and $q=|F|$. Along a reduced gallery, [each intersection](Supplement/Gallery/Intersection.lean) factors into the new simple root group and a subgroup embedded in the next intersection. Hence $|U|$ divides $(kq)^3$. A [rank-one identity](Supplement/Gallery/Root.lean) gives a [Bruhat cover](Supplement/Gallery/Cover.lean) by alternating words of length at most six. [Pairing consecutive lengths](Supplement/Gallery/Bands.lean) bounds the number of cosets of the Borel subgroup by

$$(1+k)(1+q)(1+kq+(kq)^2).$$

This yields $|G|\le(kq)^7$ by [multiplication](Supplement/Gallery/Order.lean). The first torus factor contains an element of order $k-1$. Since $q\le k$, the two-generator result gives the [intrinsic test](Supplement/Gallery/Test.lean). Thus the alternative order hypothesis excludes these presentations.

### Constructing the positive subgroup

There is also a [construction from commutators](Supplement/RootStrings/Intervals.lean). Start with the same coroots, the two rank-one diagonals in the torus and the braid relation modulo the torus. Form the six root subgroups $R_0,\ldots,R_5$ by alternating reflection. Assume the following additional inclusions for $0\le i<j<6$.

$$[R_i,R_j]\le \langle R_\ell\mid i<\ell<j\rangle.$$

[Reversal](Supplement/RootStrings/Reverse.lean) recovers the other ordering. The intervals allow collection in either direction. Each tail is a $p$-group, and the product $U$ has order at most $(kq)^3$. Let $M$ be the tail omitting the first root. Both the first root and its opposite normalize $M$. If a $p$-subgroup $H$ contains that opposite root, then $M(H\cap N(M))$ is a $p$-group. A [nonzero fixed vector](Supplement/RootStrings/Separation.lean) in the corresponding two-space excludes every nonidentity element of the first root. Thus $H\cap U\le M$.

Each ascent now [removes exactly one root factor](Supplement/RootStrings/Step.lean) from the intersection. Six steps force [both](Supplement/RootStrings/Positive.lean) $|U|=(kq)^3$ and trivial intersection with its opposite. This construction assumes neither a Sylow subgroup nor a double-coset decomposition.

### An order criterion and uniqueness

For fixed coroot data the following conditions are [equivalent](Supplement/RootOrder/Equivalent.lean).

* A positive subgroup satisfying the gallery conditions exists.
* The two diagonal inclusions, the braid relation modulo the torus and the open-interval laws hold.
* The same diagonal and braid conditions hold, and $|\langle R_0,\ldots,R_5\rangle|$ divides $(kq)^3$.

In the third condition the generated subgroup is a $p$-group. A root meets the following tail [trivially](Supplement/RootOrder/Bound.lean) by rank-one separation after reflection. Hence the product of the tail order and the preceding root orders [never increases](Supplement/RootOrder/Factor.lean) as the cut moves right. Divisibility gives equality at every step and proves that each factorization is onto.

The first proper tail has a [larger normalizer](Supplement/RootOrder/Normalizer.lean) in the positive group. This supplies a nonidentity element of the first root normalizing the tail. The torus supplies the others. Reflecting a bracket successively toward each end now [places it](Supplement/RootOrder/Interior.lean) in two tails. Their [intersection](Supplement/RootOrder/Cuts.lean) is the open interval. This direction uses no collection rule. Conversely the ascent conditions of a gallery put each root in $U$. The order bounds on both sides then force $U=\langle R_0,\ldots,R_5\rangle$.

### The stabilizer of opposite chambers

For either source of the positive data, the [normalizer](Supplement/Chamber/Normalizer.lean) of $U$ is the Borel. Its relative index proves that $U$ is a [Sylow subgroup](Supplement/Chamber/Sylow.lean). The open cell [aligns a disjoint pair](Supplement/Chamber/Pair.lean) by inner automorphisms. The common normalizer is the torus.

Intersect the opposite subgroup with a [panel stabilizer](Supplement/Chamber/Panel.lean). The intersection contains the corresponding simple root group and has at most one more element. Divisibility forces equality. This [recovers](Supplement/Chamber/Recover.lean) both pairs of simple root groups, allowing an interchange on each side. Unequal root field sizes exclude both interchanges.

For $k=p^m$ and $q=p^n$, the two positive actions give [semilinear labels](Supplement/Chamber/Labels.lean). They [determine the negative actions](Supplement/Chamber/Fixing.lean) by a rank-one identity. The pair stabilizer has [derived length at most three](Supplement/Chamber/Outer.lean), and its image covers the outer group. The [automorphism bound](Supplement/Chamber/Bound.lean) is $|\operatorname{Aut}(G)|\le |G|mn$ for $k\ne q$ and $4|G|mn$ otherwise.

### Permutation degrees for the hexagon presentations

[RootModel](Supplement/HexagonDegree/Model.lean) combines the positive root data with conjugations on an abelian subgroup. The [derivation below](#deriving-the-actions-from-the-interval-inclusions) supplies them for both standard edges. The map to the group need only be a homomorphism with the indicated target elements nonidentity. Write $\alpha$ for the short simple root and $\beta$ for the long one.

* For $k=q$ or $q^3$, [three commuting coordinates](Supplement/HexagonDegree/Trace.lean) correspond to $2\alpha+\beta,3\alpha+\beta,3\alpha+2\beta$. The last coordinate admits shifts by $\operatorname{Tr}_{K/F}(ux)+ty$ and nonzero scalings. Distinct pairs $(u,t)$ give differences onto $F$. The trace is onto even when $\operatorname{Tr}(1)=0$. The [character bound](Supplement/Shears/Degree.lean) gives $d\ge kq^2$ in every faithful action.
* In split characteristic three, both internal brackets may vanish in the argument below. Then use [two pairs](Supplement/HexagonDegree/Double.lean) with targets $3\alpha+2\beta$ and $2\alpha+\beta$. Each shear and scaling fixes the other target. If a supported character detects both targets, changing the second scale gives [two disjoint copies](Supplement/Shears/Independent.lean) of the first family. Otherwise the two families are already disjoint. This yields $d\ge2q(q-1)$.
* The [automorphism bounds](Supplement/HexagonDegree/Orders.lean) are $q^{16}$ for equal fields and $q^{30}$ for the cubic extension. Above the order cutoff the split case has $q\ge4$, or $q\ge9$ in characteristic three. The [power comparison](Supplement/HexagonDegree/Power.lean) gives $d\ge32$ and $|\operatorname{Aut}(G)|\le d^6$ with the three coordinates, or $d\ge128$ and $|\operatorname{Aut}(G)|\le d^8$ with the two pairs. The residual permutation hypothesis therefore excludes these presentations.

### Deriving the actions from the interval inclusions

For the [split and cubic edges](Supplement/RootSplit/Exclusion.lean) the coroot and interval conditions above suffice. In the split case the common field has more than two elements. In the cubic case only the extension field needs more than two elements, which follows from its degree. The two conclusions give membership in the same `ExplicitModel` excluded by the search hypotheses.

Read the [positive groups](Supplement/RootCoordinates/Order.lean) from the long end as $B,C,Z,D,E,A$, with roots $\beta,\alpha+\beta,3\alpha+2\beta,2\alpha+\beta,3\alpha+\beta,\alpha$. Here $N$ is cubing or the relative norm. The simple scalars $x,y$ act on $A,B$ independently. Their [weights](Supplement/RootCoordinates/Action.lean) on $C,D,E,Z$ are $xy,N(x)y/x,N(x)y,N(x)y^2$, with the base field included in the extension.

1. If $B$ centralizes $Z$, a [rank-one identity](Supplement/RootIntervals/Coefficient.lean) and disjointness of successive factors give $[B(1),E(t)]=Z(t)$. Scaling gives the full [shear](Supplement/RootBrackets/Shear.lean). If $[B,Z]\ne1$, its $C$-coordinate instead forces $N$ to be [additive](Supplement/RootBrackets/Additive.lean) and hence the [characteristic to be three](Supplement/RootBrackets/Cube.lean).
2. The bracket $[C,E]$ has only $D,Z$ coordinates. In [odd characteristic](Supplement/RootBrackets/Odd.lean) a torus element negates both and fixes the inputs. In [characteristic two](Supplement/RootBrackets/Vanish.lean) conjugation by $B$ fixes the bracket. A nonzero $D$ coordinate would force all of $B$ to commute with $D$ and thus $C$ with $E$. A remaining nonzero $Z$ coordinate would intertwine additive squaring with $N$, again forcing characteristic three.
3. If $[C,D]=1$, then $N$ is [additive](Supplement/RootQuotient/Criterion.lean). The remaining case is $[B,Z]=1$ as well. In $[A(x),B(1)]$ the $E$ coordinate is a fixed [nonzero multiple](Supplement/RootQuotient/Leading.lean) of $N(x)$. The commutator product law gives additivity modulo the [invariant subgroup](Supplement/RootQuotient/Stable.lean) generated by $D,Z,C$. An additive norm is injective, excluding the cubic extension.
4. If $[C,D]\ne1$, its coefficient is a [linear functional of the product](Supplement/RootTrace/Pairing.lean). [Trace duality](Supplement/RootTrace/Dual.lean) gives every required shear, also in the [cubic case](Supplement/RootTrace/Triality.lean). In the remaining [split case](Supplement/RootSplit/Conclusion.lean) the characteristic is three. If $[E,Z]\ne1$, use the [reversed block](Supplement/RootSplit/Reverse.lean) $Z(x^3),C(y),D(z)$. Otherwise both shears act on [two pairs](Supplement/RootSplit/Double.lean). The proof requires neither a table of structure constants nor a lower bound on $q$ from a recognition algorithm.

### Simplicity for the two standard edges

The [split and cubic presentations](Supplement/RootSimple/Conclusion.lean) give nonabelian simple groups under the same size conditions. A normal subgroup inside the Borel lies in both opposite normalizers. Its commutators with the positive simple roots vanish, so the torus characters force [triviality](Supplement/RootSimple/Core.lean). This argument also establishes faithfulness of inner conjugation for arbitrary gallery data. The [permutation estimate](Supplement/HexagonDegree/Model.lean) therefore needs no separate assumption of simplicity or noncommutativity.

Otherwise, in the quotient a [negative simple root](Supplement/RootSimple/Outside.lean) maps into the image of $U$. So does its reflection. In [odd characteristic](Supplement/RootSimple/Odd.lean) its fourth power is one and its image is trivial. The reflection identifies opposite scalings on the other root and kills that root, then both. In [characteristic two](Supplement/RootSimple/Collapse.lean) the product of opposite unit elements has cube one. The reflection has the image of its positive unit element. Comparing the two conjugations on the long roots kills $B$. Then $C$ coincides with $A$ in the quotient and commutes with $D$. The short reflection centralizes the short root image while [inverting its character](Supplement/RootSimple/Equal.lean). Since the short field has more than two elements, the short root image is trivial too.

### Eight roots with a Suzuki panel

[The model](Supplement/OvoidPanel/Link.lean) uses a field of order $q>2$ in characteristic two with an automorphism $\sigma$ satisfying $\sigma^2(x)=x^2$. Put $\rho(x)=x\sigma(x)$. One panel is an embedded $\mathrm{SL}_2$ and the other an embedded Suzuki group. The linear diagonal at $a$ scales the leading Suzuki parameter by $a^{-1}$, and the Suzuki diagonal at $b$ scales the linear parameter by $(b\sigma^{-1}(b))^{-1}$. Opposite parameters have reciprocal weights. For a comparison with $^2F_4$ notation, see [Himstedt and Huang, Tables 1–3](https://mediatum.ub.tum.de/doc/1315608/1315608.pdf#page=3), where the field size is written $q^2$. The result here concerns the stated embeddings and relations. It does not identify a group from its family name or address the field of order two.

Write $s,t$ for the two reflections. [Two generators](Supplement/OvoidPanel/Pair.lean) require only that the four signed groups generate and that $(st)^4$ sends each positive endpoint to its negative. One generator combines a torus element centralizing the Suzuki group with a Suzuki translation. Its fourth power generates that torus. The other generator is a linear translation times $st$. [Conjugation](Supplement/OvoidPanel/Extract.lean) extracts a nonzero linear entry. Its orbit fills the linear subgroup. Now $st$ is available, giving the other scalings and both signs.

[The additional hypotheses](Supplement/EightRoots/Arc.lean) are $(st)^8=1$ and the commutator inclusions from each end into the intervening groups. The eight positive groups in order from the linear end are $A_0,B_1,A_2,B_3,A_4,B_5,A_6,B_7$. Write $C_i$ for the line of squares in $B_i$. The positive subgroup has [order](Supplement/EightRoots/Opposition.lean) $q^{12}$. There are at most eighteen words in the [cover](Supplement/EightRoots/Cover.lean), so the torus index is at most $18q^{24}\le q^{26}$. After aligning two opposite Sylow groups, the [two endpoint sizes](Supplement/OctagonOuter/Recognize.lean) distinguish the panels. Restriction to the Suzuki panel has [metabelian kernel](Supplement/OctagonOuter/Conclusion.lean). The image and kernel each have order at most $q^2$. This proves solvability of the outer group and the [automorphism bound](Supplement/OctagonOuter/Price.lean) $q^{30}$. The Suzuki subgroup alone supplies enough degree for the automorphism test.

The permutation estimate needs more. Here is how the [two independent shears](Supplement/OctagonPairs/Cases.lean) giving degree $q^3$ arise without specifying any structure coefficients.

* [Projection](Supplement/RootProjection/Eliminate.lean) to the first coordinate of an interval makes the commutator additive in its right argument. If a torus fixing the left argument scales the right argument by $\rho(b)$ and the projected value by a field automorphism applied to $b$, that value vanishes. Otherwise $\rho$ would be additive. Only the intervening subgroup must be normalized.
* This gives $[B_1,A_4]\le C_3$ and $[A_0,C_5]\le C_3$. For the [second inclusion](Supplement/OctagonCenters/Last.lean), first square in $B_5$ to reduce the leading term to $C_1$. The three projections to $C_1,A_2,A_4$ use the identity, $\sigma$ and $\sigma^2$ respectively. The last projection reverses the order of the commuting factors. The [linear reflection](Supplement/OctagonCenters/Detection.lean) forces the pairing on $A_0,C_5$ to be nonzero.
* If $C_1,C_5$ commute, use them as rows. Otherwise $[B_1,C_5]\subseteq C_3 A_4$ supplies an [element of $A_4$](Supplement/OctagonPairs/Split.lean) moved by $B_1$ and fixed by $A_2$. Its torus translates show that $A_2,A_4$ commute, so use those rows. In each case a [torus orbit](Supplement/OctagonPairs/Weights.lean) normalizes one nonzero pairing to field multiplication. The right reflection interchanges the rows and [fixes $C_3$ pointwise](Supplement/OctagonWeights/Reflection.lean), giving the second pairing.

Thus $d=q^3\ge 2^9$ and $|\operatorname{Aut}(G)|\le d^{10}$. The [last comparison](Supplement/OctagonPairs/Conclusion.lean) uses the direct automorphism bound, independently of the generating pair.

### Actions on 11, 12, 22, 23 and 24 letters

[The five presentations](Supplement/WittDegree/Model.lean) are faithful actions with the following parameters. The last two columns are alternatives. For the design notation and its connection with the Mathieu groups see [Beth, Jungnickel and Lenz, Chapter IV](https://doi.org/10.1017/CBO9780511549533.004). The proofs take the action as input. They do not identify an abstract simple group by its name or construct the designs.

| Degree | Transitivity | Group order | Preserved Steiner system |
| --- | --- | --- | --- |
| 11 | 4 | 7,920 | $S(4,5,11)$ |
| 12 | 5 | 95,040 | $S(5,6,12)$ |
| 22 | 3 | 443,520 | $S(3,6,22)$ |
| 23 | 4 | 10,200,960 | $S(4,7,23)$ |
| 24 | 5 | 244,823,040 | $S(5,8,24)$ |

**Orders in degrees 11 and 12.** An even action and either small design suffice. A determining set has just one [completion](Supplement/SmallWitt/Completion.lean), so its pointwise stabilizer fixes the entire block. Suppose it also fixes a point $x$ outside the block. Replace three points of the block by $x$ and then put back one of the three. The three resulting determining sets have distinct completions outside the original block and different from $x$. Each completion is fixed. This leaves at most two points moved, impossible for an even nonidentity permutation.

The pointwise stabilizer acts freely on six points, so its order divides six. An involution would move exactly six points. Thus the remaining multiplier divides three. In both degrees the order of the sharp action is $55$ modulo $121$. A multiplier of three would give $44$ modulo $121$. The Sylow congruence would then force the eleven-normalizer to have order $44$, which does not divide $110$. This [proves sharpness](Supplement/SmallWitt/Order.lean).

**Generation in degree 11.** An even-order subgroup containing an eleven-cycle [retains its full normalizer](Supplement/SmallWitt/LongCycle.lean) by transfer. If eight also divides the subgroup order, the index divides $18$ and is one modulo $11$, hence equals one. Applied to the [sign kernel](Supplement/SmallWitt/Generation.lean) this proves evenness directly from sharpness.

To [obtain an element of order eight](Supplement/SmallWitt/Eight.lean), let $B$ be the pointwise stabilizer of three letters, of order eight. Choose $a$ interchanging two of them while fixing the third and a fourth letter. In the absence of elements of order eight every member of $aB$ has order dividing four. Order four would give [two four-cycles and a transposition](Supplement/SmallWitt/Parity.lean), contrary to evenness. Thus $a$ inverts $B$, making $B$ abelian. The elements killed by squaring send the fourth letter injectively to fixed points of $a$ other than the third letter. There are at most two. Since the exponent divides four, both the kernel and the image of squaring have order at most two, a contradiction.

**Generation in degree 12.** Choose an element of order eight in a point stabilizer and then an eleven-cycle fixing a letter it moves. The orbit of that letter under the generated group has size one modulo eleven and is nontrivial. The group is [transitive](Supplement/SmallWitt/Twelve.lean), and the first point stabilizer in it has order divisible by both eight and eleven. The preceding criterion finishes the proof.

**Automorphisms in degrees 11 and 12.** In degree 11 the [letter stabilizers](Supplement/SmallWitt/Recognition.lean) are recovered from a five subgroup and primitivity on ten letters. In degree 12 fix a Sylow eleven subgroup $P$ and write $H$ for the stabilizer of its fixed letter $z$. All images of $H$ under automorphisms stabilizing $P$ contain $N(P)$. Fix an element $g$ of order five in $N(P)$. In any such image the [normalizer of $\langle g\rangle$](Supplement/SmallWitt/Five.lean) has order twenty and its centralizer has order five. Thus some $t$ conjugates $g$ to $g^2$. The [two Sylow congruences](Supplement/SmallWitt/Square.lean) show that $P,g,t$ generate that image.

Record $tz$, one of the two fixed letters of $g$. If $t$ and $u$ give the same record, $t^{-1}u$ lies in $H$ and centralizes $g$, so it belongs to $\langle g\rangle$. The two images coincide. Hence there are [at most two images](Supplement/SmallWitt/Images.lean). Only the subgroup also stabilizing $H$ is made to act on the [original letters](Supplement/SmallWitt/Origin.lean). It embeds in the permutation normalizer of $P$ of order $110$. Since $|N(P)|=55$, the [outer order divides four](Supplement/SmallWitt/Bounds.lean). This argument does not assume that all automorphisms preserve the given action.

**Orders in degrees 22, 23 and 24.** In strength $t$, any $t$ points determine a unique block. Two distinct blocks sharing $t-2$ points [meet in one more](Supplement/Octads/Meet.lean). A point off the first block in the second completes the common set to a $(t-1)$-set. The five remaining points in the first block determine different blocks through this set, exhausting the pencil. This [separates pairs of outside points](Supplement/Octads/Outside.lean) and proves that the pointwise block stabilizer acts freely on the 16 outside points. The setwise stabilizer induces a $t$-transitive group on $t+3$ letters, of index at most six. At strengths four and five the coset action [kills elements of order seven](Supplement/OctadAction/Index.lean), hence kills all three-cycles. The index therefore divides two. We obtain a [multiplier](Supplement/OctadAction/Multiplier.lean) $m$ dividing 32 such that $m$ times the order of the pointwise stabilizer of $t$ points equals 96. In a nonabelian simple group the action is even. The [normalizer of a 23-cycle](Supplement/LongCycle/Odd.lean) has odd order, and the Sylow congruence [forces](Supplement/LongCycle/Recover.lean) $m=2$.

**The derived plane.** At strength three the index bound only gives $m\mid96$ and $m|G|=887040$. An involution [cannot fix just two letters](Supplement/PlaneDesign/Involution.lean). A block through one but not the other intersects its image in two or six letters, an invariant set of even size with just one fixed point. For $p=7,11$ a subgroup of order $p$ fixes at most one letter. A normalizing involution centralizing this subgroup would have support divisible by both $p$ and four. Otherwise it fixes at most one letter on each regular orbit. Thus [both normalizers are odd](Supplement/PlaneDesign/Odd.lean). Their orders divide 63 and 55 respectively. Transfer forces 55 at eleven. The two Sylow congruences then [force the multiplier two](Supplement/PlaneDesign/Order.lean).

In degree 22 [any elements of orders 7 and 11 generate](Supplement/PlaneAction/Generate.lean). Their subgroup retains both normalizer orders by transfer, so its index divides 384 and is one modulo 77. An automorphic image of a point stabilizer [fixes one letter](Supplement/PlaneAction/Recognition.lean). The alternative would give an orbit of size seven. In the original stabilizer a degree-seven coset action has nontrivial kernel by order. The kernel is transitive on the remaining 21 letters by primitivity, forcing seven to divide both the kernel order and its index. The two [normalizer bounds](Supplement/PlaneAction/Automorphisms.lean) in the recovered action give $|\operatorname{Out}(G)|\mid\gcd(588,44)=4$. All acting groups here satisfy the small-order cutoff.

**Generation in degrees 23 and 24.** In either degree let $K$ be a transitive subgroup of order divisible by 7 and 23. Transfer forces its [23-normalizer](Supplement/WittGeneration/Inside.lean) to have order 253, as in the ambient group. This also gives the prime 11. Its normalizer in $K$ is transitive on the one or two fixed points, losing at most a factor of five. Thus $[G:K]$ divides 5760, is one modulo 23 and is one or five modulo 11. The [complementary divisor](Supplement/WittGeneration/Index.lean) forces index one. A [generating pair](Supplement/WittGeneration/Generate.lean) consists of a long cycle and an element of order seven moving the fixed point if present.

**Automorphisms and other degrees for these two actions.** The [point stabilizers](Supplement/WittLetters/Letter.lean) recover the letters. In degree 23 an orbit argument modulo 7 and 11 excludes a [split into 11 and 12](Supplement/WittLetters/Smaller.lean). In degree 24 use the transitive subgroup result. Automorphisms therefore act faithfully on the same letters. The [normalizer bound](Supplement/WittLetters/Outer.lean) gives $|\operatorname{Aut}(G)|\mid 2|G|$, enough for solvability of the outer group and the automorphism test. For any subgroup containing the inner group, a faithful transitive action has [degree at least 23 and no degree from 25 to 31](Supplement/WittDegree/Gap.lean). In that interval a 23-cycle would have between two and eight fixed points, their number dividing 22. This leaves degree 25, which cannot divide the group order. The [two-copy estimate](Supplement/WittDegree/Budget.lean) covers 23 and 24.

### A chamber criterion in arbitrary rank

For a finite $G$, [Panels.Covered](Supplement/Panels/Covered.lean) implies both solvability of $\operatorname{Out}(G)$ and $|\operatorname{Aut}(G)|\le |G|^2$. Neither conclusion assumes simplicity or two-generation. The presentation requires the following data.

* A [generating family](Supplement/Panels/Frame.lean) of pairs $X_i,Y_i$ of upper and lower root groups of embedded $\mathrm{SL}_2(K_i)$. Distinct indices commute across the two signs. Join $i,j$ when $X_i,X_j$ do not commute elementwise. With [at most four indices](Supplement/Panels/Four.lean) no further graph assumption is needed. Otherwise each nonempty induced subgraph must have a vertex of degree at most one, and at most four vertices in the whole graph can have degree at most one, counting isolated vertices.
* A [Sylow subgroup](Supplement/Panels/Positions.lean) $U$ containing the $X_i$ and an element $w$ exchanging $U$ with a disjoint conjugate $V$. It sends the $X_i$ to the $Y_i$ up to a permutation. A set of conjugate positions meets every $B=N_G(U)$ orbit and is stable under $w$. Each chosen position other than $U$ contains some $Y_i$.
* For the standard reflection $s_i$ and rank-one diagonals, the diagonals lie in $B$ and $B s_i\subseteq X_i s_i B$.

The [opposite position](Supplement/Panels/Alignment.lean) is unique among the representatives. After aligning one Sylow subgroup, an inner adjustment by $B$ therefore aligns the other. The [panel calculation](Supplement/Panels/Panel.lean) gives $V\cap\langle B,Y_i\rangle=Y_i$. It uses the bound $1+|K_i|$ for the number of cosets and divisibility by $|K_i|$. [Descent in both directions](Supplement/Panels/Recognize.lean) recovers the permutation of the root groups. Noncommutation matches the two signs.

Use the permutation of all indices in rank at most four. In higher rank the [leaf action](Supplement/Diagram/Action.lean) detects the diagram permutation. Its kernel has [derived length at most two](Supplement/Panels/Solvable.lean). On each axis the [rank-one word](Supplement/Weyl/Reflection.lean) recovers square multipliers. Differences of squares then give [semilinearity](Supplement/Weyl/Labels.lean), also in characteristic two. The proof requires no surjectivity of diagonal weights.

Write $q_i=|K_i|$, $f_i=[K_i:\mathbb F_p]$ and let $l$ count the indices used for this permutation action. The aligned subgroup has order at most $l!\prod_i(q_i-1)f_i$. The [factor comparison](Supplement/Panels/Factors.lean) bounds this by $(\prod_i q_i)^2$. Each $Y_i$ detects its own [positive parameter](Supplement/Panels/Positive.lean), so $\prod_i q_i\le |U|$ and $|U|^2\le |G|$. The alignment costs at most another factor $|G|$.

The [residual outer-group input](Supplement/Residual.lean) excludes all such presentations. The [two order estimates](Supplement/Panels/Estimates.lean) also follow in the presence of the paired directions and size inequality above. Those directions can be different from the simple roots. These are sufficient criteria on the data, with no claim that an abstract family name supplies them.

### Deriving chambers with different parameter fields

The [root chart](Supplement/RootSystem/Chart.lean) assigns two subgroups $A_x,Z_x$ to each index $x$ of a positive root. Simple indices are the opposite pairs of a generating frame. A simple reflection exchanges its own pair and permutes the other pairs preserving signs. Repeated descent in height reaches a simple index. The simple scales act by reciprocal multipliers on every simple pair. Positive commutators lie in the subgroup generated at heights strictly above both arguments. Assume a finite simple ambient group, finitely many indices and finite fields of the same characteristic $p$.

[Collection](Supplement/RootSystem/Positive.lean) gives a $p$-group $U$ of order at most $\prod_x|A_x|$. Let $T$ be the group acting by reciprocal scalars on the simple pairs. It [normalizes](Supplement/RootSystem/Scalars.lean) every positive root group by height descent. To reduce a reflection word $s_iw$, pull the simple pair at $i$ back through $w$. If the positive member stays positive then the image of $U$ contains the negative simple group at $i$. Otherwise the first turn that changes its sign [cancels](Supplement/RootSystem/Deletion.lean) with $s_i$ up to a factor in $T$. Transport of the two ordered groups suffices even with different parameter fields.

This [deletion argument](Supplement/RootSystem/Descent.lean) and the [rank-one covering argument](Supplement/RootSystem/Cover.lean) give $N(U)=UT$. Since no [nonidentity diagonal](Supplement/RootSystem/Torus.lean) has order $p$, the [normalizer criterion](Supplement/RootSystem/Sylow.lean) makes $U$ a Sylow subgroup. A word sending the positive simple groups to the negative ones up to permutation [also reverses the other side](Supplement/RootSystem/Reversal.lean). The [intersection](Supplement/RootSystem/Opposite.lean) is normal and hence trivial. Each relative position is [encoded](Supplement/RootSystem/Positions.lean) by one sign per positive index, so there are at most $\prod_x|A_x|$ positions. This yields the [chamber hypotheses and both counts](Supplement/RootSystem/Chambers.lean) below without assuming a group order or a Weyl group presentation.

### A rank-four presentation with two root lengths

Here is a more concrete [criterion](Supplement/TwoLengths/Model.lean) with the relative roots of type $F_4$. It treats a split parameter field and a quadratic extension at the two short nodes. In simple coordinates $(a,b,c,d)$ from the long end use
$$
Q=2a^2+2b^2+c^2+d^2-2ab-2bc-cd.
$$
Short roots have $Q=1$. Long roots have $Q=2$ and both $c,d$ even. Positive roots have nonnegative coordinates. The [hypotheses](Supplement/TwoLengths/Data.lean) are a generating frame with cross-sign commutation, root groups with the simple reflection action, the indicated simple scale multipliers and the positive commutator inclusions by height. There are no assumptions on a Sylow subgroup, a reversing word, the order of the group, or the size of an automorphism group.

For a positive root only a reflection in that same simple root can make a coordinate negative. Indeed, [deleting that coordinate](Supplement/TwoLengths/Chamber.lean) separates its contribution to the norm from a nonnegative remainder. Parity forces the remainder to vanish if the reflected coordinate is negative. The sum of the weighted coordinate drops is $2Q$, giving descent. The [sixth power](Supplement/TwoLengths/Rotation.lean) of the ordered product acts by negation. Thus the reversal and both inward steps used in the generating pair follow from the lattice.

For the binary field the [ordinary edge](Supplement/TwoLengths/Edge.lean) also follows. Among roots above height one the face on $C,D$ contains only $C+D$, and that on $A,D$ is empty. [Reflecting the face](Supplement/TwoLengths/Turns.lean) sends its simple groups to negative groups and preserves positivity outside the face. After collecting the one possible factor, [trivial intersection](Supplement/TwoLengths/Slice.lean) kills the remaining product. The short commutator is nontrivial since otherwise two simple groups would coincide. This proves [binary generation](Supplement/TwoLengths/Split.lean) without a diagonal hypothesis. The [quadratic case](Supplement/TwoLengths/Twisted.lean) includes the extension of order four over the binary field.

The [long roots](Supplement/TwoLengths/Dual.lean) inject into integral four-vectors with sum of squares two. There are at most $\binom42 2^2=24$ such vectors. A linear map doubling $Q$ sends short roots injectively to long roots. Taking signs into account [bounds each positive family](Supplement/TwoLengths/Counts.lean) by twelve. Consequently the chamber counts use $(N,r)=(24,4)$ in the split case and $(36,6)$ in the quadratic case. All four reductions follow from the presentation. Identifying an abstract simple group with one of these presentations is a separate task.

#### Recovering the long commutators

The height hypothesis on a commutator does not specify its root support. [Collecting the roots](Supplement/RootSystem/Common.lean) inside a pair of subgroups with trivial intersection lets us discard all factors on the wrong side. For an integral functional, reflect in a simple root of negative value. The [number of negative values](Supplement/RootCone/Dual.lean) on the positive roots decreases. In this way, [opposite chambers](Supplement/RootCone/Separation.lean) test every integral half-space, including its boundary. To bound $[U_x,U_y]$ one now checks only roots higher than both inputs that satisfy [every common inequality](Supplement/RootCone/Bracket.lean) of $x$ and $y$.

Use transverse coordinates $(u,v,w)=(d-a,c-a-d,2b-a-c)$. Then $2Q=a^2+u^2+v^2+w^2$. The highest root has $a=2$ and transverse coordinates zero. Two roots with $a=1$ [commute](Supplement/RootCone/Pairs.lean) unless their transverse coordinates are opposite. Even then the commutator belongs to the highest root group. In the string through the first simple root, the rank-one interchange [determines this central value](Supplement/RootCone/Swaps.lean). Pulling back along the interchange gives [the product $ts$](Supplement/RootCone/Coordinates.lean). Signed permutations in the other three reflections fix the center pointwise and give [four pairs with that same product](Supplement/RootCone/Long.lean).

Thus $\mu(T)\ge q^5$. The chamber bounds give $|\operatorname{Aut}(T)|\le q^{80}$ or $q^{120}$, respectively. In particular the [bound by $\mu(T)^{24}$](Supplement/RootCone/Conclusion.lean) and the intrinsic test hold for every presentation, including $q=2$. The same four pairs suffice for `Fusion.Power` for $q\ge8$ in the split case and $q\ge32$ in the quadratic case. The next argument covers every field size.

#### Recovering the short commutators

In transverse coordinates take the short directions $-e_w,e_w$ of grade one and the long direction $2e_w$ of grade zero. Denote the first short parameter by $X(t)$ and the central parameter by $Z(t)$. The short reflection interchanges the long direction with the center and preserves the second short group. Its coroot acts on the center by the [character](Supplement/ShortPairs/Coroot.lean) $N$, the square in the split case and the field norm in the quadratic case.

Pull $Z(1)$ back by this interchange to $b$ in the long group. The [rank-one word](Supplement/ShortPairs/String.lean) determines the last coordinate in $[X(t),b]=Y(t)Z(N(t))$. The [comparison at $t+u$](Supplement/ShortPairs/Polarize.lean) gives

$$
[X(t),Y(u)]=Z\bigl(N(t+u)-N(t)-N(u)\bigr).
$$

Permuting the transverse coordinates [gives three pairs](Supplement/ShortPairs/Blocks.lean) commuting with the long pairs. The polarization is $2tu$ in the split case. In the extension it is [the trace form](Supplement/ShortPairs/Norm.lean) $tu^q+t^qu$ in every characteristic.

In split characteristic two this polarization vanishes. A [second interchange](Supplement/BinaryStrings/Companion.lean) along the long simple root identifies $Y$ with the image of $X$ under a single turn. In particular $Y$ fills its root group. Squaring is onto the finite ground field, so diagonal conjugation gives [every shear](Supplement/BinaryStrings/Twist.lean)

$$
X(u)\longmapsto X(u)Y(tu)Z(tu^2).
$$

The same turn exchanges the two parameters. The ordinary short string supplies [linear transfers](Supplement/BinaryStrings/Linear.lean) with the same coefficient on both sides. Perpendicular short groups [commute](Supplement/BinaryStrings/Orthogonal.lean) by transport of the vanishing polarization, so unused coordinates are fixed. The two adjacent interchanges then give [all required conjugations](Supplement/BinaryStrings/Moves.lean). This proves the [permutation estimate](Supplement/BinaryStrings/Conclusion.lean) even at $q=2$.

### Unequal fields in rank at most four

Suppose $U$ itself can move each conjugate of $U$ to a chosen position. Let $N$ bound both $|U|$ and the number of positions by $q^N$, and let $\prod_i |K_i|\le q^r$. To count ordered opposite pairs, first choose a position and an element of $U$. A second element of $U$ suffices to [align the opposite](Supplement/OrbitCost/Strong.lean) by uniqueness. This bounds the index of the ordered stabilizer by $q^{3N}$ and gives [automorphism order](Supplement/OrbitCost/Sizes.lean) at most $q^{3N+2r}$.

The [three comparisons](Supplement/OrbitCost/Prices.lean) use four ordinary pairs and three further pairs of parameters over a ground field of order $q$. They take commutation and conjugation laws as inputs. The rank-four argument above constructs all of these inputs from the root groups.

| Further pairs | $(N,r)$ | Lower bound on degree | Upper bound on automorphism order from the chamber data |
| --- | --- | --- | --- |
| Scalar coefficient $2\ne0$ | $(24,4)$ | $q^8$ | $q^{80}$ |
| Commuting parameters with the quadratic moves in characteristic two | $(24,4)$ | $q^9$ | $q^{80}$ |
| Involutory trace on a quadratic field extension | $(36,6)$ | $q^{11}$ | $q^{120}$ |

In the first row scale one side by $1/2$. In the third, for $a$ moved by the [relative Frobenius](Supplement/PairedForms/Frobenius.lean) $\sigma$, put $d=a-\sigma(a)$. The lists $(1,a)$ and $(a/d,-1/d)$ are [dual](Supplement/PairedForms/Trace.lean) for $x\sigma(y)+\sigma(x)y$. Each extension pair therefore supplies two ordinary pairs even in characteristic two. In both rows the detecting line must be fused. The middle row uses the central character argument above. These comparisons do not by themselves construct the chamber or identify the group.

### Centralizer descent without a generation assumption

For a nonabelian minimal normal section, the action permutes $k$ simple factors. Each lifted factor spans a [central simple algebra](Supplement/ComponentAlgebra.lean) of the same dimension $b$ over the normalized scalar field of order $q$. The factors themselves need not be normal. For one source factor, choose a [representative](Supplement/Inner/Permute.lean) for each destination. Dividing by it leaves a scalar-linear conjugation stabilizing the algebra. Expand this map in [left and right multiplications](Supplement/Inner/Coefficients.lean). Multiplicativity turns any nonzero right coefficient into an intertwiner. Its left annihilator is a proper two-sided ideal, so [finiteness makes the coefficient a unit](Supplement/Inner/Inner.lean).

Thus one destination and one algebra element per factor distinguish the [cosets of the centralizer](Supplement/ComponentCount.lean), giving at most $(kq^b)^k$ choices in the linear kernel. The commuting factors give $b^k$ at most the width of the section.

Write $q$ for the order of the normalized scalar field, $d$ for the dimension over it and $m=q^d$. Let $H$ be the linear kernel. A field automorphism is [determined by the image of a generator of the units](Supplement/ScalarField.lean), giving $4[P:H]\le4(q-1)\le q^2$. The [fourth-power threshold](Supplement/SectionCost.lean) is strict. If $4|P|>m^4$ then $q^{4d}<q^{2+d^2}$, hence $d\ge4$.

* An abelian projective factor of order $t$ requires $q\ge3$. Otherwise all conjugation characters are trivial and its lift is scalar. Its algebra has dimension $a\ge t$. Put $z=(\ln t+\tfrac12\ln 2)/4$. The tangent inequality $z\le e^{z-1}$ and $16\sqrt[4]{2}<(7/2)e^2\ln 2\ln 3$ give $t^{\lfloor\log_2 t\rfloor+1}\le q^{(7/2)\sqrt t}$. For $t\ge8$ this costs at most $3a/2$ in base $q$. For $t<8$ two generators suffice and $t^2\le3^t$.
* For $k$ simple factors, each component algebra has dimension $b\ge3$. The [count of conjugations](Supplement/ComponentCount.lean) above costs at most $k(k-1+b)\le b^k\le a$. When $k\ge2$, the inequality $k^2(k+2)^2<9\cdot3^k$ bounds this cost by $3\sqrt{b^k}\le3d$.
* If every step has $2\le a\le d$, the [successive dimensions](Supplement/IndexDescent.lean) have product at most $d^2$. Since $(\ln a)/a\ge(\ln d)/d$ on these integers, their sum is at most $2d$. Including the terminal scalars and the field action gives $4|P|\le q^{3d+3}\le m^4$.
* Suppose $a>d$. The centralizer in $H$ has algebra dimension $c$ with $ac\le d^2$, so $c<d$. For an abelian factor and $d\ge6$, the [dimension estimate](Supplement/IndexArithmetic.lean) gives $(7/2)\sqrt{a}+c+2\le4d$. For $4\le d<6$, use $tc\le d^2\le25$, $3^{c+2}\le 27c^5$ and $27d^{10}\le3^{4d}$. For several simple factors the cost is at most $3d+c+2$ when $c\le d-2$. If $c=d-1$, then $a\le d+1$ and the other bound gives $3a/2+c+2\le 4d$. Thus only one nonabelian simple factor can occur at this step. The centralizer of its quasisimple lift has order at most $q^{c+1}\le m$.

The elementary [tensor estimate](Supplement/IndexArithmetic.lean) can also be checked separately. For a prime $\ell$, if $\ell^r=m_1^2$ with $r>0$, then $r=2h$ and $\ell^{2h(2h+1)}\le3^{4\ell^h-3}$. Given $q\ge3$, $f\le q-1$ and $4m_1+u\le4d$, this rules out the proposed size whenever $|P|\le f(q-1)\ell^{r(r+1)}q^u$. Here $m_1$ is the largest tensor degree and $u$ is the sum of squares of the others. This checks the numerical argument once the tensor data have been supplied. The centralizer descent above gives an independent group-theoretic proof.

### The residual bound on automorphisms

Let $P$ be the primitive linear group, $m$ the size of its space, $G$ the normal quasisimple subgroup and $V$ one simple summand on restriction. Put $u=|V|$, $d=|D|$, $r=\dim_D V$, $T=G/Z(G)$ and $C=C_P(G)$. The section argument gives $|C|\le m$ without a generation assumption. The preliminary dimension estimate uses just $|C|\le m^2$. Since $G$ is perfect, [conjugation on $T$](Supplement/Threshold/Central.lean) has kernel exactly $C$. In particular $|P|\le|\operatorname{Aut}(T)|\,|C|$.

* With [one copy](Supplement/Threshold/OneCopy.lean), $u=m$, all ambient elements act as additive implementers, and $C$ injects into $D^\times$. Thus $u^{40}<|P|\le u^{r+1}$ and $u^{40}<|\operatorname{Aut}(T)|(d-1)$.
* With [at least two copies](Supplement/Threshold/Bounds.lean), $u^2\le m$. Both the implementer count and the automorphism count exceed $m^{38}\ge u^{40}$.

In each case $r\ge40$. On the [projective points](Supplement/Threshold/Degree.lean) the kernel is exactly the scalar center. Thus $\mu(T)(d-1)\le u-1$. For each $t\in T$, [multiplying powers of a lift by all nonzero scalars](Supplement/Orders/Powers.lean) gives $\operatorname{ord}(t)(d-1)\le u$. Finally $2^{40}(d-1)\le d^{40}\le u$. Hence $h(t)(d-1)\le u$, so the intrinsic test contradicts the strict automorphism inequality. The residual hypothesis and the classical reduction force $T$ to be alternating, a linear image or a classical model of dimension at least 36. Each family comes with a proved generating pair. Now $|\operatorname{Aut}(T)|\le |T|^2$. If $|G|\le u^{19}$, this would imply $|\operatorname{Aut}(T)|(d-1)\le u^{39}$, a contradiction. The [resulting comparison](Supplement/Threshold/Choice.lean) supplies the constituent. The [count below](#bounding-the-index-after-the-family-comparison) bounds the index by $m^2$ without a second classification call.

### A sufficient condition using sections

Suppose a finite simple group $G$ has a subgroup mapping onto a nontrivial group $T$. Then $\mu(T)\le\mu(G)$. Start from the [minimum coset action](Supplement/Index/Least.lean) of $G$ and restrict it to the subgroup. In a group acting faithfully and mapping onto $T$, a subgroup of minimum index either has proper image or still maps onto $T$. In the latter case [repeat with that subgroup](Supplement/Sections/Degree.lean), which has smaller order. This also works when the kernel is transitive.

For a projective section over a field of order $q$, the [resulting bound](Supplement/Sections/Estimates.lean) is $q^e\le h(1)^{20}$ with the following exponents.

| Section | $e$ |
| --- | --- |
| Projective special linear, $n=2$ | $19$ |
| Projective special linear, $n\ge3$ | $20(n-1)$ |
| Projectivized derived polar group, $n\ge9$ | $20(n-3)-2$ |

On a projective line $q\le 2h(1)$, so the floor $2^{40}$ absorbs $2^{19}$. In the polar case $(16/15)^{20}\le4\le q^2$. For example, $n=16$ gives $e=258$. This implication requires both the section map and a separate order upper bound.

`Inputs.of_sections` takes the first three inputs and [SectionCover](Supplement/Sections/Cover.lean). For each nonalternating nonabelian simple group outside the explicit models it suffices to prove one of $|G|\le 2^{800}$, $|G|\le\operatorname{ord}(t)^{20}$ or $|G|\le q^e$ with a section as above. The [automorphism variant](Supplement/Sections/Profile.lean) doubles each exponent for $|\operatorname{Aut}(G)|$ and implies `SimpleOrderInput` without a generation assumption. These are sufficient conditions. The existence of such a cover is not proved.

### Compatibility with the previous order hypothesis

Two [order tests](Supplement/Orders/Criterion.lean) require no classification. Write $Z=Z(G)$ and $T=G/Z$. Density makes $Z$ scalar, so $|T|\le 2^{683}$ gives $|G|\le |D|^{684}\le |V|^{19}$. For $t\in T$, take a lift and multiply its first $\operatorname{ord}(t)$ powers, starting at the identity, by every central element. These distinct operators lie in the [algebra generated by the lift](Supplement/Orders/Powers.lean), of dimension at most $\dim_D V$ by Cayley–Hamilton. Thus $\operatorname{ord}(t)|Z|\le |V|$, including when the characteristic divides the order. Consequently $|T|\le\operatorname{ord}(t)^{19}$ also suffices.

For a nontrivial quotient of $\mathrm{SL}_n(K)$, an [elementary subgroup survives](Supplement/LinearPair/Roots.lean). A diagonal acting by the square of a primitive element then has image of order at least $(|K|-1)/2$. For $n\le4$ the matrix count gives $|T|\le |K|^{16}$, so [one of the tests applies](Supplement/Orders/SmallLinear.lean). This argument does not require the kernel to be central.

[The numerical equivalence](Supplement/RepresentationOrder.lean) identifies `RepresentationInput` with the previous linear order bound $|G|\le |V|^{19}$ on the indicated residual quotients. One direction excludes the strict order inequality. For the converse, suppose the comparison holds above that threshold. Density rules out the reducible odd orthogonal lift. Perfection then turns projective equality into equality of the extended images. Faithfulness identifies the central quotient with a classical model of dimension greater than 35, contradicting the exclusions. The new search bypasses this equivalence.

### Descent in common coordinates

[The descent theorem](Supplement/ScalarDescent.lean) recovers a single scalar $\delta$ and identifies the images of the two coefficient fields in the extension. It applies after [perfection restores the ordinary images](Supplement/PerfectImages.lean) from the projective ones.

Write $C$ for the common field, $T$ for the natural image over $K$ and $U\subset C^t$ for the transported copy of the simple module over the prime field. The copy $U$ spans $C^t$. In natural coordinates the [operator ring](Supplement/MatrixUnits.lean) contains $aE_{13}$ for every $a\in K$. Choose $u\in U$ with $\delta=u_3\ne0$. Applying these operators gives $\delta K e_1\subseteq U$. The translates of this whole line span $\delta K^t$ additively, since $T$ acts irreducibly over $K$. Thus $\delta K^t\subseteq U$, and simplicity over the prime field gives equality. No closure of $U$ under $K$ is assumed.

In an arbitrary basis the [line argument](Supplement/ScalarLine.lean) uses a fixed nonzero vector and one common surjective coefficient function. The scalars in $C$ preserving the original rational copy are precisely the image of $D$, as one sees on a basis vector. The same test on $\delta K^t$ recovers the image of $K$. The direct argument uses concrete rank-one operators. The older projection argument remains available for the weaker hypothesis of stability on additive subgroups.

### Identification from the projective quotient

[Recognition.identify](Supplement/Recognition/Conclusion.lean) compares two of the specified classical rows in the same defining characteristic $p$, over possibly different fields and in dimensions at least 9. An isomorphism of the derived groups modulo their centers determines the family, the matrix field order and the dimension. The proof does not require simplicity or a table of group orders.

1. Consider subgroups normalizing some $p$-subgroup of order greater than two. [Lifting through the center](Supplement/Recognition/Local.lean) and taking fixed vectors gives a nonzero invariant subspace. In the polar case one obtains a [totally singular subspace](Supplement/Recognition/LocalSpace.lean). The strict cutoff excludes a [single symmetry](Supplement/Recognition/Radical.lean) in characteristic two.
2. [Ordinary points and hyperplanes](Supplement/Recognition/LinearLeast.lean) give the minimum index in the linear case. For a form, [singular point stabilizers](Supplement/Recognition/PolarLeast.lean) are the unique class attaining the minimum. For a preserved totally singular $r$-space with $r>1$, fix a $j$-space in it pointwise. The ambient stabilizer in the derived group can [move the next vector](Supplement/Recognition/ExtensionOrbit.lean) to every singular extension. The restricted orbit has size at most $q^r-q^j$. Comparing the orbits gives a [factor](Supplement/Recognition/IndexStep.lean) of at least $q^{n-r-j-1}$ in the relative index. After the first vector, use $j=1$ for $r=2$ and $j=1,2$ otherwise. These factors give [at least $q^r$](Supplement/Recognition/FrameCounts.lean) since $n\ge9$ and $2r\le n$. The first restricted orbit misses zero, so the comparison with the point index is strict even for $n=10$, $r=5$.
3. Double transitivity separates the linear case. Its [point count](Supplement/Recognition/LinearCount.lean) determines both parameters. In a polar action, [common perpendiculars](Supplement/Recognition/Incidence.lean) determine which orbit consists of perpendicular pairs. [Section sizes](Supplement/Recognition/Width.lean) and the [number of nonperpendicular points](Supplement/Recognition/Opposite.lean) then determine the field order and dimension. A [clique span](Supplement/Recognition/Cliques.lean) is totally singular for the quadratic refinement, which distinguishes the two even orthogonal signs.

### Realizing the prescribed automorphism

[Realization.generators](Supplement/Realization/Conclusion.lean) proves the [matrix generator criterion](Supplement/AutomorphismGenerators.lean) in every listed row of dimension at least 9. It works for the derived group modulo its center without a simplicity assumption. The resulting [projective law](Supplement/Realization/Conclusion.lean) has exactly the type of the [frozen statement](lean/Quasigroup/JointNaturalActions.lean) in three independent universes.

An automorphism transports the minimum-index action. In the [linear case](Supplement/Realization/LinearCase.lean) a point may go to a hyperplane. The proof factors off a [linear inverse transpose](Supplement/Realization/InverseTranspose.lean) in that case. On a projective line, fixing the lift of one endpoint and the direction of a sum determines the other lift. [Triangles](Supplement/Realization/Triangle.lean) and [common neighbours](Supplement/Realization/Consistency.lean) make these choices consistent, and [one field automorphism](Supplement/Realization/Twist.lean) works on all directions. In dimensions three and four a fresh direction outside four given vectors need not exist. When their span has dimension at least three the ordinary case uses independent triples directly. At the boundary $n=4$, graphs of maps from a plane to a complement give $q^4$ translates, strictly more than the number of points since the latter omit the zero vector.

From dimension 5 the [coordinate theorem](Supplement/AffinePolar/Coordinates.lean) applies to a bijection of singular points intertwining the two actions over the same field. [Perpendicularity follows](Supplement/Recognition/Incidence.lean) from the action. If the two orbits on distinct pairs were exchanged, three collinear points on a totally singular line would map to pairwise opposite points. A [second common opposite](Supplement/Recognition/Tangent.lean) perpendicular to the third image contradicts closure of the line. Over the binary field the ambient dimension is even. In that case the common perpendicular of all three images has dimension at least three and contains a nonzero singular vector.

* Choose opposite points $u,v$ and write a normalized point off the tangent hyperplane as $z+v+a u$. The values of $a$ need not be unique. On a boundary line, [translations](Supplement/AffinePolar/Translations.lean) give all shifts $r+t u\mapsto r+(t+c)u$. To obtain the necessary [short roots](Supplement/Recognition/DerivedRoot.lean) as commutators, take two vectors with nonzero pairing in the common perpendicular. Neither has to be singular. This is why dimension 5 suffices.
* Testing against the boundary gives a [well-defined additive bijection](Supplement/AffinePolar/Graph.lean) on the residual spaces. An additive map fixing each singular direction and preserving its perpendicular is [scalar](Supplement/AffinePolar/Scalars.lean) already in dimension 3. Apply this to conjugated scalar multiplications and then to the adjoint of the transported pairing. The resulting field map and multiplier recover the [last coefficient](Supplement/AffinePolar/Intercept.lean) on both charts.
* The [perpendicular hyperplane](Supplement/Recognition/PerpSpan.lean) of any vector is spanned by its singular vectors. This gives mixed incidences with arbitrary vectors. In the marked case the [quadratic discrepancy](Supplement/AffinePolar/Refinement.lean) is additive and vanishes on the singular cone. Thus the semilinear map normalizes the full isometry group and its derived group. The [ratio of representatives](Supplement/AffinePolar/Action.lean) is scalar, without assuming perfection.

### Lifting a prescribed isomorphism

[ExactLift.natural](Supplement/ExactLift/Conclusion.lean) is a consequence of the projective law for the same two large natural actions. For each prescribed central-quotient isomorphism $\alpha$ it supplies a **unique group isomorphism** lifting $\alpha$. The natural actions intertwine exactly along this lift, after dualizing the first if necessary. Neither the intertwiner nor the choice of duality is asserted to be unique.

The [additive centralizer](Supplement/ExactLift/Lines.lean) is scalar directly in the target matrix field. A stabilizer of a nonzero vector $x$ fixes only vectors in the line $Kx$. Thus an additive operator commuting with the action preserves every line. To see why additivity suffices, take $y$ outside $Kx$. Comparing the $y$-coefficients of $F(y+ax)=F(y)+F(ax)$ shows that the scalar on $y+ax$ is the scalar on $y$. Subtraction then gives the same scalar on $ax$ for every $a$. This argument needs dimension at least two.

In the [full fibre product](Supplement/ExactLift/Fibre.lean) the two actions agree on the derived subgroup by the [discrepancy calculation](lean/Quasigroup/TwinProjectiveCore.lean). Perfection makes both projections surjective, and [faithfulness](lean/Quasigroup/TwinCoreAction.lean) makes them injective, including in the dual case. Every lift must agree on this subgroup, proving uniqueness. The construction is a statement of existence and uniqueness. It does not ask the search algorithm to find a lift.

### Bounding the index after the family comparison

Suppose that $P$ acts primitively and irreducibly on a prime-field space $V$ of size $m$, with $|P|>m^{40}$. Under the residual [automorphism test](Supplement/Threshold/Primitive.lean), the **same** normal quasisimple subgroup $R$ has a recognized constituent, $|C_P(R)|\le m$ and $[P:R]\le m^2$. The original search retains the weaker fifth power in its input.

Let $U$ be a [simple summand](Supplement/Normalizer/Restriction.lean) on restriction to $R$, let $u=|U|$ and write $D$ for its endomorphism field. Every conjugation induced by $P$ has an additive implementer on $U$. A shared implementer implies a shared coset of $C_P(R)$. We need no compatible choices. The family comparison gives two possibilities.

* **Permutation quotient.** A [single cyclic vector](Supplement/Augmentation.lean) suffices on every equivariant quotient of the sum-zero module on at least two letters, over any field, provided every even permutation lifts. For an odd number of letters take a full cycle and an adjacent difference. Its translates span by telescoping. For an even number take a cycle on all but one letter and subtract the fixed coordinate vector from a moving one. For two letters the identity and the unique pair of letters suffice. This argument imposes no condition on the kernel of the quotient. A [linear implementer](Supplement/Normalizer/DeletedCycle.lean) is determined by the conjugate of the chosen lift and the image of the cyclic vector, giving at most $u|R|$ possibilities.
* **Natural representation.** [Scalar descent](Supplement/Normalizer/Descent.lean) makes the transported implementers linear over the matrix field $K$. For the special linear group use the determinant. For form groups [one covector](Supplement/Normalizer/FormLabel.lean) determines the invariant pairing and any invariant quadratic refinement. Modulo the derived group the small generators can all be represented on [two fixed hyperbolic planes](Supplement/Normalizer/TwoPlanes.lean). Counting on those four coordinates gives [index at most $|K|^{16}$](Supplement/Normalizer/Abelianization.lean). There are at most $u|K|^{16}|R|$ linear implementers.

[Separating the field automorphism](Supplement/Normalizer/Implementers.lean) costs at most $|D|$. In the natural case both dimensions exceed 35, so $|D|^2\le u$ and $|K|^{32}\le u$, whence $|D||K|^{16}\le u$. Thus the [additive count](Supplement/Normalizer/Index.lean) is at most $u^2|R|$ in both cases. With one copy the ambient group embeds directly in the set of implementers and $u=m$. With several copies $u^2\le m$, so multiplying by $|C_P(R)|\le m$ again gives $|P|\le m^2|R|$. This proof uses no uniform bound on outer automorphism orders. The [fourth-power argument](Supplement/TableWeight/LinearThreshold.lean) retains the additional factor $\mu(T)$ from such a bound already for $4|P|>m^4$, without identifying the constituent.

## Additional colors

[Inputs.colored](Supplement/Colors/Conclusion.lean) treats any fixed upper bound on the arity of the input color tables. It uses the same four hypotheses and the same operation-count exponent as `Inputs.concrete`. The threshold may depend on the arity bound. [Specification](Supplement/Colors/Specification.lean) gives rejection, a representative, generators of the full source stabilizer and a membership test, all in terms of the original color values.

The two inputs use [joint ranks](Supplement/Colors/Ranks.lean). The search [filters each successful leaf](Supplement/Colors/Search.lean) before taking the union. The proof retains the point-action data of that leaf. For Latin squares the [normalized query](Supplement/Colors/TaggedQuery.lean) pulls the action on tagged points back along the source lift. The target origin changes the target coloring. The [ordinary count](Supplement/Colors/Price.lean) and [tagged count](Supplement/Colors/TaggedPrice.lean) include rejected comparisons, color positions and the final compression.

### Finite color families

For a finite list of $t$ table indices covering the family, give each component a decidable equality test. The [comparison](Supplement/Ranking/Components.lean) inspects the list until a mismatch. The list can be empty or contain repetitions. Fix a common numbering of the two copies of the position set. Each color is assigned its [first occurrence](Supplement/Ranking/First.lean) in this order. The [stored vector](Supplement/Ranking/Joint.lean) gives exactly the two rank maps used in the search.

For $N$ slots across the two copies, [preprocessing](Supplement/Ranking/Vector.lean) costs at most $N^2(t+1)$ slot probes and component tests combined. With at most $3n$ points, $N$ is at most $2(k+1)3^k n^k$. The [bound for all orders](Supplement/Ranking/Price.lean) absorbs this polynomial into a factor depending on $k$ and $t$. The [search and record reader](Supplement/Ranking/Service.lean) each pay once on valid arrays, including when the search tries the entire tagged menu. Neither charges for constructing the slot order or implementing a component test in bits.

## Structural rejection records

[Inputs.certified](Supplement/Trace/Conclusion.lean) also gives a binary record and a reader for each of the searches above. The reader [reconstructs the outer script](Supplement/Trace/Script.lean), checks every branch in order and runs its own [terminal color tests](Supplement/Trace/Colored.lean). For Latin squares the reader [checks the entire menu](Supplement/Trace/Latin.lean). It accepts a stream exactly when the answer is empty and the stream equals the prescribed record. A decoding failure for either array is a [separate outcome](Supplement/Trace/Certificate.lean). Failure of a particular stream gives no conclusion about isomorphism.

A tree with $N$ nodes and $L$ leaves uses [exactly $2N+L-1$ bits](Supplement/Trace/Length.lean). The length bound for the whole menu uses the same exponent as the search count. The reader recomputes the local instructions. The record omits the internal steps of group operations. There is no claim here of a polynomial certificate or of a bound on the bit time to verify a record.

The supplement leaves the frozen library intact. The paper's bit-time analysis, including rank construction, group operations and verification of full computation transcripts, remains outside this development.

## Verification counts

[Inputs.withVerificationCounts](Supplement/Verification/Conclusion.lean) adds a bound of twice the displayed count bound for the [four metered readers](Supplement/Verification/Read.lean). It holds on every binary input, including truncated streams and strings with trailing data. On success the charge equals the specified full charge. The reader inspects each required tag, records the reports of the instructions it reaches, and performs terminal tests where required. [The ledger identity](Supplement/Verification/Ledger.lean) relates these reports to the search count. This theorem begins at mathematical tables. The array checks are added in `Inputs.grids`. The finite-family result also counts the joint rank comparisons. Implementing the abstract group operations in bits remains outside all three bounds.

For $n,h>0$, [IntegerCut](Supplement/Verification/IntegerCut.lean) also proves that the integer $z$ for exponent $1/h$ is characterized by $z^h \le \lfloor\log_2 n\rfloor < (z+1)^h$. The theorem specializes this to $h=10^{12}$.

## Finite groups

[Inputs.groups](Supplement/Cayley/Conclusion.lean) permits arbitrary and independent numberings of the two Cayley tables. [Readback](Supplement/Cayley/Readback.lean) returns a multiplicative equivalence and automorphisms of the original source group. Encoding them again recovers the returned permutation and generator list in the original order. With extra colors the list generates precisely the color-preserving subgroup. The bound counts the underlying table search.

## Checking the Lean proofs

From the root of a clean checkout with Git, elan and Python 3.9 or later run

```sh
python3 verify.py --sources-only
elan toolchain install "$(cat lean-toolchain)"
python3 verify.py --fresh --fetch
```

The first command checks the [frozen](lean/SOURCE.sha256) and [supplement](SUPPLEMENT.sha256) manifests offline. The last command builds and replays the frozen library and supplement. Then run `python3 order/check.py` from the same directory for the [separate search and replay](order/README.md#reproduction). For an incremental build and replay run `python3 verify.py`. The source inventory is checked again after replay. The checker compares the total number of declarations in the audit with the number replayed plus the skipped compiler declarations. Logs are under `.lake/checks/`.

### Replaying one theorem

After building, the [focused checker](checks/FocusedReplay.lean) can replay a theorem using just its project dependencies. For example, from the repository root run

```sh
QISO_FOCUS='Supplement.TableWeight.Interfaces QIso.Supplement.TableWeight.bound' \
  LEAN_PATH="$PWD/.lake/checks" lake env lean -DwarningAsError=true checks/FocusedReplay.lean
```

Use the defining module and the fully qualified theorem name. Set `QISO_SOURCES=1` to list the modules contributing declarations. Other examples include

| Module | Theorem |
| --- | --- |
| `Supplement.TableWeight.Soluble` | `QIso.Supplement.TableWeight.soluble_four` |
| `Supplement.MixedDimension.Conclusion` | `QIso.Supplement.MixedDimension.complete` |
| `Supplement.MixedDimension.Replay` | `QIso.Supplement.Requests.measured` |
| `Supplement.MixedDimension.Receipt` | `QIso.Supplement.DigitRequests.requests` |
| `Supplement.MixedDimension.Order` | `QIso.Supplement.DigitRequests.at_order` |
| `Supplement.ShearRequests.Projection` | `QIso.Supplement.ShearRequests.projection` |
| `Supplement.ShearRequests.Order` | `QIso.Supplement.ShearRequests.at_order` |
| `Supplement.Augmentation` | `QIso.Supplement.Deletion.cyclic_quotient` |
| `Supplement.Threshold.Primitive` | `QIso.Supplement.primitive_with_index` |
| `Supplement.TableWeight.LinearThreshold` | `QIso.Supplement.TableWeight.primitive_index` |
| `Supplement.SectionCost` | `QIso.Supplement.Matrix.Frame.quarter` |
| `Supplement.IndexArithmetic` | `QIso.Supplement.Index.abelian_tensor` |
| `Supplement.TableWeight.Soluble` | `QIso.Supplement.TableWeight.affine_five` |
| `Supplement.QuotientGate.Price` | `QIso.Supplement.QuotientGate.restriction` |
| `Supplement.Threshold.Primitive` | `QIso.Supplement.primitive_of_test` |
| `Supplement.Realization.Conclusion` | `QIso.Supplement.projective_law` |
| `Supplement.Ranking.Conclusion` | `QIso.Supplement.Inputs.finiteColors` |

The checker reads compiled imports as data, follows types and proof terms, includes mutual inductive blocks and rechecks repeated copies of a theorem under fresh names. It checks the axioms of the external dependencies and submits the retained declarations to the [same kernel checker](lean/checks/Replay.lean) in an environment containing no project module. A dependency count describes this proof. It does not measure the minimum number of source files for elaboration or change the theorem's hypotheses.

### Inspecting statements

After building, inspect the assumptions and results of the four-input proof with

```sh
lake env lean --stdin <<'LEAN'
import Supplement
#print QIso.Supplement.Inputs
#print QIso.Supplement.OrderInput
#print QIso.Supplement.BaseInput
#print axioms QIso.Supplement.Inputs.of_bases
#print QIso.Supplement.PairInput
#print axioms QIso.Supplement.ClassicalFrom.generators
#print QIso.Supplement.SchreierInput
#check QIso.Supplement.Amplification.Model.degree
#check QIso.Supplement.Shears.Direction.paired
#check QIso.Supplement.QuadraticLabels.Frame.degree
#check QIso.Supplement.Octagon.Pinned.pair
#check QIso.Supplement.Octagon.Covered.outer
#check QIso.Supplement.Octagon.Covered.test
#check QIso.Supplement.Octagon.Covered.power
#check QIso.Supplement.Octagon.Link.Intervals.long_pair
#check QIso.Supplement.Octagon.Link.Intervals.two_rows
#check QIso.Supplement.IndependentShears.Family.certificate
#check QIso.Supplement.Witt.PreservesLittle.eleven
#check QIso.Supplement.Witt.PreservesLittle.twelve
#check QIso.Supplement.Witt.Eleven.eight
#check QIso.Supplement.Witt.Eleven.pair
#check QIso.Supplement.Witt.Eleven.generate
#check QIso.Supplement.Witt.Eleven.recognized
#check QIso.Supplement.Witt.Eleven.aut_dvd
#check QIso.Supplement.Witt.Twelve.pair
#check QIso.Supplement.Witt.Twelve.two
#check QIso.Supplement.Witt.Twelve.aut_dvd
#check QIso.Supplement.Witt.Twelve.out_dvd
#check QIso.Supplement.Witt.Twelve.component
#check QIso.Supplement.Witt.Preserves.three
#check QIso.Supplement.Witt.Plane.generate
#check QIso.Supplement.Witt.Plane.recognized
#check QIso.Supplement.Witt.Plane.out_dvd
#check QIso.Supplement.Witt.Plane.automorphisms
#check QIso.Supplement.Witt.Plane.component
#check QIso.Supplement.Witt.Preserves.five
#check QIso.Supplement.Witt.Preserves.four
#check QIso.Supplement.Witt.Action.generating
#check QIso.Supplement.Witt.Action.automorphisms
#check QIso.Supplement.Witt.Action.component
#check QIso.Supplement.Witt.Model.pair
#check QIso.Supplement.Witt.Model.outer
#check QIso.Supplement.Witt.Model.test
#check QIso.Supplement.Witt.Model.component
#check QIso.Supplement.Panels.Chambers.Sizes.count
#check QIso.Supplement.Panels.Chambers.Sizes.odd
#check QIso.Supplement.Panels.Chambers.Sizes.even
#check QIso.Supplement.Panels.Chambers.Sizes.twisted
#check QIso.Supplement.QuadraticLabels.Frame.power
#check QIso.Supplement.CentralCoordinates.Array.Moves.certificate
#check QIso.Supplement.SimplyLaced.Planes.model
#check QIso.Supplement.SimplyLaced.Planes.injective
#check QIso.Supplement.SimplyLaced.SimpleMaps.faithful
#check QIso.Supplement.SimplyLaced.model_iff_rankTwo
#check QIso.Supplement.SimplyLaced.model_iff_local
#check QIso.Supplement.SimplyLaced.RankTwo.motion
#check QIso.Supplement.SimplyLaced.LocalData.exists_cartan
#check QIso.Supplement.SimplyLaced.Model.data
#check QIso.Supplement.AltAction.pair
#check QIso.Supplement.AltAction.series
#print QIso.Supplement.LinearOrderInput
#check QIso.Supplement.order_iff_representation
#print QIso.Supplement.RepresentationInput
#check QIso.Supplement.LinearModel.large_linear
#print axioms QIso.Supplement.LinearModel.large_linear
#check QIso.Supplement.PolarModel.large_polar
#print axioms QIso.Supplement.PolarModel.large_polar
#check QIso.Supplement.LargeClassical.representation
#check QIso.Supplement.SL.pair
#check QIso.Supplement.SL.kernel
#check QIso.Supplement.SLImage.order
#check QIso.Supplement.SLImage.solvable
#check QIso.Supplement.ProjectiveLine.direct
#check QIso.Supplement.Index.line_lower
#check QIso.Supplement.Index.Linear.projective_lower
#check QIso.Supplement.Outer.line_series
#check QIso.Supplement.SLImage.pair
#check QIso.Supplement.SLImage.split
#check QIso.Supplement.PolarIndex.medium
#check QIso.Supplement.PolarIndex.direct
#check QIso.Supplement.FullDegree.gain
#check QIso.Supplement.ClassicalFrom.split
#check QIso.Supplement.primitive_of_test
#check QIso.Supplement.LowPolar.low
#check QIso.Supplement.Natural.rank_one_operators
#check QIso.Supplement.RankOneOperators.line
#check QIso.Supplement.RankOneOperators.contains
#check QIso.Supplement.ScalarChart.same_scalars
#check QIso.Supplement.homothetic_descent
#check QIso.Supplement.primitive_of_automorphisms
#check QIso.Supplement.Threshold.height_bound
#check QIso.Supplement.Inputs.of_simple_order
#check QIso.Supplement.Orders.projective_element
#check QIso.Supplement.OrderTest.bound
#check QIso.Supplement.Classical.derived_pair
#check QIso.Supplement.PolarPair.pair
#check QIso.Supplement.LargeClassical.pair
#check QIso.Supplement.Outer.classical_series
#check QIso.Supplement.Recognition.identify
#print axioms QIso.Supplement.recognize_rows
#check QIso.Supplement.Realization.generators
#print QIso.Supplement.SimpleOrders.Residual
#print QIso.Supplement.SimpleOrders.Nonclassical
#check QIso.Supplement.TableWeight.three_quarters
#check QIso.Supplement.TableWeight.retained_axis
#check QIso.Supplement.TableWeight.hidden
#check QIso.Supplement.TableWeight.primitive_cost
#check QIso.Supplement.TableWeight.outer_costs
#check QIso.Supplement.TableWeight.linear_induction
#check QIso.Supplement.TableWeight.transitive
#check QIso.Supplement.TableWeight.product
#check QIso.Supplement.TableWeight.letters
#check QIso.Supplement.TableWeight.mass
#check QIso.Supplement.TableWeight.of_three
#check QIso.Supplement.TableWeight.bare_costs
#check QIso.Supplement.TableWeight.linear_margin
#check QIso.Supplement.TableWeight.full_cut
#check QIso.Supplement.TableWeight.missing_cost
#check QIso.Supplement.Index.generator_log
#check QIso.Supplement.Index.log_large
#check QIso.Supplement.Index.log_small
#check QIso.Supplement.Index.total
#check QIso.Supplement.Index.square_product
#check QIso.Supplement.Matrix.Frame.Projection.abelian_field
#check QIso.Supplement.Matrix.Frame.Projection.width_three
#check QIso.Supplement.Matrix.Frame.Projection.piece_three
#check QIso.Supplement.Restrict.sizes
#check QIso.Supplement.Restrict.faithful
#check QIso.Supplement.TableWeight.block_degree
#check QIso.Supplement.TableWeight.simple_centralizer
#check QIso.Supplement.TableWeight.orbit_degree
#check QIso.Supplement.TableWeight.copy_degree
#check QIso.Supplement.TableWeight.fourth
#check QIso.Supplement.TableWeight.tiny_space
#check QIso.Supplement.Matrix.Frame.fourth
#check QIso.Supplement.TableWeight.elementary_price
#check QIso.Supplement.TableWeight.large_section_cost
#check QIso.Supplement.TableWeight.bound
#check QIso.Supplement.TableWeight.autotopisms
#check QIso.Supplement.TableWeight.latin
#check QIso.Supplement.TableWeight.capped
#check QIso.Supplement.TableWeight.carry
#check QIso.Supplement.StandardSocles.restrict_image
#check QIso.Supplement.StandardSocles.scalar_kernel
#check QIso.Supplement.StandardSocles.derived_quotient
#check QIso.Supplement.StandardSocles.Row.source
#check QIso.Supplement.StandardSocles.least
#check QIso.Supplement.StandardSocles.primitive
#check QIso.Supplement.StandardSocles.Standard.classical
#check QIso.Supplement.StandardSocles.Orders.residual
#check QIso.Supplement.StandardSocles.MinimalBase.power
#check QIso.Supplement.StandardSocles.MinimalBase.orders
#check QIso.Supplement.TableWeight.elementary_section
#check QIso.Supplement.TableWeight.soluble_permutation
#check QIso.Supplement.TableWeight.soluble_four
#check QIso.Supplement.TableWeight.affine_five
#check QIso.Supplement.Matrix.Frame.quarter
#check QIso.Supplement.Index.abelian_tensor
#check QIso.Supplement.MixedDimension.chief_price
#check QIso.Supplement.MixedDimension.schedule
#check QIso.Supplement.MixedDimension.execute
#check QIso.Supplement.MixedDimension.complete
#check QIso.Supplement.MixedDimension.agrees
#check QIso.Supplement.MixedDimension.original_bound
#check QIso.Supplement.Requests.measured
#check QIso.Supplement.LayerRequests.digit
#check QIso.Supplement.DigitRequests.requests
#check QIso.Supplement.DigitRequests.at_order
#check QIso.Supplement.ShearRequests.replay_bound
#check QIso.Supplement.ShearRequests.precise
#check QIso.Supplement.ShearRequests.projection
#check QIso.Supplement.ShearRequests.at_order
#print QIso.Supplement.ShearRequests.Comparison
#print QIso.Supplement.DigitRequests.Outer
#check QIso.Supplement.TableWeight.soluble_five
#check QIso.Supplement.TableWeight.affine_six
#check QIso.Supplement.TableWeight.primitive_index
#check QIso.Supplement.Deletion.cyclic_quotient
#check QIso.Supplement.Deletion.CyclicVector.ext
#check QIso.Supplement.Deletion.Model.linear_count
#check QIso.Supplement.SectionAt.square
#check QIso.Supplement.Matrix.Frame.Projection.centralizer_room
#check QIso.Supplement.Matrix.Frame.Projection.large_simple_at
#check QIso.Supplement.Implementer.field_count
#check QIso.Supplement.Implementer.field_support
#check QIso.Supplement.Isometry.derived_sixteen
#check QIso.Supplement.Implementer.natural_count
#check QIso.Supplement.Implementer.transported_count
#check QIso.Supplement.Implementer.classified_cost
#check QIso.Supplement.Threshold.copy_index
#check QIso.Supplement.primitive_with_index
#check QIso.Supplement.TableWeight.index_square
#check QIso.Supplement.StandardSocles.OutsideOuter.remaining
#check QIso.Supplement.QuotientGate.soluble_image
#check QIso.Supplement.QuotientGate.at_base
#check QIso.Supplement.QuotientGate.transversal
#check QIso.Supplement.QuotientGate.uniform
#check QIso.Supplement.QuotientGate.restriction
#check QIso.Supplement.SimpleOrders.matrix_iff
#check QIso.Supplement.SimpleOrders.of_scalars
#check QIso.Supplement.SimpleOrders.Seven.power
#check QIso.Supplement.SimpleOrders.Seven.nonclassical
#check QIso.Supplement.SimpleOrders.of_one_action
#check QIso.Supplement.SimpleOrders.residual_of_previous
#check QIso.Supplement.SimpleOrders.Nonclassical.residual
#check QIso.Supplement.SimpleOrders.Residual.laws
#check QIso.Supplement.SimpleOrders.Residual.table
#check QIso.Supplement.SimpleOrders.Residual.restriction
#check QIso.Supplement.SimpleOrders.carry
#check QIso.Supplement.JointWeight.orbit_product
#check QIso.Supplement.JointWeight.average
#check QIso.Supplement.JointWeight.productBound
#check QIso.Supplement.JointWeight.product
#check QIso.Supplement.JointWeight.OuterOrder.square
#check QIso.Supplement.JointWeight.OuterOrder.mass
#check QIso.Supplement.JointWeight.facts
#check QIso.Supplement.JointWeight.mass
#check QIso.Supplement.JointWeight.paratopisms
#check QIso.Supplement.JointWeight.carry
#check QIso.Supplement.JointWeight.restriction
#check QIso.Supplement.OrbitLabels.route
#check QIso.Supplement.OrbitLabels.small
#check QIso.Supplement.OrbitLabels.lookup
#check QIso.Supplement.OrbitLabels.scans
#check QIso.Supplement.ExactLift.additive_scalar
#check QIso.Supplement.ExactLift.commutative
#check QIso.Supplement.ExactLift.exact_of_projective
#check QIso.Supplement.ExactLift.unique
#check QIso.Supplement.ExactLift.natural
#check QIso.Supplement.projective_law
#print axioms QIso.Supplement.ShearRequests.at_order
#print axioms QIso.Supplement.projective_law
#check QIso.Supplement.Inputs.finiteColors
#print axioms QIso.Supplement.Inputs.finiteColors
LEAN
```

The combined verifier checks the library revisions, the original search path and the transitive axioms of every declaration. Its [dependency checks](checks/CombinedAxioms.lean) include the following.

* It checks theorem types and traces the four reductions through `Inputs.laws` and `Inputs.finiteColors`. It checks independent proofs for the alternating, classical, Suzuki and small Ree models. In particular it excludes all four inputs from the projective proof and the two twisted rank-one reductions. It excludes the external generation hypothesis from both proofs of the primitive law.
* The request count must follow the original matrix, digit and shear records and keep their order. Its proof cannot use the separately repriced solver. The affine and irreducible soluble bounds are checked without any residual group input.
* Separate checks trace the simple-group order estimate through the local primitive price, the conversion of the section cap and the index bound for the soluble restriction.
* The joint index and constituent proof must use the strict centralizer estimate, the cyclic vector, the support on two planes and the field-automorphism count. It cannot use the separate index bound from the outer order hypothesis. The cyclic-vector proof itself must avoid the deleted-module recognition theorem.
* For the coefficient 12 the checks require the fourth-power descent, the orbit count on the restriction, the two conjugation images and the nonabelian outer estimate. They exclude the stronger outer order hypothesis, the primitive permutation order bound, the natural module laws, the simple group base hypothesis and the earlier weight bounds.
* The checks follow the orbit tables and the joint bound through their own proofs. They also require the original search to retain its pair labels and original hypotheses.
* For `ExactLift.natural` the checks require both projection arguments, the proof that the dual action is faithful and the additive argument on lines. They exclude the four residual inputs and the frozen construction of the commuting field from this corollary. The frozen search itself is unchanged.
* For `ExtendedNatural.descend` the checks follow the common scalar and the two field images. The weaker projection argument is excluded from this path.
* For `Witt.Model` the checks follow all five order calculations, the parity arguments, generation and the gap in faithful transitive degrees for the two largest groups. Generation avoids the recognition of point stabilizers. The bound on the images of a stabilizer in degree twelve is checked independently of the generation theorem and the existence of an element of order eight.
* For `Octagon.Covered` the generation argument must work without intervals. The outer group and automorphism test must avoid the two-row argument. The permutation bound must pass through both choices of rows and the projection proof.
* For `TwoLengths.Presented` the verifier traces the four reductions separately. It excludes the degree estimates and the parameter array from the presentation. The automorphism test uses the long pairs alone. The permutation estimate must reach the short strings, the norm polarization and the characteristic-two conjugations.
* It checks the classification calls, the low-dimensional generating lists and the stabilizer estimates. It traces the six search results, colored searches, metered readers, array entry points and rank construction. For the stored labels it excludes calls to the abstract comparison and reconstruction of the vector.
* The readers must reach the instrumented program without using the final answer and record generators. Metered readers must also avoid computing the full traversal to obtain a charge. These checks inspect static references and stop at theorems when checking the definitions.

The verifier reuses the original kernel checker to replay both libraries over the external imports. To see the mathematical premises of each Lean theorem, inspect its type with `#check`. The `#print axioms` command lists foundational axioms separately.

## Frozen snapshot

**Theorem A.1.** Given the five group-theoretic hypotheses below, the search computes the full isomorphism coset of two uncolored quasigroup tables of the same sufficiently large order. It rejects exactly when no isomorphism exists. The proof also bounds the specified calls, scans and sifts and covers the two tagged Latin square problems.

### Reading the frozen proof

Start with [RebuiltConclusion.lean](lean/Quasigroup/RebuiltConclusion.lean). The definition `Specification` states what is returned and what is counted. The theorem `eventually_checked` chooses a threshold independent of the input tables. Its specialization `concrete` uses $\varepsilon=10^{-12}$ for the [operation count](lean/Quasigroup/RebuiltPrice.lean).

The frozen proof takes the five statements in [`KnownBoard.Laws`](lean/Quasigroup/KnownBoardWindow.lean) as parameters. Appendix A.1 explains how the paper obtains them at $c_*=40$.

| Input to the frozen Lean proof | Source in the paper |
| --- | --- |
| [Primitive permutation bound](lean/Quasigroup/SimpleSize.lean) | Section 8.1 applies [Maróti, Theorem 1.1](https://doi.org/10.1016/S0021-8693%2802%2900646-4). |
| [Two-generation of finite nonabelian simple groups](lean/Quasigroup/SocleAut.lean) | [Burness, Guralnick and Harper, Theorem 1](https://annals.math.princeton.edu/2021/193-2/p05) applies because every proper quotient is cyclic. |
| [Solvability of outer automorphism groups](lean/Quasigroup/OuterAction.lean) | [Hua and Feng, Proposition 2.3](https://doi.org/10.1017/S0013091509000625). |
| [Primitive linear law](lean/Quasigroup/JointPrimitiveLaw.lean) | Proposition 9.3, proved in Appendix B.2. The search uses the weaker index bound specified in Appendix A.1. |
| [Projective law](lean/Quasigroup/JointNaturalActions.lean) | Proposition 9.4, proved in Appendix B.3. |

The [current proof](order/README.md) changes the labels used at a nonabelian layer. It recovers the search guarantees from the single order bound and extends them to [colors](#additional-colors) and [structural rejection records](#structural-rejection-records). The proofs allow the searches to choose different representatives. The paper supplies the bit-time analysis of the algorithm and its full computation transcripts.

### Reproducing the frozen snapshot

For an offline check of the proof inputs and imports, run the following from the repository root with Python 3.9 or later.

```sh
python3 lean/verify.py --sources-only
```

For a fresh build and kernel replay, use Git and elan in a clean checkout.

```sh
cd lean
elan toolchain install "$(cat lean-toolchain)"
python3 verify.py --fresh --fetch
```

The [reproduction guide](lean/README.md) explains the pinned dependencies, the separate checks and the trust boundary. Lean 4.24.0 replays 59,564 logical declarations from 4,754 modules over the imported libraries. The expected final kernel line is `KERNEL PASS 59564 declarations`.

The [proof input manifest](lean/SOURCE.sha256) has SHA-256 digest `ecd901d72fde1fd1d8b4842ebd6d9bfa2c07a369ef0fd882ee2d91fd86e01142`. The files under `lean/` match the separately distributed archive `qiso-lean-ecd901d72fde1fd1.zip`.
