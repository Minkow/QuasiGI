# A search under one order bound

Let $T$ be a finite nonabelian simple group and $\mu(T)$ the least index of a proper subgroup. In [`OrderBounds.from_nonclassical`](Conclusion.lean) the only external group-theoretic assumption is

$$
|\operatorname{Aut}(T)|\le\mu(T)^{16}
\quad\text{if }T\text{ is neither alternating nor a classical projective model.}
$$

[`OrderBounds.finiteColors`](Conclusion.lean) uses the same inequality on a smaller class. Both statements apply to every positive table order, with the [same structural bounds](../README.md#operation-counts) as the original development entry point. The proof does not yield an executable cutoff or a bit-time bound. Neither the inequality nor a classification of all finite simple groups is proved here.

## Why the numerical input suffices

* **Primitive linear groups.** For the residual groups use the identity in the [order test](../Supplement/SimpleOrders/Bound.lean). The height is at least $\mu(T)$ and $16\le40$. For explicit presentations and the remaining supported groups use the separate internal reductions. The [projective law](../Supplement/Realization/Conclusion.lean) is independent of the order assumption.
* **Primitive permutations.** Only a [linear price](../Supplement/SimpleOrders/Permutation.lean) and a [square bound for individual factors](../Supplement/SimpleOrders/Components.lean) are needed. For an almost simple component $\operatorname{Inn}(T)\le J\le\operatorname{Aut}(T)$, suppose $B\le J$ misses part of the inner group. Its core is trivial. Restricting the action on $J/B$ to $T$ gives $\mu(T)\le d=[J:B]$. Thus a residual component costs at most $16\log_2 d$. With $r$ components of degree $d$ and total degree $m\ge25$, the product case has $d^r\le m$ and $d\ge5$. The [whole charge](../Supplement/SimpleOrders/Price.lean) is at most
  $$
  r(r-1)/2+16\log_2 m\le m/2+16m/5\le4(m-1).
  $$
  Here $r^2\le m$ and $5\log_2 m\le m$. The small degrees, regular, diagonal and alternating cases keep their own arguments. On the simple group itself the [minimum-degree action](../Supplement/Bases/Minimum.lean) gives $\log_2|T|\le25w(T)^2$. This controls the conversion of the [section cap](../Supplement/SimpleOrders/Conversion.lean) with multiplicities.
* **Simple layers.** At position $i$, mark the orbit of the batch point under the product of the other factors. Only lifts with a common base are compared. [The orbit test](../Supplement/OrbitLabels/Detection.lean) detects exactly the missing coordinate. The [route](../Supplement/OrbitLabels/Route.lean) uses these labels in the actual search. It does not require a generating pair for an unknown factor.
* **The soluble restriction.** For the normal subgroup $N$, set $x=\Xi(N)$. The [index estimate](../Supplement/SimpleOrders/Automorphisms.lean) becomes $x(16+\log_2(2+x))$. If $z\ge16$, $z^{15}\le y$, $\log_2 y\le z$ and $0\le x\le z^4 y\sqrt y$, then $x\le y^2$. The parenthesis is at most $18+2z\le4z$. Since $4z^7\le\sqrt y$, the same allowance $y^2/z^2$ suffices.
* **Weight of a table group.** Write $c_1=\max(c_*,6)+4$. The [joint charge](../Supplement/SimpleOrders/Weight.lean) for one factor is $w(T)+\Xi(\operatorname{Out}(T))+4$. Where the outer group is proved soluble, the previous replacement bound $w(T)\le4\Lambda(D)$ suffices because $w(T)\ge1$. In the other case $T$ is nonalternating, $w(T)=\log_2\mu(T)\ge2$ and $\Xi(\operatorname{Out}(T))\le16w(T)$. Keep $T$ itself. The charge is at most $20\Lambda(D)$ in either case. The [orbit argument](../Supplement/JointWeight/Product.lean) gives a coefficient $40c_1=1760$ at $c_*=40$. This fits the [existing allowance](../Supplement/SimpleOrders/Kernel.lean) of $1840$. The sharper [coefficient $10c_1=440$](../Supplement/JointWeight/Tables.lean) uses additional outer-group control and is not needed in this build.

## The precise residual class

The predicate [`SimpleOrders.Residual`](../Supplement/SimpleOrders/Bound.lean) excludes alternating groups and [`ExplicitModel`](../Supplement/Residual.lean). It also excludes `Supported`, a conjunction of two requirements.

1. [`Fusion.Power`](../Supplement/Fusion/Power.lean) at $|\operatorname{Aut}(T)|$ supplies both local order estimates.
2. Either [`JointWeight.Direct`](../Supplement/JointWeight/Criteria.lean) holds or $|\operatorname{Out}(T)|\le\mu(T)$.

This second clause is part of an exclusion. For a group with neither certificate the numerical inequality is required. No separate universal bound on the outer groups is assumed by `finiteColors`. [`Nonclassical.residual`](../Supplement/SimpleOrders/Bound.lean) drops all presentation-specific exclusions except the classical models. The comparison with the previous base and outer-order inputs is [`residual_of_previous`](../Supplement/SimpleOrders/Previous.lean).

## The link to published group theory

The following is a sufficient argument on paper. The file [Previous.lean](../Supplement/SimpleOrders/Previous.lean) verifies the implications from explicitly stated hypotheses.

1. Take $B<T$ of least index. One can take $B$ maximal. Its core is trivial by simplicity. Thus the action of $T$ itself on $T/B$ is faithful and primitive, and $T$ is almost simple with socle $T$. If the socle is neither alternating nor classical, the action is non-standard. [Burness, Liebeck and Shalev, Corollary 1](https://www.ma.imperial.ac.uk/~mwl/basefinal.pdf#page=2) gives a base of size at most seven. See [Proc. London Math. Soc. 98 (2009), 116–162](https://doi.org/10.1112/plms/pdn024). The equality case is included. For the standard-action convention, including the orthogonal stabilizer in even-characteristic symplectic type, see also [Burness, §1](https://seis.bristol.ac.uk/~tb13602/docs/basesix_3.pdf#page=1). The socle restriction excludes that case as well.
2. A group element is determined by the images of a base. Hence $|T|\le\mu(T)^7$. By [Jaikin-Zapirain and Pyber, Lemma 2.6](https://annals.math.princeton.edu/wp-content/uploads/annals-v173-n2-p04-p.pdf#page=6), $|\operatorname{Out}(T)|\le l(T)$ for every finite nonabelian simple $T$. Their $l(T)$ is the least degree of a faithful transitive action, equal here to $\mu(T)$ by the core argument.
3. Since $T$ is centerless, $|\operatorname{Aut}(T)|=|T||\operatorname{Out}(T)|\le\mu(T)^8$. [`Seven.power`](../Supplement/SimpleOrders/Previous.lean) needs no extension of the action from $T$ to $\operatorname{Aut}(T)$. It does not assume that automorphisms preserve the class of $B$.

The base hypothesis `Seven` excludes [`MatrixSource`](../Supplement/SimpleOrders/Models.lean), a surjection from the derived group of a full matrix model with central kernel. The lemma `matrix_iff` identifies this condition with `ClassicalFrom 0` for a nonabelian simple target. Centrality forces the kernel to be the whole center, and `of_scalars` handles the usual scalar kernel. In characteristic two the orthogonal model retains its quadratic form. In odd dimension the [lift on the full groups](../Supplement/OddLift.lean) passes to an isomorphism of derived groups and then to their central quotients. It does not identify the natural modules. The external theorems and the assertion that all the classical socles in the published convention admit the indicated presentations are outside the replay.

## Reproduction

Follow the [root instructions](../README.md#checking-the-development-branch) first. From the repository root run

```sh
python3 order/check.py
```

[The checker](check.py) builds a separate Lake package in `.lake/order/`. The command `python3 order/check.py --prepare` writes the sources, `changes.diff` and `modules.txt` without claiming a proof check. The diff lists the substantive substitutions in the frozen modules before import redirection. Of the 32 modules edited in the generated copy, 23 pass the primitive price to the terminal count. The others change the law fields, the weight and restriction bounds, and the simple-layer labels. [Search.lean](Search.lean) and [Conclusion.lean](Conclusion.lean) supply the entry points. Shared modules keep their original imports. No generated file replaces a tracked proof.

[Audit.lean](Audit.lean) checks the exact input fields, follows the actual driver and reader definitions, checks proof dependencies and collects the transitive axioms of every imported project declaration. The path checks distinguish references in proofs from references in definitions. [Kernel.lean](Kernel.lean) replays the search closure with the frozen kernel checker, starting from the external imports. The two checks must see the same project modules. Only compiler declarations named with the suffix `._unsafe_rec` may be skipped. This inventory overlaps the root build and must not be added to it.

Inspect the results in the separate environment with

```sh
cd .lake/order
lake env lean --stdin <<'LEAN'
import OrderRoute
#print QIso.Supplement.Inputs
#print QIso.Supplement.SimpleOrders.Residual
#print QIso.Supplement.SimpleOrders.Nonclassical
#check QIso.Supplement.OrderBounds.search
#check QIso.Supplement.OrderBounds.finiteColors
#check QIso.Supplement.OrderBounds.from_nonclassical
#print axioms QIso.Supplement.OrderBounds.finiteColors
LEAN
```

`#print axioms` lists logical axioms. The open finite-group hypothesis appears in the theorem type.
