# Lean verification of the search from one order bound

The paper proves Theorem 1.1 unconditionally. This directory checks the search specification and the operation counts using a [consequence of two published group-theoretic results](#the-link-to-published-group-theory). The [paper and Lean overview](../README.md#what-lean-verifies) distinguishes these counts from the bit-time analysis.

Let $T$ be a finite nonabelian simple group and $\mu(T)$ the least index of a proper subgroup. In [`OrderBounds.from_nonclassical`](Conclusion.lean) the only external group-theoretic assumption is

$$
|\operatorname{Aut}(T)|\le\mu(T)^{16}
\quad\text{if }T\text{ is neither alternating nor a classical projective model.}
$$

[`OrderBounds.finiteColors`](Conclusion.lean) uses the same inequality on a smaller class. Both statements apply to every positive table order, with the [same structural bounds](../README.md#operation-counts) as the four-input proof. Lean proves the existence of a cutoff. Its computation and the cost of implementing the operations in bits lie outside the formal statement.

## Why the numerical input suffices

* **Primitive linear groups.** For the residual groups use the identity in the [order test](../Supplement/SimpleOrders/Bound.lean). The height is at least $\mu(T)$ and $16\le40$. For explicit presentations and the remaining supported groups use the separate internal reductions. The [projective law](../Supplement/Realization/Conclusion.lean) is independent of the order assumption.
* **Primitive permutations.** Only a [linear price](../Supplement/SimpleOrders/Permutation.lean) and a [square bound for individual factors](../Supplement/SimpleOrders/Components.lean) are needed. For an almost simple component $\operatorname{Inn}(T)\le J\le\operatorname{Aut}(T)$, suppose $B\le J$ misses part of the inner group. Its core is trivial. Restricting the action on $J/B$ to $T$ gives $\mu(T)\le d=[J:B]$. Thus a residual component costs at most $16\log_2 d$. With $r$ components of degree $d$ and total degree $m\ge25$, the product case has $d^r\le m$ and $d\ge5$. The [whole charge](../Supplement/SimpleOrders/Price.lean) is at most
  $$
  r(r-1)/2+16\log_2 m\le m/2+16m/5\le4(m-1).
  $$
  Here $r^2\le m$ and $5\log_2 m\le m$. The small degrees, regular, diagonal and alternating cases keep their own arguments. On the simple group itself the [minimum-degree action](../Supplement/Bases/Minimum.lean) gives $\log_2|T|\le25w(T)^2$. This controls the conversion of the [section cap](../Supplement/SimpleOrders/Conversion.lean) with multiplicities.
* **Simple layers.** At position $i$, mark the orbit of the batch point under the product of the other factors. Only lifts with a common base are compared. [The orbit test](../Supplement/OrbitLabels/Detection.lean) detects exactly the missing coordinate. The [route](../Supplement/OrbitLabels/Route.lean) uses these labels in the actual search. It does not require a generating pair for an unknown factor.
* **The soluble restriction.** For the normal subgroup $N$, set $x=\Xi(N)$. The [index estimate](../Supplement/SimpleOrders/Automorphisms.lean) becomes $x(16+\log_2(2+x))$. If $z\ge16$, $z^{15}\le y$, $\log_2 y\le z$ and $0\le x\le z^4 y\sqrt y$, then $x\le y^2$. The parenthesis is at most $18+2z\le4z$. Since $4z^7\le\sqrt y$, the same allowance $y^2/z^2$ suffices.
* **Weight of a table group.** Write $c_1=\max(c_*,6)+4$. The [joint charge](../Supplement/SimpleOrders/Weight.lean) for one factor is $w(T)+\Xi(\operatorname{Out}(T))+4$. Where the outer group is proved soluble, the previous replacement bound $w(T)\le4\Lambda(D)$ suffices because $w(T)\ge1$. In the other case $T$ is nonalternating, $w(T)=\log_2\mu(T)\ge2$ and $\Xi(\operatorname{Out}(T))\le16w(T)$. Keep $T$ itself. The charge is at most $20\Lambda(D)$ in either case. The [orbit argument](../Supplement/JointWeight/Product.lean) gives a coefficient $40c_1=1760$ at $c_*=40$. This fits the [existing allowance](../Supplement/SimpleOrders/Kernel.lean) of $1840$. Neither the [coefficient of 440](../Supplement/JointWeight/Tables.lean) nor the [coefficient of 12](../Supplement/TableWeight/Interfaces.lean) is needed in this build. Both use extra outer-group control.

The [conversion](../Supplement/SimpleOrders/Conversion.lean) takes a square bound on each simple factor as an input. The [kernel estimate](../Supplement/SimpleOrders/Kernel.lean) combines this with primitive permutation and linear estimates and a choice of subgroups in the simple factors. Neither imports the residual classification argument. The [weight proof](../Supplement/SimpleOrders/Weight.lean) combines the residual estimates for the [search](Search.lean). The primitive linear step uses the [joint index and constituent theorem](../Supplement/Threshold/Primitive.lean) on a single subgroup and relaxes the square to the fifth power required by the existing search.

## The precise residual class

The predicate [`SimpleOrders.Residual`](../Supplement/SimpleOrders/Bound.lean) excludes alternating groups and [`ExplicitModel`](../Supplement/Residual.lean). It also excludes `Supported`, a conjunction of two requirements.

1. [`Fusion.Power`](../Supplement/Fusion/Power.lean) at $|\operatorname{Aut}(T)|$ supplies both local order estimates.
2. Either [`JointWeight.Direct`](../Supplement/JointWeight/Criteria.lean) holds or $|\operatorname{Out}(T)|\le\mu(T)$.

This second clause is part of an exclusion. For a group with neither certificate the numerical inequality is required. No separate universal bound on the outer groups is assumed by `finiteColors`. [`Nonclassical.residual`](../Supplement/SimpleOrders/Bound.lean) drops all presentation-specific exclusions except the classical models. The comparison with the previous base and outer-order inputs is [`residual_of_previous`](../Supplement/SimpleOrders/Previous.lean).

## The link to published group theory

The two external inputs are the base bound for the actions below and the order bound for the outer automorphism group. Lean takes the required special cases as [`MinimalBase` and `OutsideOuter`](../Supplement/StandardSocles/Inputs.lean). Their proofs in the literature are outside this repository.

1. Take $B<T$ of least index. One can take $B$ maximal. Its core is trivial by simplicity. Thus the action of $T$ itself on $T/B$ is faithful and primitive, and $T$ is almost simple with socle $T$. If the socle is neither alternating nor classical, the action is non-standard. [Burness, Liebeck and Shalev, Corollary 1](https://www.ma.imperial.ac.uk/~mwl/basefinal.pdf#page=2) gives a base of size at most seven. See [Proc. London Math. Soc. 98 (2009), 116–162](https://doi.org/10.1112/plms/pdn024). The equality case is included. For the standard-action convention, including the orthogonal stabilizer in even-characteristic symplectic type, see also [Burness, §1](https://seis.bristol.ac.uk/~tb13602/docs/basesix_3.pdf#page=1). The socle restriction excludes that case as well.
2. A group element is determined by the images of a base. Hence $|T|\le\mu(T)^7$. By [Jaikin-Zapirain and Pyber, Lemma 2.6](https://annals.math.princeton.edu/wp-content/uploads/annals-v173-n2-p04-p.pdf#page=6), $|\operatorname{Out}(T)|\le l(T)$ for every finite nonabelian simple $T$. Their $l(T)$ is the least degree of a faithful transitive action, equal here to $\mu(T)$ by the core argument.
3. Since $T$ is centerless, $|\operatorname{Aut}(T)|=|T||\operatorname{Out}(T)|\le\mu(T)^8$. [`Seven.power`](../Supplement/SimpleOrders/Previous.lean) needs no extension of the action from $T$ to $\operatorname{Aut}(T)$. It does not assume that automorphisms preserve the class of $B$.

In Lean, [`MinimalBase.power`](../Supplement/StandardSocles/Inputs.lean) gives exponent eight from those two inputs. `MinimalBase.orders` weakens it to sixteen and `Orders.residual` restricts the groups to those needed by the search. [`OrderBounds.from_actions`](Conclusion.lean) composes these implications with `OrderBounds.finiteColors`. The following checks connect the action conventions to the definitions in the code.

* [Minimum degree](../Supplement/StandardSocles/Minimum.lean) is defined by finite nonempty faithful transitive actions. Lean proves that its least value is $\mu(T)$ and that any such action at minimum degree is primitive. The proof of the order inequality first gives exponent eight.
* The [classical rows](../Supplement/StandardSocles/Families.lean) use the families displayed in [Burness, §2.4, Table 2.1](https://seis.bristol.ac.uk/~tb13602/docs/burness_proceedings_4.pdf#page=13), in [*Simple groups, fixed point ratios and applications*](https://doi.org/10.4171/185-1/6). We allow additional presentations and impose simplicity and noncommutativity on the target. We do not infer simplicity from a dimension or a field size.
* A [projective image](../Supplement/StandardSocles/Points.lean) is the permutation image on lines. Its kernel consists of scalar transformations in the acting group. For linear and unitary groups take the determinant-one subgroup first. In the symplectic row the prime on $\mathrm{PSp}$ is allowed **after** taking the projective image. For $H'\le S\le H$, restriction to $H'$ [preserves a central surjection](../Supplement/StandardSocles/Interval.lean) onto a nonabelian simple group. We do not identify $S$ with $H'$.
* For an orthogonal group use the derived subgroup of the full isometry group of the quadratic form, or its projective image. This is the convention of [Hiss, Husen and Magaard, §2.1.1](https://arxiv.org/pdf/1211.6350#page=14), [Memoirs of the AMS 234 (2015), no. 1104](https://doi.org/10.1090/memo/1104). In odd dimension in characteristic two the [isomorphism of full groups](../Supplement/OddLift.lean) induces an isomorphism of the derived groups and then of their [central quotients](../Supplement/SimpleOrders/Models.lean). This is not an isomorphism of the two natural modules.

These arguments verify that each listed presentation gives the matrix exclusion used by the search. The published base and outer order results, including the scope of their classifications, remain external. The search assumes no catalogue of parameter coincidences or extension of an action to all automorphisms.

## The two digit counts on one comparison

[OrderBounds.position](Conclusion.lean) uses the same residual order bound at $c=40$. It supplies the representation laws and the primitive permutation price. The remaining hypotheses concern the comparison data, scale, bases, volumes and admissible size range. The theorem takes no primitive permutation trichotomy as an extra input.

The [statement](../Supplement/ShearRequests/Order.lean) chooses one instance. It bounds the outer record for every terminal input and the combined record for the prescribed internal recovery. In that second case, the [projection](../Supplement/ShearRequests/Projection.lean) takes the outer rows from the combined run in order. It identifies each numerical total with the sum of its two parts and assigns the terminal charge to the outer part. These are [local counts](../README.md#matrix-requests-in-a-position-comparison) on the existing program. They do not replace the global operation bound.

## Reproduction

Follow the [root instructions](../README.md#checking-the-lean-proofs) first. From the repository root run

```sh
python3 order/check.py
```

[The checker](check.py) builds a separate Lake package in `.lake/order/`. The command `python3 order/check.py --prepare` writes the sources, `changes.diff` and `modules.txt` without claiming a proof check. The diff lists all 34 edited modules before import redirection. In the generated copy of the frozen library, 23 modules pass the primitive price to the terminal count and nine change the law fields, weight and restriction bounds, or simple-layer labels. Two supplemental modules pass the same price to the digit estimates. [Search.lean](Search.lean) and [Conclusion.lean](Conclusion.lean) supply the entry points. Shared modules keep their original imports. No generated file replaces a tracked proof.

[Audit.lean](Audit.lean) checks the exact input fields, follows the actual driver and reader definitions, checks proof dependencies and collects the transitive axioms of every imported project declaration. The path checks distinguish references in proofs from references in definitions. [Kernel.lean](Kernel.lean) replays the search closure with the frozen kernel checker, starting from the external imports. The two checks must see the same project modules. Only compiler declarations named with the suffix `._unsafe_rec` may be skipped. This inventory overlaps the root build and must not be added to it.

For a [focused replay](../README.md#replaying-one-theorem) of the action version after both builds, start from the repository root and run

```sh
(
  cd .lake/order
  QISO_FOCUS='OrderRoute.Conclusion QIso.Supplement.OrderBounds.from_actions' \
    LEAN_PATH="$PWD/../checks" lake env lean -DwarningAsError=true ../../checks/FocusedReplay.lean
)
```

Inspect the results in the separate environment with

```sh
cd .lake/order
lake env lean --stdin <<'LEAN'
import OrderRoute
#print QIso.Supplement.Inputs
#print QIso.Supplement.SimpleOrders.Residual
#print QIso.Supplement.SimpleOrders.Nonclassical
#check QIso.Supplement.OrderBounds.search
#check QIso.Supplement.OrderBounds.position
#print QIso.Supplement.ShearRequests.Comparison
#print QIso.Supplement.DigitRequests.Outer
#check QIso.Supplement.OrderBounds.finiteColors
#check QIso.Supplement.OrderBounds.from_nonclassical
#print QIso.Supplement.StandardSocles.MinimalBase
#print QIso.Supplement.StandardSocles.OutsideOuter
#check QIso.Supplement.StandardSocles.MinimalBase.power
#check QIso.Supplement.StandardSocles.MinimalBase.orders
#check QIso.Supplement.StandardSocles.Orders.residual
#check QIso.Supplement.OrderBounds.from_actions
#print axioms QIso.Supplement.OrderBounds.finiteColors
LEAN
```

`#check` displays the mathematical inputs, including `SimpleOrders.Residual` for `OrderBounds.finiteColors`. `#print axioms` lists logical axioms. The group-theoretic inputs are parameters of the theorems.
