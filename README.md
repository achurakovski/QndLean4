# QndLean4

Lean 4 proofs on reconstruction from integral quandle and rack rings.

For a nonempty right rack $X$, the ring $\mathbb Z[X]$ has basis $a_x$ and product
$a_x a_y = a_{x*y}$. Its augmentation ideal $\Delta(X)$ is the kernel of the map
sending each $a_x$ to $1$. We allow nonassociative rings without a unit.

## The reconstruction problem

Given a rack map $Y\to X$, extend it linearly and then restrict to the augmentation ideal.
When do these operations give bijections?

$$

\operatorname{Surj}(Y,X)
\longrightarrow \operatorname{Surj}(\mathbb Z[Y],\mathbb Z[X])
\longrightarrow \operatorname{Surj}(\Delta(Y),\Delta(X)).

$$

The first set consists of surjective rack homomorphisms. The other two consist of surjective
ring homomorphisms. Each reconstruction theorem below proves that **both arrows are
bijections**, also when all three sets are restricted to isomorphisms.

### Semi-Latin keis

[`Reconstruction.SemiLatin.reconstruction`](QndInfinite.lean) applies to any nonempty
right rack $Y$ and any semi-Latin kei $X$. Thus $x*x=x$, $(x*y)*y=x$, and for each
$x$ the map $y\mapsto x*y$ is injective. There is no finiteness or connectedness hypothesis.

In particular, for such a target $X$,

$$
Y\cong X \quad\Longleftrightarrow\quad
\mathbb Z[Y]\cong\mathbb Z[X] \quad\Longleftrightarrow\quad
\Delta(Y)\cong\Delta(X).
$$

### Conjugacy classes

[`Reconstruction.Action.Conjugates.reconstruction`](QndAction.lean) takes $X$ to be the
conjugacy class of a nonidentity element $m$ whose conjugates generate $G$, with
$x*y=y^{-1}xy$. The source $Y$ can again be any nonempty right rack. The theorem uses
three explicit group hypotheses.

* $G$ has no nontrivial mixed identities, in the sense of
  [`Separation.NoMixedIdentities`](QndSeparation.lean).
* Every cyclic subgroup of the third derived subgroup $G^{(3)}$ has infinite index in $G^{(3)}$.
* $G^{(3)}$ contains an element of infinite order.

The more general [`Action.reconstruction`](QndAction.lean) uses an injective equivariant
labelling of a rack by nonidentity elements generating the acting group. Each label acts
as the corresponding right translation.

## Guide to the proofs

All declarations below are in the namespace `Reconstruction`.

| Step | File and principal declaration |
| --- | --- |
| Descend right translations through a surjection of ideals | [`Descent.descent`](QndDescent.lean) |
| Recover rack maps from the descended translations | [`Recognition.reconstruct`](QndRecognition.lean) |
| Pass from preservation of basis differences to recognition for arbitrary sources | [`Kei.recognized`](QndKei.lean) |
| Control the change of the integral pairing on nested products | [`Pairing.shift_pairing`](QndPairing.lean) |
| Treat the connected case | [`Integral.connected_reconstruction`](QndIntegral.lean) |
| Treat infinite targets by double shifts and integral inequalities | [`Energy.small`](QndEnergy.lean), [`SemiLatin.difference_hypothesis`](QndInfinite.lean) |
| Relate the third derived subgroup to products of differences | [`Derived.differenceInSpan`](QndDerived.lean) |
| Detect operators by products in two variables | [`Separation.tensorAction_injective`](QndSeparation.lean) |
| Recognize translations in the integral group ring | [`Operators.recognizeOperator`](QndOperators.lean), [`Labelled.reconstruction`](QndLabelled.lean) |

For a general source the descended maps need not be assumed involutive. The proof first
handles surjective endomorphisms of $\Delta(X)$ and then applies that result to the
descended maps. In the connected case the proof uses vanishing of additive functionals.
The separation argument for conjugacy classes uses explicit permutation witnesses.

## Scope of the topological applications

The conjugacy-class theorem gives the algebraic step for applications to prime knots.
Identifying a fundamental quandle with the required class, verifying the group hypotheses
for knot groups or their quotients, and recovering the knot from its quandle remain external
to this formalization.

Two further modules prove algebraic steps for framed racks. Under the free-fibre
hypothesis, [`Fibres.shortExact_of_freeFibres`](QndFibres.lean) identifies the kernel
of summation over fibres with the image of the kink operator minus the identity.
[`Relative.cohomologyEquiv` and `Relative.eq_of_agree_pair`](QndRelative.lean)
give the cohomology calculation and the uniqueness step under explicit exactness
and vanishing hypotheses. The geometric vanishing and the full framed-link
reconstruction statement remain open in this Lean development.

## Build and check

Use Lean 4.37.0-rc1 via elan. The Lake manifest pins Mathlib and its dependencies.
From the repository root, run

```sh
lake exe cache get
lake --wfail build QndLean4
lake env lean -DwarningAsError=true Check.lean
```

[`Check.lean`](Check.lean) prints the three main statements and reports the axioms of
40 declarations. The expected dependencies are subsets of `propext`, `Classical.choice`,
and `Quot.sound`. Import [`QndLean4`](QndLean4.lean) to use the whole library.
