# Reconstruction from integral rack rings in Lean 4

An integral rack ring has a preferred basis. Its augmentation ideal contains
none of the basis elements. Can the multiplication of their differences still
determine the rack?

We prove that it does for semi-Latin keis and for certain racks with a group
action. In fact, for either target, the ideal determines **every surjective
homomorphism** into that target.

[**Paper**](Reconstruction.pdf) · [LaTeX source](Reconstruction.tex) · [Proof guide](Proof.md) · [Lean library](QndLean4.lean)

*Reconstruction from integral rack rings and their augmentation ideals*  
Andrei Churakov

## Main results

Let $Y$ and $X$ be nonempty right racks. Write $\mathbb Z[X]$ for the free
abelian group with multiplication $a_x a_y = a_{x*y}$, and $\Delta(X)$ for
the kernel of the augmentation $a_x \mapsto 1$. The rings need not be
associative or unital. Consider linear extension followed by restriction.

$$
\mathrm{Surj}(Y,X)
\longrightarrow \mathrm{Surj}(\mathbb Z[Y],\mathbb Z[X])
\longrightarrow \mathrm{Surj}(\Delta(Y),\Delta(X)).
$$

Here $\mathrm{Surj}$ denotes surjective rack homomorphisms in the first
term and surjective ring homomorphisms in the other two.

**[Theorem A](Reconstruction/SemiLatinKei.lean#L132-L136).**
If $X$ is a [semi-Latin kei](Reconstruction/KeiRecognition.lean#L31-L34), both
arrows are bijections for every $Y$. The same holds for isomorphisms.

A kei is a quandle with involutive right translations. It is semi-Latin if
each left translation is injective. For example, $x*y=2y-x$ on the integers
satisfies these conditions, although each right translation preserves parity
and no left translation is onto.

**[Theorem B](Reconstruction/ConjugacyClasses.lean#L261-L263).**
Suppose $G$ acts on $X$ and there is an injective
[labelling](Reconstruction/ConjugacyClasses.lean#L28-L33) $c$ by nonidentity elements
generating $G$, with $c(gx)=gc(x)g^{-1}$ and $x*y=c(y)x$.
The same conclusions hold under three hypotheses on $G$.

* $G$ has [no nontrivial mixed identities](Reconstruction/TensorSeparation.lean#L52-L54).
* The third derived subgroup $G^{(3)}$ contains an element of infinite order.
* Every cyclic subgroup of $G^{(3)}$ has infinite index in $G^{(3)}$.

**[Corollary 4.5](Reconstruction/ConjugacyClasses.lean#L330-L335).**
Theorem B applies to a generating conjugacy class of a nonidentity element
in such a group. For the convention $x*y=y^{-1}xy$, the label of $y$ is
$y^{-1}$.

Consequently, for each of these targets,

$$
Y\cong X \quad\Longleftrightarrow\quad
\mathbb Z[Y]\cong\mathbb Z[X] \quad\Longleftrightarrow\quad
\Delta(Y)\cong\Delta(X).
$$

## The formalization

The proofs share a [descent lemma](Reconstruction/TranslationDescent.lean#L167-L168).
A surjection of ideals induces endomorphisms of the target ideal.
The main step is to recognize each of them as a right translation.
For keis we use an integral pairing. For Theorem B we recover the
endomorphisms inside the integral group ring.

The [proof guide](Proof.md) follows the paper section by section.
It also records the hypotheses of two independent lemmas about racks
with free kink orbits and relative cohomology. These lemmas are separate
from the proofs of Theorems A and B.

## Build

With [elan](https://github.com/leanprover/elan) installed, run the following
commands from the root of the repository.

```sh
lake exe cache get
lake build
```

The project uses [Lean 4.37.0-rc1](lean-toolchain) and
[Mathlib at `02a839b`](https://github.com/leanprover-community/mathlib4/tree/02a839bc624a28155c9f37ede1e7945c955633f4).
The default build runs the [axiom audit](Check.lean). It checks every
declaration in the fourteen proof modules and rejects any axiom outside
`propext`, `Classical.choice` and `Quot.sound`.

## Definitions and usage

The following names are relative to the namespace `Reconstruction`.

| Object | Lean declaration | Source |
| --- | --- | --- |
| Right rack | `Recognition.RightRack` | [RackRing.lean](Reconstruction/RackRing.lean#L28-L31) |
| Integral rack ring | `Recognition.ZR` | [RackRing.lean](Reconstruction/RackRing.lean#L34) |
| Augmentation ideal | `Recognition.Δ` | [RackRing.lean](Reconstruction/RackRing.lean#L73) |
| Linear extension on isomorphisms | `Recognition.extendIso` | [RackRing.lean](Reconstruction/RackRing.lean#L408-L409) |
| Restriction on isomorphisms | `Recognition.restrictIso` | [RackRing.lean](Reconstruction/RackRing.lean#L411-L413) |
| Conjugacy class | `Action.Conjugates` | [ConjugacyClasses.lean](Reconstruction/ConjugacyClasses.lean#L272-L274) |

For example, the following instance of Theorem A says that every
isomorphism of augmentation ideals lifts to a unique isomorphism of
the integral rack rings.

```lean
import QndLean4

open Reconstruction Reconstruction.Recognition

example {X Y : Type*} [Mul X] [Mul Y] [Kei.SemiLatinKei X] [RightRack Y] :
    Function.Bijective (restrictIso (Y := Y) (X := X)) :=
  (SemiLatin.reconstruction (X := X) (Y := Y)).2.2
```
