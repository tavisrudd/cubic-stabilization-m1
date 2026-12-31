# Cubic stabilization at m = 1

<a href="https://doi.org/10.5281/zenodo.21909943"><img src="https://img.shields.io/badge/DOI-10.5281%2Fzenodo.21909943-blue.svg?cacheSeconds=3600&amp;v=21909943" alt="DOI: 10.5281/zenodo.21909943"></a> · Originally published 2026-08-12 ([10.5281/zenodo.21909944](https://doi.org/10.5281/zenodo.21909944))

**Title:** *One-Stabilization Irrationality and Hodge Conservation for Fano Threefolds.*

## Contents

In this list, **↗** marks a link that leaves the README.

- [Primary paper](#primary-paper) · [**Open the paper (PDF) ↗**](https://tavisrudd.github.io/cubic-stabilization-m1/irrationality_after_one_stabilization.pdf)
- [Reviewer guide ↗](REVIEWER_GUIDE.md)
- [Visual guide](#visual-guide) · [Proof guide (PDF) ↗](https://tavisrudd.github.io/cubic-stabilization-m1/visual_proof/guide.pdf)
- [Two proofs of irrationality after one stabilization of a cubic threefold](#two-proofs-of-irrationality-after-one-stabilization-of-a-cubic-threefold) · [Comparison with **Gong** and **Xu** (PDF) ↗](https://tavisrudd.github.io/cubic-stabilization-m1/visual_proof/comparison/guide.pdf)
- [Where does this fit in the recent literature?](#where-does-this-fit-in-the-recent-literature) · [Literature guide (PDF) ↗](https://tavisrudd.github.io/cubic-stabilization-m1/visual_proof/stabilization/guide.pdf)
- [Further papers and companions](#further-papers-and-companions) · [Applications (PDF) ↗](https://tavisrudd.github.io/cubic-stabilization-m1/visual_proof/afterwards/guide.pdf)
- [Abstract](#abstract)
- [Build and verification](#build-and-verification)
- [Trust boundary](#trust-boundary)
- [Repository contents](#repository-contents)
- [Release history](#release-history)
- [AI assistance](#ai-assistance)
- [Citation and license](#citation-and-license)

## Primary paper

For every smooth complex cubic threefold `X`, the paper proves that
`X x P^1` is irrational.  The proof decomposes the generic even quantum
`D`-module into whole primary blocks. An intrinsic rank-two exponent count vanishes on
every center that can occur in weak factorization in dimension four, doubles
under product with `P^1`, detects the cubic block, and vanishes on projective
space. The cubic proof finishes before the other applications.

The numerical part proves that rationality is unchanged by one stabilization
for all seventeen smooth complex Picard-rank-one Fano families. Five families
are detected by the canonical rank-two residue, including resonant blocks;
four are detected by the full odd dimension on an even-rank-three factor
(`104, 60, 40, 28` in genera `2, 3, 4, 5`).
The other eight families are rational.

The second part proves that birational first stabilizations of members of
the nine detected families have isomorphic rational third Hodge structures.
It retains the full cohomology fiber over a Hodge-fixed parameter base.
This theorem adds no integral or polarized identification. Very-general
cubic/quartic cancellation is a short Torelli consequence; bounded-degree
geometric cubic-partner finiteness is an arithmetic appendix.

The count and the multiset of exact residue discriminants extend additively
to `K0(Var_C)/(L-1)` in an optional appendix. These broader bundle and additive
results use the general theorem of **Iritani** and **Koto**. The main numerical and Hodge
proofs use the specialized P1 argument and an explicit ruled-product potential.

For the rank-two counts, *even* means both an even bulk base and the even
cohomology fiber. The odd-dimension and Hodge refinements keep the full fiber.
*Generic* refers to quantum parameters, not to a general moduli point.

## Visual guide

In 1972 **Clemens** and **Griffiths** proved that a smooth complex cubic threefold is irrational. Why does adding one free variable make the problem so much harder?

The extra variable turns a threefold into a fourfold. Now a birational change of coordinates can involve blowing up a surface. And the cubic itself supplies a surface that carries precisely the Hodge structure we hoped would distinguish it from rational varieties. It is the surface of lines on the cubic.

The way out is to ask *where* that Hodge structure sits in quantum cohomology. [Read the visual guide (PDF)](https://tavisrudd.github.io/cubic-stabilization-m1/visual_proof/guide.pdf).

[![Cover. An obstruction survives passing from X to X × P¹.](visual_proof/pages/page-1.png)](https://tavisrudd.github.io/cubic-stabilization-m1/visual_proof/guide.pdf)

<p>
<a id="proof-thumbnails" name="proof-thumbnails"></a><a name="user-content-proof-thumbnails"></a>
<a href="https://tavisrudd.github.io/cubic-stabilization-m1/visual_proof/guide.pdf#page=2"><img src="visual_proof/pages/page-2.png" width="70" alt="Go to proof plate 1"></a>
<a href="https://tavisrudd.github.io/cubic-stabilization-m1/visual_proof/guide.pdf#page=3"><img src="visual_proof/pages/page-3.png" width="70" alt="Go to proof plate 2"></a>
<a href="https://tavisrudd.github.io/cubic-stabilization-m1/visual_proof/guide.pdf#page=4"><img src="visual_proof/pages/page-4.png" width="70" alt="Go to proof plate 3"></a>
<a href="https://tavisrudd.github.io/cubic-stabilization-m1/visual_proof/guide.pdf#page=5"><img src="visual_proof/pages/page-5.png" width="70" alt="Go to proof plate 4"></a>
<a href="https://tavisrudd.github.io/cubic-stabilization-m1/visual_proof/guide.pdf#page=6"><img src="visual_proof/pages/page-6.png" width="70" alt="Go to proof plate 5"></a>
<a href="https://tavisrudd.github.io/cubic-stabilization-m1/visual_proof/guide.pdf#page=7"><img src="visual_proof/pages/page-7.png" width="70" alt="Go to proof plate 6"></a>
<a href="https://tavisrudd.github.io/cubic-stabilization-m1/visual_proof/guide.pdf#page=8"><img src="visual_proof/pages/page-8.png" width="70" alt="Go to proof plate 7"></a>
<a href="https://tavisrudd.github.io/cubic-stabilization-m1/visual_proof/guide.pdf#page=9"><img src="visual_proof/pages/page-9.png" width="70" alt="Go to proof plate 8"></a>
<a href="https://tavisrudd.github.io/cubic-stabilization-m1/visual_proof/guide.pdf#page=10"><img src="visual_proof/pages/page-10.png" width="70" alt="Go to proof plate 9"></a>
<a href="https://tavisrudd.github.io/cubic-stabilization-m1/visual_proof/guide.pdf#page=11"><img src="visual_proof/pages/page-11.png" width="70" alt="Go to proof plate 10"></a>
<a href="https://tavisrudd.github.io/cubic-stabilization-m1/visual_proof/guide.pdf#page=12"><img src="visual_proof/pages/page-12.png" width="70" alt="Go to proof plate 11"></a>
</p>

<details>
<summary><strong>Show or hide all 11 plates</strong></summary>

<a id="proof-plate-1" name="proof-plate-1"></a><a name="user-content-proof-plate-1"></a>[↑ Thumbnails](#user-content-proof-thumbnails)

[![Plate 1. Rational parametrization and the addition of a free coordinate.](visual_proof/pages/page-2.png)](https://tavisrudd.github.io/cubic-stabilization-m1/visual_proof/guide.pdf#page=2)

<a id="proof-plate-2" name="proof-plate-2"></a><a name="user-content-proof-plate-2"></a>[↑ Thumbnails](#user-content-proof-thumbnails)

[![Plate 2. A blowup replaces a centre by its normal directions.](visual_proof/pages/page-3.png)](https://tavisrudd.github.io/cubic-stabilization-m1/visual_proof/guide.pdf#page=3)

<a id="proof-plate-3" name="proof-plate-3"></a><a name="user-content-proof-plate-3"></a>[↑ Thumbnails](#user-content-proof-thumbnails)

[![Plate 3. Quantum multiplication separates the cubic cohomology into primary blocks.](visual_proof/pages/page-4.png)](https://tavisrudd.github.io/cubic-stabilization-m1/visual_proof/guide.pdf#page=4)

<a id="proof-plate-4" name="proof-plate-4"></a><a name="user-content-proof-plate-4"></a>[↑ Thumbnails](#user-content-proof-thumbnails)

[![Plate 4. A rank-two connection reveals exponent classes in its residue.](visual_proof/pages/page-5.png)](https://tavisrudd.github.io/cubic-stabilization-m1/visual_proof/guide.pdf#page=5)

<a id="proof-plate-5" name="proof-plate-5"></a><a name="user-content-proof-plate-5"></a>[↑ Thumbnails](#user-content-proof-thumbnails)

[![Plate 5. A cross-block correction enters the cubic residue calculation.](visual_proof/pages/page-6.png)](https://tavisrudd.github.io/cubic-stabilization-m1/visual_proof/guide.pdf#page=6)

<a id="proof-plate-6" name="proof-plate-6"></a><a name="user-content-proof-plate-6"></a>[↑ Thumbnails](#user-content-proof-thumbnails)

[![Plate 6. The separated block and residue persist as quantum parameters vary.](visual_proof/pages/page-7.png)](https://tavisrudd.github.io/cubic-stabilization-m1/visual_proof/guide.pdf#page=7)

<a id="proof-plate-7" name="proof-plate-7"></a><a name="user-content-proof-plate-7"></a>[↑ Thumbnails](#user-content-proof-thumbnails)

[![Plate 7. Points and curves do not contribute to the selected count.](visual_proof/pages/page-8.png)](https://tavisrudd.github.io/cubic-stabilization-m1/visual_proof/guide.pdf#page=8)

<a id="proof-plate-8" name="proof-plate-8"></a><a name="user-content-proof-plate-8"></a>[↑ Thumbnails](#user-content-proof-thumbnails)

[![Plate 8. Whole primary blocks rule out contributions from surface centres.](visual_proof/pages/page-9.png)](https://tavisrudd.github.io/cubic-stabilization-m1/visual_proof/guide.pdf#page=9)

<a id="proof-plate-9" name="proof-plate-9"></a><a name="user-content-proof-plate-9"></a>[↑ Thumbnails](#user-content-proof-thumbnails)

[![Plate 9. The count doubles under product with P¹ and vanishes for projective space.](visual_proof/pages/page-10.png)](https://tavisrudd.github.io/cubic-stabilization-m1/visual_proof/guide.pdf#page=10)

<a id="proof-plate-10" name="proof-plate-10"></a><a name="user-content-proof-plate-10"></a>[↑ Thumbnails](#user-content-proof-thumbnails)

[![Plate 10. A second test sees the two exponents that agree modulo one. Two counts settle all seventeen families.](visual_proof/pages/page-11.png)](https://tavisrudd.github.io/cubic-stabilization-m1/visual_proof/guide.pdf#page=11)

<a id="proof-plate-11" name="proof-plate-11"></a><a name="user-content-proof-plate-11"></a>[↑ Thumbnails](#user-content-proof-thumbnails)

[![Plate 11. Cancelling two copies and descending to the rationals recovers the third Hodge structure.](visual_proof/pages/page-12.png)](https://tavisrudd.github.io/cubic-stabilization-m1/visual_proof/guide.pdf#page=12)

</details>

[↑ Back to contents](#contents)

<a id="two-proofs-one-cubic-threefold"></a>

## Two proofs of irrationality after one stabilization of a cubic threefold

Both proofs have to explain why a calculation on a cubic can rule out *every* possible rational parametrization. The link is a theorem of **Iritani** about how quantum cohomology changes under a blowup.

Here is the difficulty. Two distinct curve classes in the centre of a blowup can coincide in the ambient variety. If their parameters are `x` and `y`, replacing both by `q` turns `x − y` into zero. What else might disappear?

The formal proof here keeps the two classes apart with independent parameters. **Gong** and **Xu** take an analytic route. What do they need to check in [**KKPY**, Theorem 4.5](https://arxiv.org/pdf/2508.05105v2#page=45)? Even a convergent change of coordinates can land outside the domain where the comparison is valid.

[Carazolli, Cavenaghi, Katzarkov, Kontsevich and Martins](https://arxiv.org/abs/2610.06669v1) use cyclic factors of the quantum connection to prove first-stabilization irrationality for smooth cubic and smooth ordinary Gushel–Mukai threefolds (§5.3).

[Compare the two proofs in the guide (PDF)](https://tavisrudd.github.io/cubic-stabilization-m1/visual_proof/comparison/guide.pdf). The core formal proof was public on **[25 August 2026](https://github.com/tavisrudd/cubic-stabilization-m1/tree/v0.15.0)** (Theorem 1.1 and §2). The [17 August version](https://github.com/tavisrudd/cubic-stabilization-m1/tree/v0.8.0) introduced the residue discriminant. The [11 September version](https://github.com/tavisrudd/cubic-stabilization-m1/tree/v0.20.0) covered all seventeen families and rational Hodge conservation. **Gong** and **Xu** submitted [their preprint](https://arxiv.org/abs/2609.21642) on 18 September.

[![Cover. The 17 August residue discriminant, the 25 August formal cubic proof, the 11 September Fano classification and the 18 September Gong and Xu submission.](visual_proof/comparison/pages/page-1.png)](https://tavisrudd.github.io/cubic-stabilization-m1/visual_proof/comparison/guide.pdf)

<p>
<a id="comparison-thumbnails" name="comparison-thumbnails"></a><a name="user-content-comparison-thumbnails"></a>
<a href="https://tavisrudd.github.io/cubic-stabilization-m1/visual_proof/comparison/guide.pdf#page=2"><img src="visual_proof/comparison/pages/page-2.png" width="150" alt="Go to comparison plate 1"></a>
<a href="https://tavisrudd.github.io/cubic-stabilization-m1/visual_proof/comparison/guide.pdf#page=3"><img src="visual_proof/comparison/pages/page-3.png" width="150" alt="Go to comparison plate 2"></a>
<a href="https://tavisrudd.github.io/cubic-stabilization-m1/visual_proof/comparison/guide.pdf#page=4"><img src="visual_proof/comparison/pages/page-4.png" width="150" alt="Go to comparison plate 3"></a>
<a href="https://tavisrudd.github.io/cubic-stabilization-m1/visual_proof/comparison/guide.pdf#page=5"><img src="visual_proof/comparison/pages/page-5.png" width="150" alt="Go to comparison plate 4"></a>
<a href="https://tavisrudd.github.io/cubic-stabilization-m1/visual_proof/comparison/guide.pdf#page=6"><img src="visual_proof/comparison/pages/page-6.png" width="150" alt="Go to comparison plate 5"></a>
</p>

<details>
<summary><strong>Show or hide all 5 plates</strong></summary>

<a id="comparison-plate-1" name="comparison-plate-1"></a><a name="user-content-comparison-plate-1"></a>[↑ Thumbnails](#user-content-comparison-thumbnails)

[![Plate 1. The cubic factor and a genus-five curve both have rank twelve, but their residue gaps differ.](visual_proof/comparison/pages/page-2.png)](https://tavisrudd.github.io/cubic-stabilization-m1/visual_proof/comparison/guide.pdf#page=2)

<a id="comparison-plate-2" name="comparison-plate-2"></a><a name="user-content-comparison-plate-2"></a>[↑ Thumbnails](#user-content-comparison-thumbnails)

[![Plate 2. The two definitions examine different data before counting a contribution.](visual_proof/comparison/pages/page-3.png)](https://tavisrudd.github.io/cubic-stabilization-m1/visual_proof/comparison/guide.pdf#page=3)

<a id="comparison-plate-3" name="comparison-plate-3"></a><a name="user-content-comparison-plate-3"></a>[↑ Thumbnails](#user-content-comparison-thumbnails)

[![Plate 3. Independent divisor variables recover two coefficients formally. In the analytic example, grading moves a coordinate from valuation −1 to +1, inside the open unit disc.](visual_proof/comparison/pages/page-4.png)](https://tavisrudd.github.io/cubic-stabilization-m1/visual_proof/comparison/guide.pdf#page=4)

<a id="comparison-plate-4" name="comparison-plate-4"></a><a name="user-content-comparison-plate-4"></a>[↑ Thumbnails](#user-content-comparison-thumbnails)

[![Plate 4. Both blowup formulas add zero for every possible centre in dimension four.](visual_proof/comparison/pages/page-5.png)](https://tavisrudd.github.io/cubic-stabilization-m1/visual_proof/comparison/guide.pdf#page=5)

<a id="comparison-plate-5" name="comparison-plate-5"></a><a name="user-content-comparison-plate-5"></a>[↑ Thumbnails](#user-content-comparison-thumbnails)

[![Plate 5. One extension reaches all seventeen families. The other studies powers and symmetric squares.](visual_proof/comparison/pages/page-6.png)](https://tavisrudd.github.io/cubic-stabilization-m1/visual_proof/comparison/guide.pdf#page=6)

</details>

[↑ Back to contents](#contents)

## Where does this fit in the recent literature?

In August 2026, [**Cai**](https://arxiv.org/abs/2608.01577) gave a symplectic obstruction to rationality for every smooth complex cubic threefold. That same month, [**Tschinkel** and **Zhang**](https://arxiv.org/abs/2608.20029v2) exhibited smooth cubic threefolds that become rational once we add enough free variables. How many variables does it take?

For some cubics, the second variable changes everything. At the other extreme, [**Voisin**](https://arxiv.org/abs/2611.14417v3) proved that a very general complex cubic threefold can be recovered from its stable birational class. No matter how many free variables we allow, the only smooth cubic threefolds that become birational to it are its own isomorphic copies.

The first step is the same for **every** smooth complex cubic threefold. One extra variable always leaves it irrational. The Hodge conservation theorem also gives a way to distinguish cubics that will become birational to each other just one step later.

[Read the literature guide (PDF)](https://tavisrudd.github.io/cubic-stabilization-m1/visual_proof/stabilization/guide.pdf)

[![Cover. Four distinct birational classes after one stabilization become a single rational class after two.](visual_proof/stabilization/pages/page-1.png)](https://tavisrudd.github.io/cubic-stabilization-m1/visual_proof/stabilization/guide.pdf)

<p>
<a id="literature-thumbnails" name="literature-thumbnails"></a><a name="user-content-literature-thumbnails"></a>
<a href="https://tavisrudd.github.io/cubic-stabilization-m1/visual_proof/stabilization/guide.pdf#page=2"><img src="visual_proof/stabilization/pages/page-2.png" width="150" alt="Go to literature plate 1"></a>
<a href="https://tavisrudd.github.io/cubic-stabilization-m1/visual_proof/stabilization/guide.pdf#page=3"><img src="visual_proof/stabilization/pages/page-3.png" width="150" alt="Go to literature plate 2"></a>
<a href="https://tavisrudd.github.io/cubic-stabilization-m1/visual_proof/stabilization/guide.pdf#page=4"><img src="visual_proof/stabilization/pages/page-4.png" width="150" alt="Go to literature plate 3"></a>
<a href="https://tavisrudd.github.io/cubic-stabilization-m1/visual_proof/stabilization/guide.pdf#page=5"><img src="visual_proof/stabilization/pages/page-5.png" width="150" alt="Go to literature plate 4"></a>
<a href="https://tavisrudd.github.io/cubic-stabilization-m1/visual_proof/stabilization/guide.pdf#page=6"><img src="visual_proof/stabilization/pages/page-6.png" width="150" alt="Go to literature plate 5"></a>
</p>

<details>
<summary><strong>Show or hide all 5 plates</strong></summary>

<a id="literature-plate-1" name="literature-plate-1"></a><a name="user-content-literature-plate-1"></a>[↑ Thumbnails](#user-content-literature-thumbnails)

[![Plate 1. Cai’s two cubic exponents lie in different residue classes from the repeated curve exponent under every integer shift.](visual_proof/stabilization/pages/page-2.png)](https://tavisrudd.github.io/cubic-stabilization-m1/visual_proof/stabilization/guide.pdf#page=2)

<a id="literature-plate-2" name="literature-plate-2"></a><a name="user-content-literature-plate-2"></a>[↑ Thumbnails](#user-content-literature-thumbnails)

[![Plate 2. The formal and analytic routes both control surface centres. In the formal proof the exponent count stays at two along blowups and cannot reach zero.](visual_proof/stabilization/pages/page-3.png)](https://tavisrudd.github.io/cubic-stabilization-m1/visual_proof/stabilization/guide.pdf#page=3)

<a id="literature-plate-3" name="literature-plate-3"></a><a name="user-content-literature-plate-3"></a>[↑ Thumbnails](#user-content-literature-thumbnails)

[![Plate 3. The bounds meet at two on the Tschinkel–Zhang examples. In another family, a prime dividing just one parameter separates two first stabilizations.](visual_proof/stabilization/pages/page-4.png)](https://tavisrudd.github.io/cubic-stabilization-m1/visual_proof/stabilization/guide.pdf#page=4)

<a id="literature-plate-4" name="literature-plate-4"></a><a name="user-content-literature-plate-4"></a>[↑ Thumbnails](#user-content-literature-thumbnails)

[![Plate 4. Voisin’s stable comparison and the one-step Hodge theorem both lead to isogenies under different hypotheses. Six period directions leave at least five cubic coefficients free.](visual_proof/stabilization/pages/page-5.png)](https://tavisrudd.github.io/cubic-stabilization-m1/visual_proof/stabilization/guide.pdf#page=5)

<a id="literature-plate-5" name="literature-plate-5"></a><a name="user-content-literature-plate-5"></a>[↑ Thumbnails](#user-content-literature-thumbnails)

[![Plate 5. Different complex multiplication fields separate Klein from both other members. The Fermat cubic and its Fricke partner have isomorphic rational third Hodge structures.](visual_proof/stabilization/pages/page-6.png)](https://tavisrudd.github.io/cubic-stabilization-m1/visual_proof/stabilization/guide.pdf#page=6)

</details>

[↑ Back to contents](#contents)

## Further papers and companions

Take a family of cubics that all become rational after adding two variables. One step earlier, every member is irrational. Are those irrational fourfolds all birational to one another?

In one such family there are **infinitely many birational classes after one step and just one after two**. The key is the second theorem of this paper. If two first stabilizations are birational, the original cubics must have isomorphic rational third Hodge structures. Those structures can vary even within a single stable birational class.

The first three papers below build on the results here. The fourth develops an alternative approach.

- [Two-Variable Rationalization and Sharp Stabilization of Cubic Threefolds](https://github.com/tavisrudd/cubic-stabilization-irrationality) shows that **two variables are exactly enough** for a three-parameter family. Within it, infinitely many cubics have pairwise nonbirational first stabilizations, yet all their second stabilizations are rational. Hodge conservation distinguishes the first stabilizations.
- [Integral Divisor Products on the Nonstandard A₅-Invariant Cubic Pencil](https://tavisrudd.github.io/cubic-stabilization-m1/companions/six-axis-cubic-pencil/six_axis_cubic_pencil.pdf) shows **what zero-cycles can miss**. For every smooth complex member of this separate pencil, X × P¹ is universally CH₀-trivial. The irrationality theorem here still rules out rationality. [Companion sources](companions/six-axis-cubic-pencil/)
- [Theta Reconstruction of Cubic Threefolds and Their Degenerations](https://github.com/tavisrudd/cubic-theta-notes) uses Hodge conservation to **recover the cubic**. For a very general member X of a family satisfying the period criterion in these working notes, the birational class of X × P¹ determines X up to projective isomorphism among all smooth complex cubic threefolds.
- [Framed Formal Monodromy of Cubic Threefolds](https://tavisrudd.github.io/cubic-stabilization-m1/companions/cubic-framed-monodromy/cubic_framed_monodromy.pdf) explores **a second route to irrationality**. Its monodromy counts are unconditional. Turning them into another proof requires the reconstruction-tail and residual divisor-tagging hypotheses. [Companion sources](companions/cubic-framed-monodromy/)

The main proof is independent of all four papers. [Read *Applications of the first-stabilization theorem* (PDF)](https://tavisrudd.github.io/cubic-stabilization-m1/visual_proof/afterwards/guide.pdf).

[![Cover. A smooth cubic in the three-parameter family first becomes rational with two extra coordinates.](visual_proof/afterwards/pages/page-1.png)](https://tavisrudd.github.io/cubic-stabilization-m1/visual_proof/afterwards/guide.pdf)

<p>
<a id="applications-thumbnails" name="applications-thumbnails"></a><a name="user-content-applications-thumbnails"></a>
<a href="https://tavisrudd.github.io/cubic-stabilization-m1/visual_proof/afterwards/guide.pdf#page=2"><img src="visual_proof/afterwards/pages/page-2.png" width="150" alt="Go to applications plate 1"></a>
<a href="https://tavisrudd.github.io/cubic-stabilization-m1/visual_proof/afterwards/guide.pdf#page=3"><img src="visual_proof/afterwards/pages/page-3.png" width="150" alt="Go to applications plate 2"></a>
<a href="https://tavisrudd.github.io/cubic-stabilization-m1/visual_proof/afterwards/guide.pdf#page=4"><img src="visual_proof/afterwards/pages/page-4.png" width="150" alt="Go to applications plate 3"></a>
<a href="https://tavisrudd.github.io/cubic-stabilization-m1/visual_proof/afterwards/guide.pdf#page=5"><img src="visual_proof/afterwards/pages/page-5.png" width="150" alt="Go to applications plate 4"></a>
<a href="https://tavisrudd.github.io/cubic-stabilization-m1/visual_proof/afterwards/guide.pdf#page=6"><img src="visual_proof/afterwards/pages/page-6.png" width="150" alt="Go to applications plate 5"></a>
</p>

<details>
<summary><strong>Show or hide all 5 plates</strong></summary>

<a id="applications-plate-1" name="applications-plate-1"></a><a name="user-content-applications-plate-1"></a>[↑ Thumbnails](#user-content-applications-thumbnails)

[![Plate 1. Irrationality after one stabilization and a two-variable rationalization give exact level two for smooth members of this family over characteristic-zero fields.](visual_proof/afterwards/pages/page-2.png)](https://tavisrudd.github.io/cubic-stabilization-m1/visual_proof/afterwards/guide.pdf#page=2)

<a id="applications-plate-2" name="applications-plate-2"></a><a name="user-content-applications-plate-2"></a>[↑ Thumbnails](#user-content-applications-thumbnails)

[![Plate 2. Projection from the cubic gives a generic fibre birational to a quartic del Pezzo surface. A rational rank-two torus in the Cox construction yields the two-variable rationalization.](visual_proof/afterwards/pages/page-3.png)](https://tavisrudd.github.io/cubic-stabilization-m1/visual_proof/afterwards/guide.pdf#page=3)

<a id="applications-plate-3" name="applications-plate-3"></a><a name="user-content-applications-plate-3"></a>[↑ Thumbnails](#user-content-applications-thumbnails)

[![Plate 3. At the prime five, the parameters five and seven have potential toric ranks one and zero. Rational Hodge conservation turns that mismatch into nonbirationality after one stabilization.](visual_proof/afterwards/pages/page-4.png)](https://tavisrudd.github.io/cubic-stabilization-m1/visual_proof/afterwards/guide.pdf#page=4)

<a id="applications-plate-4" name="applications-plate-4"></a><a name="user-content-applications-plate-4"></a>[↑ Thumbnails](#user-content-applications-thumbnails)

[![Plate 4. In the separate nonstandard A₅-invariant pencil, the six-axis construction gives universal triviality of zero cycles while the first paper gives irrationality after one stabilization.](visual_proof/afterwards/pages/page-5.png)](https://tavisrudd.github.io/cubic-stabilization-m1/visual_proof/afterwards/guide.pdf#page=5)

<a id="applications-plate-5" name="applications-plate-5"></a><a name="user-content-applications-plate-5"></a>[↑ Thumbnails](#user-content-applications-thumbnails)

[![Plate 5. For a very general member of a family satisfying the restricted period criterion, birational first stabilizations give isomorphic rational third cohomology and isogenous intermediate Jacobians. The isogeny recovers the source up to projective isomorphism.](visual_proof/afterwards/pages/page-6.png)](https://tavisrudd.github.io/cubic-stabilization-m1/visual_proof/afterwards/guide.pdf#page=6)

</details>

[↑ Back to contents](#contents)

## Abstract

We prove that X × P¹ is irrational for every smooth complex cubic threefold X. More generally, for every smooth complex Fano threefold of Picard rank one, X × P¹ is rational if and only if X is rational. The proof constructs numerical birational invariants of fourfolds from selected generalized eigenspaces of quantum multiplication. The key step is to show that points, curves, and surfaces contribute zero to these invariants in the quantum blowup formula. Weak factorization then gives birational invariance, and quantum product calculations determine the invariants after product with P¹. For the nine irrational families, a refinement retaining Hodge structures shows that birationality of X × P¹ and Y × P¹ forces an isomorphism of their rational third cohomology as Hodge structures. The numerical irrationality proofs are independent of this refinement.

## Build and verification

Run `make check` in each manuscript directory:

```text
make check
make -C companions/six-axis-cubic-pencil check
make -C companions/cubic-framed-monodromy check
```

The root check validates the shared manuscript-to-Lean claim inventory,
replays the finite Fano matrix checks and the reconstruction criterion
(including modular regression checks),
builds the primary PDF in the pinned environment, and rejects manuscript
warnings.  It does not build Lean or replay a captured axiom audit;
[`lean/README.md`](lean/README.md) documents the separate artifact and checker
semantics.

## Trust boundary

The primary theorem is unconditional in the mathematical sense: the remaining
dependencies are cited geometric theorems, not conjectural reconstruction
hypotheses.  The framed companion labels every result that depends on its two
residual hypotheses.  Computational evidence and exact replay commands are
registered in [`verification/evidence.json`](verification/evidence.json).

The Lean 4 companion in [`lean/`](lean/), built against Mathlib, is a partial
reviewer artifact covering all three manuscripts in this repository.  Its
rejecting inventory
distinguishes proved fragments and conditional deductions from absent claims.
The claim-level trust boundary is recorded in
[`lean/verification/claims.json`](lean/verification/claims.json), with
kernel-reported dependencies checked against
[`lean/verification/expected_axioms.txt`](lean/verification/expected_axioms.txt).
The primary paper has 36 registered statements: 20 absent from Lean,
8 fragments and 8 conditional deductions. Its unconditional mathematical
headline is not an end-to-end Lean theorem. The numerical Lean ledger, manuscript and finite `O3` certificate
all use the full rank-three odd dimension: 104, 60, 40, 28. The semisimple Hodge selector retains the whole odd
object. See [`verification/README.md`](verification/README.md) for these
normalization and geometric-realization boundaries.

## Repository contents

- [`cubic_stabilization_m1.tex`](cubic_stabilization_m1.tex): primary paper.
- [`sections/`](sections/): primary-paper sections.
- [`companions/`](companions/): the two separate companion manuscripts.
- [`lean/`](lean/): Lean 4 companion built against pinned Mathlib, with its
  reviewer interface.
- [`verification/`](verification/): claim coverage and computational evidence.
- [`.zenodo.json`](.zenodo.json): archival deposit metadata.

## Release history

This paper was released and circulated in August 2026. The [25 August version](https://github.com/tavisrudd/cubic-stabilization-m1/tree/v0.15.0) contains the formal proof of Theorem 1.1. Gong and Xu submitted their independent proof, [*Irrationality of the first stabilization of a complex smooth cubic threefold*](https://arxiv.org/abs/2609.21642v1), on 18 September 2026.

## AI assistance

This project was developed with extensive assistance from OpenAI Codex and
Anthropic Claude. Under the author's direction, the systems assisted with
proof exploration, literature research, exact computation, verification,
and manuscript drafting and revision. The author checked the resulting
arguments, computations, code, and cited sources, reviewed and edited all
AI-assisted material, and assumes responsibility for all content.

## Citation and license

Tavis Rudd, *One-Stabilization Irrationality and Hodge Conservation for Fano Threefolds*, December 2026, DOI [10.5281/zenodo.21909943](https://doi.org/10.5281/zenodo.21909943).

The archival DOI is
[`10.5281/zenodo.21909943`](https://doi.org/10.5281/zenodo.21909943).
The repository is licensed under CC BY 4.0; see [`LICENSE`](LICENSE).
