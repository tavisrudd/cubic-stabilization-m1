# Cubic stabilization at m = 1

<a href="https://doi.org/10.5281/zenodo.21909943"><img src="https://img.shields.io/badge/DOI-10.5281%2Fzenodo.21909943-blue.svg?cacheSeconds=3600&amp;v=21909943" alt="DOI: 10.5281/zenodo.21909943"></a> · Originally published 2026-08-12 ([10.5281/zenodo.21909944](https://doi.org/10.5281/zenodo.21909944))

## Primary paper

[**Open the paper (PDF) →**](irrationality_after_one_stabilization.pdf) · [Visual companion (PDF)](visual_proof/guide.pdf)

[**Reviewer guide →**](REVIEWER_GUIDE.md)

**Title:** *One-Stabilization Irrationality and Hodge Conservation for Fano Threefolds.*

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
results retain Iritani–Koto's general theorem. The main numerical and Hodge
proofs use the specialized P1 argument and an explicit ruled-product potential.

For the rank-two counts, *even* means both an even bulk base and the even
cohomology fiber. The odd-dimension and Hodge refinements keep the full fiber.
*Generic* refers to quantum parameters, not to a general moduli point.

## Visual companion

The numerical obstruction to rationality after one stabilization of a smooth complex cubic threefold. Read the [print guide](visual_proof/guide.pdf).

[![Cover. An obstruction survives passing from X to X × P¹.](visual_proof/pages/page-1.png)](visual_proof/guide.pdf)

[![Plate 1. Rational parametrization and the addition of a free coordinate.](visual_proof/pages/page-2.png)](visual_proof/guide.pdf)

[![Plate 2. A blowup replaces a centre by its normal directions.](visual_proof/pages/page-3.png)](visual_proof/guide.pdf)

[![Plate 3. Quantum multiplication separates the cubic cohomology into primary blocks.](visual_proof/pages/page-4.png)](visual_proof/guide.pdf)

[![Plate 4. A rank-two connection reveals exponent classes in its residue.](visual_proof/pages/page-5.png)](visual_proof/guide.pdf)

[![Plate 5. A cross-block correction enters the cubic residue calculation.](visual_proof/pages/page-6.png)](visual_proof/guide.pdf)

[![Plate 6. The separated block and residue persist as quantum parameters vary.](visual_proof/pages/page-7.png)](visual_proof/guide.pdf)

[![Plate 7. Points and curves do not contribute to the selected count.](visual_proof/pages/page-8.png)](visual_proof/guide.pdf)

[![Plate 8. Whole primary blocks rule out contributions from surface centres.](visual_proof/pages/page-9.png)](visual_proof/guide.pdf)

[![Plate 9. The count doubles under product with P¹ and vanishes for projective space.](visual_proof/pages/page-10.png)](visual_proof/guide.pdf)

## Abstract

We prove that X × P¹ is irrational for every smooth complex cubic threefold X. More generally, for every smooth complex Fano threefold of Picard rank one, X × P¹ is rational if and only if X is rational. The proof constructs numerical birational invariants of fourfolds from selected generalized eigenspaces of quantum multiplication. The key step is to show that points, curves, and surfaces contribute zero to these invariants in the quantum blowup formula. Weak factorization then gives birational invariance, and quantum product calculations determine the invariants after product with P¹. For the nine irrational families, a refinement retaining Hodge structures shows that birationality of X × P¹ and Y × P¹ forces an isomorphism of their rational third cohomology as Hodge structures. The numerical irrationality proofs are independent of this refinement.

## Companion papers

This paper directory contains two logically separate technical companions:

- [`companions/six-axis-cubic-pencil/`](companions/six-axis-cubic-pencil/):
  *Integral divisor products on the nonstandard A5-invariant cubic pencil*.
  It constructs the primitive minimal class and proves universal
  `CH_0`-triviality over the smooth pencil.
- [`companions/cubic-framed-monodromy/`](companions/cubic-framed-monodromy/):
  *Framed formal monodromy of cubic threefolds*.  Its cubic and product counts
  are unconditional; its operation formulas and birational invariance retain
  the explicitly stated reconstruction and divisor-tagging hypotheses.

The companions are not sections of the primary paper and are not required to
read its proof.

A separate forward companion,
[*Sharpness of Irrationality after One Stabilization for Cubic
Threefolds*](../cubic-stabilization-irrationality/), proves that the bound is
sharp.  It gives two explicit smooth cubic threefolds over `Q` for which
`X x P^1` is irrational but `X x P^2` is rational.  That paper uses the
one-stabilization theorem here as an input; it is not an input to this paper.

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

This paper was released and circulated in August 2026; the version of 25 August 2026 is archived at [10.5281/zenodo.22088961](https://doi.org/10.5281/zenodo.22088961). This predates the independent work of Gong and Xu, *Irrationality of the first stabilization of a complex smooth cubic threefold*, [arXiv:2609.21642](https://arxiv.org/abs/2609.21642), submitted 18 September 2026.

## AI assistance

This project was developed with extensive assistance from OpenAI Codex and
Anthropic Claude. Under the author's direction, the systems assisted with proof
exploration, literature research, symbolic and finite computation, code and
formal-proof development, verification, and manuscript drafting and revision.
The author checked the resulting arguments, computations, code, and cited
sources, reviewed and edited all AI-assisted material, and assumes
responsibility for all content.

## Citation and license

The archival DOI is
[`10.5281/zenodo.21909943`](https://doi.org/10.5281/zenodo.21909943).
The repository is licensed under CC BY 4.0; see [`LICENSE`](LICENSE).
