# Regular real placements of four labelled spatial graphs

Each row specifies a different graph. Every placement counted within a row uses exactly the same squared bar lengths. The right column names the declaration in the `DKRealBounds` namespace.

| Graph | Vertices | Bars | Adjacency code | At least | Theorem |
|---|---:|---:|---:|---:|---|
| G448 | 9 | 21 | 4076665507 | 416 | `G448_at_least_416` |
| G1664 | 10 | 24 | 4894450217603 | 1,440 | `G1664_at_least_1440` |
| H11 | 11 | 27 | 4757741092229149 | 4,544 | `H11_at_least_4544` |
| H12 | 12 | 30 | 9771834600355791331 | 14,848 | `H12_at_least_14848` |

## Reading the claims

[Challenge.lean](DKRealBounds/Challenge.lean) lists both endpoints of every bar and the exact positive rational value of its squared length, interpreted over the real numbers. Vertex indices start at zero. The adjacency code reads the strict upper triangle row by row with the most significant bit first, padding leading zeros to the number of possible pairs.

For each graph the theorem identifies that code and asserts the existence of the stated number of placements in real three-space. All vertices in each placement are distinct. Different representatives cannot be carried to each other by a translation and a rotation preserving labels. Reflected placements may therefore contribute separately. Bar crossings are allowed. The differential of the vector of squared lengths is surjective at each representative. This is the full row rank condition for regularity.

These are lower bounds. They leave open how many additional regular or singular classes exist. There is no constraint on the longest to shortest bar ratio. There is no separate target here for generic minimal rigidity, the sharp G160 count, the gluing theorem, growth rates or any other graph family.

## Proof structure

[Solution.lean](DKRealBounds/Solution.lean) repeats the statements and discharges their proofs through four graph-specific modules. The code identities are computed in Lean. In the geometric argument, a fixed triangular frame removes translations and rotations. Exact integer inequalities certify a contraction inside each candidate box and regularity of its root. The construction certifies 208, 720, 2,272 and 7,424 boxes respectively. Separation, injectivity, the frame and a reflection argument yield two inequivalent classes per box. The fixed squared lengths in each theorem are compared directly with the corresponding formal metric. Candidate centres and matrices are inputs to the proof and undergo the stated checks.

The only allowed axioms are `propext`, `Quot.sound` and `Classical.choice`. The four intentional holes in the independent Challenge are statement placeholders. Solution imports the proof modules and has no dependency on Challenge.

## Sources and scope

The results correspond to rows 2–5 of Theorem 1 of Daniel Kanaan's draft *Regular real embeddings of five minimally rigid graphs in three dimensions*. The public [preceding paper](https://hexagonmath.org/2612.05997v2) gives 384 and 1,280 for the first two graphs. The new witnesses are different. H11 and H12 enter in the draft. The Lean work adapts parts of the [earlier formal companion](https://doi.org/10.5281/zenodo.25529634), with kernel reduction for the finite checks. The [G160 port](https://github.com/cedredany-cyber/spatial-rigidity-v4/tree/f15cc6b196aac7db999d1b243eb830e3f7479855) provided a packaging example. Earlier G1664 constructions by I. Besevic are cited in the metadata for comparison. Priority and novelty remain unverified.

Daniel Kanaan conceived and directed the project, proposed investigations of symmetry, volume, transfer and scale, guided changes of representation, and set the verification requirements. Under his direction OpenAI ChatGPT and Codex developed constructions and proof arguments, carried out numerical searches, wrote and tested Lean code and certificates, and assisted with writing and packaging. Independent scientific review remains outstanding.

## Reproduction and rights

The pinned toolchain is Lean 4.36.0 with the matching Mathlib release. From this branch, use `lake build DKRealBounds` and the official sandboxed Comparator with `comparator-four-bounds.json`. Palomar additionally requires independent kernel replay. Local build success alone cannot establish acceptance.

The [comparison configuration](comparator-four-bounds.json) covers precisely the four lower bounds above. The G160 formalization has its own [pinned version](https://github.com/cedredany-cyber/spatial-rigidity-v4/tree/f15cc6b196aac7db999d1b243eb830e3f7479855).

Local Lean checks covered 305,712 strict inequalities on 10,624 boxes. The four targets passed local declaration comparison and axiom checks. This repository makes no claim of registration by Palomar or independent mathematical review.

## License and attribution

Copyright © 2026 Daniel Kanaan. Daniel Kanaan licenses his contributions to this Lean formalization under [CC BY-NC-SA 4.0](LICENSE). Please attribute Daniel Kanaan, cite the revision used, link to the [license](https://creativecommons.org/licenses/by-nc-sa/4.0/), and indicate any changes. The licenses of the paper, earlier releases and third-party dependencies remain unchanged.
