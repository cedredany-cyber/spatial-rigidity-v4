# Regular real embeddings of three minimally rigid graphs in three dimensions

**Daniel Kanaan** — Independent researcher, France  
[ORCID 0009-0006-5641-1345](https://orcid.org/0009-0006-5641-1345)

This guide links the second Hexagon version of the preprint to version 4 of the proof archive.

- **Preprint:** [Hexagon Mathematics — hexagon:2612.05997v2](https://hexagonmath.org/2612.05997v2)
- **Proof companion:** [Zenodo — 10.5281/zenodo.25529634](https://doi.org/10.5281/zenodo.25529634)
- [How to reproduce the certificate checks](REPRODUCIBILITY.md)
- [Citation](CITATION.cff)

## Abstract

How many distinct shapes can a rigid graph have in three dimensions when all its edge lengths are fixed? For the eight-vertex minimally rigid graph G160, Daniel Kanaan proves that the maximum number of regular real embeddings is 160. Three different assignments of squared edge lengths each attain this maximum. The paper also certifies at least 384 regular real embeddings of G448 and at least 1,280 of G1664. Each count uses one length assignment on a labelled graph. Translations and proper rotations are identified, while mirror images count separately. The proof companion provides exact arithmetic checks in Python and formal verification in Lean 4.

**Keywords** — rigidity theory, minimally rigid graphs, real embeddings, spatial graph realizations, distance geometry, bar-and-joint frameworks, computer-assisted proofs, Lean 4.

[Résumé en français](README.fr.md)

## Results in the preprint

| Label | Graph code (paper convention) | Vertices | Regular real embeddings |
|---|---:|---:|---:|
| G160 | 49724126 | 8 | exactly 160 at maximum |
| G448 | 4076665507 | 9 | at least 384 |
| G1664 | 4894450217603 | 10 | at least 1,280 |

The vertices are labelled and the edge lengths are fixed within each witness. Translations and proper rotations are identified; distinct reflected embeddings are counted separately. The three eight-vertex assignments each attain the regular maximum. The lower bounds for the nine- and ten-vertex graphs are not claims of their optimality. Gluing along a tetrahedron gives at least 2 × 640^k regular real classes on 4 + 6k vertices.

## Verification and scope

The preprint supplies the exact squared lengths and 1,072 integer box centres across five witnesses. The companion provides Python arithmetic checks and Lean 4.36.0 / Mathlib v4.36.0 formal statements and checks. Concrete finite certificates use compiled evaluation (native_decide); see the companion documentation and axiom lists. These are computer-assisted checks, not independent human peer review.

## Contributions

Daniel Kanaan conceived and directed the project, proposed changes of geometric representation, symmetry and volume-based approaches, guided generalization and required formal verification. His previous work on Grassmann–Cayley singularity analysis informed the approach ([Kanaan et al., 2009](https://doi.org/10.1109/TRO.2009.2017132)).

ChatGPT contributed substantially to the mathematical constructions, proofs, numerical experiments, literature research, code, formalization and drafting, as described in the manuscript.

## Access and licence

The preprint and the companion archive remain at their respective authoritative records. Consult their displayed licences and terms. The underlying manuscript, source code and proof archive are not redistributed or relicensed by this index. No MIT, GPL, Apache or other open-source licence is granted for those works by this repository. GitHub's applicable terms govern the index itself.

Please cite the preprint and the version-specific proof record when discussing or reproducing these results. Mathematical questions and reports of errors are welcome. No new or unpublished research is included here.

## More work by Daniel Kanaan

[Convex polytopes from edge lengths and normal cone masses](https://hexagonmath.org/2612.08003v1) · [Lean proofs on GitHub](https://github.com/cedredany-cyber/winter-polytopes)

[All preprints on Hexagon](https://hexagonmath.org/users/user_a40399c6-9101-4e17-8327-a3421d6d1769)
