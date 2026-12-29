# A sharp regular real count for G160

Daniel Kanaan · ORCID [0009-0006-5641-1345](https://orcid.org/0009-0006-5641-1345)

Lean formalization of the G160 part of [Hexagon 2612.05997v2](https://hexagonmath.org/2612.05997v2), Theorem 1 and the regular upper bound in Proposition 3. The starting point is the [revision 4 formal companion](https://doi.org/10.5281/zenodo.25529634). The earlier explicit table in its Maximum module supplies the lower bound here. Its entries differ from the three length assignments listed in Appendix A.1 of the paper.

## Mathematical scope

The eight labelled vertices are points in real three-space. A bar prescribes the squared distance between its endpoints. A family shares one vector of positive squared lengths. Edges may cross. A regular placement has a rigidity matrix of row rank 18. The rate used here is the derivative of half the squared distance, so its rank equals that of the full squared-distance derivative. A direct motion is a proper rotation followed by a translation. Reflected configurations count separately whenever distinct modulo these motions.

- G160.graph_identity verifies the relabelling and adjacency code 49724126, the distinct ordered bar endpoints, and positivity of the eighteen entries.
- G160.no_extra rules out a 161st real class with the same squared lengths if the first 160 are regular. Neither regularity nor vertex injectivity is imposed on the putative extra placement.
- G160.maximum gives the sharp regular maximum 160 over all positive squared-length vectors on this fixed graph.
- G160.exact_count identifies every real placement for the displayed witness with a unique one of 160 representatives. Each has distinct points, full rank and only trivial infinitesimal motions. Removing any one bar allows a nontrivial infinitesimal motion.

The upper bound uses a graph-specific affine degree argument and perturbation, including the case of a potential singular extra root. The lower bound uses integer contraction inequalities and disjoint boxes. The ten Batch modules check the historical witness with kernel reduction. Only propositional extensionality, the quotient soundness axiom and classical choice are permitted.

The selected proof makes no general claim that every length vector has finitely many singular solutions. It omits the complex exhaustion statements for S, E and F, the separate lower bounds for the larger graphs and the gluing and growth results. Those concrete claims in the full v4 companion depend on native evaluation.

## Provenance and checks

The proof modules retain the original mathematical content. The port gives the files a common DKSpatial prefix, explicit module boundaries, public imports and visible definitions. The standalone Challenge contains the statements with proof holes. The Solution entry point imports the completed proofs and prints the axioms of every target.

Daniel Kanaan conceived and directed the project, proposed geometric and symmetry approaches and requested formal verification. ChatGPT contributed substantially to the mathematical construction, proof, numerical experiments, code, formalization and drafting. Codex prepared this port and its verification workflow. Local automated checks are part of this workflow. No independent review is claimed.

Use Lean and Mathlib v4.36.0 with the pinned manifest. The ordinary commands are `lake build` and `lake comparator`.

## Licence for the port

© 2026 Daniel Kanaan. His original contributions to the source code and documentation of this port on the `palomar` branch are licensed under [CC BY-NC-SA 4.0](LICENSE). Credit Daniel Kanaan, cite the source, identify your changes, respect the noncommercial restriction and distribute adaptations under the same licence. The Hexagon paper and the original release keep their respective terms. Lean, Mathlib and third-party material retain their own licences.
