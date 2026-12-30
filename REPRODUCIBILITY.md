# Checking the four Lean theorems

Check out the exact revision of the palomar-four-bounds branch with Git. The toolchain is Lean 4.36.0. Use the committed Lake manifest. The build is computation intensive. Allow substantial time and memory for the integer certificates.

```sh
lake exe cache get
lake build DKRealBounds
```

The independent statement file is expected to warn about four proof placeholders. The solution and its proof imports contain no such placeholders. The solution prints the axioms of each target. Only propext, Classical.choice and Quot.sound are permitted. For the official checks use the [Palomar workflow](https://github.com/PalomarRegistry/PalomarSubmission) with the repository-relative configuration [comparator-four-bounds.json](comparator-four-bounds.json).

| Graph | Boxes | Strict row inequalities |
|---|---:|---:|
| G448 | 208 | 4,368 |
| G1664 | 720 | 17,280 |
| H11 | 2,272 | 61,344 |
| H12 | 7,424 | 222,720 |

The certificates supply candidate centres and integer matrices. Lean checks the inequalities, separation and geometric hypotheses. No external generator is required for verification. The results are lower bounds at fixed squared lengths. The [v2 reproduction guide](https://github.com/cedredany-cyber/spatial-rigidity-v4/blob/50bb57c34799570268656ab42b8c0ce915bae0ee/REPRODUCIBILITY.md) describes the earlier data.

The [full preflight workflow](.github/workflows/four-bounds.yml) calls a pinned revision of PalomarSubmission in read-only mode. Its result applies to the specific commit tested. It does not submit the project to the registry.
