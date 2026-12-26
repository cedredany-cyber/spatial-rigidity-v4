# Reproducing the checks for [Hexagon 2612.05997v2](https://hexagonmath.org/2612.05997v2) with [proof archive v4](https://doi.org/10.5281/zenodo.25529634)

Start with the publication and the corresponding proof companion at Zenodo (links on the main README). Download the companion and the matching English TeX source archive from the authoritative records, subject to their permissions. Inspect the archive before execution.

## Finite arithmetic

From the extracted Lean companion folder, run with Python 3.10+:

```sh
python3 -IB verify_article.py /path/to/Hexagon-Kanaan-v4-sources.zip
```

The check compares 99 squared lengths, 1,072 integer centres, their preconditioners and reflected boxes against the Lean inputs. Expected witness counts: S=160, E=160, F=160, A=384, B=1280. S, E and F are different length assignments, not additive. The checker verifies the finite contractions and other arithmetic conditions; this alone is not the analytic proof.

## Lean

Follow the companion README and use official Lean 4.36.0 with the matching leanchecker and Mathlib v4.36.0 (including the specified dependency revisions).

```sh
python3 -IB verify_lean.py /path/to/lean-4.36.0/bin/lean /path/to/mathlib4 --jobs 2
```

The saved build/replay reports in the companion describe 96 modules and the page-4/page-5 arguments. Check the exact theorem statements and axioms in checks/theorems.txt. The finite certificates use native_decide, a compiled-evaluation trust dependency; formal checking is not independent peer review.

Please preserve source files and the version-specific DOI when reporting reproduction results. Use the record's licence and applicable terms. This repository does not contain any private research materials.
