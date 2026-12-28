# Type and the number of minimal relations

[Manuscript, five pages and a page of sources](output/pdf/NS25-SHARP.pdf) · [LaTeX source](NS25-SHARP.tex) · [Lean 4 project](lean) · [日本語ガイド](README_JA.md)

Published as preprint v1 on Zenodo, 28 December 2026: [10.5281/zenodo.25705374](https://doi.org/10.5281/zenodo.25705374). The PDF here is the published file.

This note gives a short proof of the type bound for four-generated numerical semigroups and a finite equality test at each prescribed generator. The revision of 28 December 2026 adds the author line, a page of sources, verification scope and AI use disclosure, and the references. It also corrects one reason in Section 3. The theorem, the numbered formulas and the Lean files are unchanged from commit [6076cd3](https://github.com/stksk310/NS-P25-Lean/commit/6076cd3). The main branch and the tagged software releases retain their original scope.

## Two rectangles, one corner

Section 2 assigns a distinct tag to each corner of a monomial staircase. In the one-wrap setting of Section 4, two rectangles have the same width. The upper corner contributes an extra point precisely when the heights agree. Section 5 uses this comparison to test equality.

- [TwoRectangles.lean](lean/NSShort/TwoRectangles.lean) proves the two membership criteria in equation (4).
- [Corner.lean](lean/NSShort/Corner.lean) identifies the possible extra point and proves the gap formula (5).
- [HeightTest.lean](lean/NSShort/HeightTest.lean) proves the height test and its equivalence to the preceding cycle test.

## Reproduce the checks

Run the following from this folder. The nested Lake project pins NS25Lean at [d370107](https://github.com/stksk310/NS-P25-Lean/commit/d37010782fdb59e6c40c801896fe82329b3b6c6d).

~~~sh
cd lean
lake build
lake env lean -DrelaxedAutoImplicit=false Audit.lean
cd ..
python -B finite.py 42
tectonic --untrusted -r 1 NS25-SHARP.tex
~~~

The [Windows verification record](verification/result.json) covers 22 local Lean modules using prebuilt dependencies. The [audit](verification/Audit.log) lists 46 statements with their axioms and checks seven proof paths. Formalization uses exponent sets for monomial membership. The [finite checks](verification/finite.json) include both examples on page 4. The [preservation record](verification/preservation.json) compares the snapshot at commit 6076cd3 with its predecessor. Its PDF and TeX hashes refer to that snapshot. At the same commit the Lean project was also rebuilt on Linux with a prebuilt Mathlib cache, and the output of `Audit.lean` agreed with the stored audit up to whitespace.

[SHA256SUMS](SHA256SUMS) covers the files in this directory, including the branch-specific guides. Run `sha256sum -c SHA256SUMS` here to check a checkout with unchanged line endings.
