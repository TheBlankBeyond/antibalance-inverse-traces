# Reproduction guide

Run commands from the respective directories below. Certificate and Lean runs are independent. The mathematical proof is in the manuscript.

## Manuscript

Run from this directory with Tectonic 0.17 or a recent TeX installation with AMS classes and BibTeX. The cached Tectonic build below requires the AMS classes, bibliography style, and fonts in its local bundle cache.

```sh
tectonic -C --untrusted manuscript.tex
```

For a conventional installation, run `pdflatex manuscript`, `bibtex manuscript`, then `pdflatex manuscript` twice. A local TeX cache can be populated independently with a public AMS sample document. BibTeX references resolve locally from `refs.bib`.

## Lean

Install [elan](https://github.com/leanprover/elan) and Git, then enter `lean/`. `lean-toolchain` selects Lean 4.30.0 and `lake-manifest.json` locks the public dependency revisions, including Mathlib at `c5ea00351c28e24afc9f0f84379aa41082b1188f`. Initial setup uses the public toolchain, package repositories, and Mathlib cache. Keep the supplied manifest in place.

On Windows, use a physically short, writable local build root such as `C:\lv`. A deeply nested checkout caused `lake build` to fail when Mathlib paths exceeded the Windows `MAX_PATH` limit. A `subst` drive mapping did not resolve the observed failure.

```sh
lean --version
lake exe cache get
lake build
lake env lean Audit.lean
```

This package ships Lean source and pins only. The earlier `.lake/build` was partial and lacked `InverseTrace.olean`. Run `lake build` before `lake env lean Audit.lean`. A clean project build in a short Windows directory compiled the project sources with the pinned dependency cache, and the axiom audit passed for 350 declarations. The dependency cache was reused for that build. The [coverage table](FORMAL_VERIFICATION.md) identifies the checked results and the scope of the audit.

## Exact checks

Run from `reproduction/` with Python 3.12 or newer and the standard library. Use separate output paths to preserve the supplied fixtures.

```sh
python -B check_mathematics.py --output replay-exact.json
python -B census.py --max-n 5 --certificates-through 5 --output replay-census.json
python -B verify_certificates.py replay-census.json
```

Comparison is byte-for-byte with `exact-results.json` and `census_n5.json`. The census writer preserves the fixture's original CRLF line endings on every platform. Expected SHA-256 digests are `768601ac15c5e5e57d95644c08646bc874d39649ed6915a42e0049f792b7523e` and `431c483de01e13f463fb2cad9746c4e0d7eced410b7fd8a60a8131aa18fecef0`, respectively. The direct rational checks cover the block traces, tuned cycles, preservation under exterior edits and switching, the simultaneous fixed-margin trace family, marginal-collapse controls and Colbrook's finite-budget example. The census checks 74 strict-dominance certificates and six canonical cycles. These finite checks complement the general proofs.
