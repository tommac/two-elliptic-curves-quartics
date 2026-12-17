# Two elliptic curves for every quartic

**[Published in certXiv.org](https://certxiv.org/abs/certxiv:2612.00121v1)** · certxiv:2612.00121v1 · 2026-12-17

Tom Maciejewski · [Linked PDF](article.pdf) · [LaTeX source](article.tex) · [Original verification snapshot](https://github.com/tommac/two-elliptic-curves-quartics/tree/db0e5880e5240b2ad8a3d03405e255c33d54908c)

certXiv reports TCB-2 for the article. The Python replay passed at TCB-2 and the separate Lean kernel replay passed at TCB-0. The edition lists 15 verified declarations. The Lean proofs cover supporting results. The main theorems also rely on written arguments.

The paper constructs two elliptic curves from the coefficients of a separable quartic over a number field. The first coordinates of their points of order dividing four suffice to recover the roots. An explicit example requires two curves even if every torsion level is allowed on a single curve.

## What was verified

The Lean project contains 23 supporting theorems. Its local build, axiom report and kernel replay are recorded in [verified.log](lean/verified.log). The main theorems use additional written arguments. The finite checks below cover selected computations. See the article for current journal checks and the scope of individual claims.

Run with Python 3.9 or later using only the standard library.

~~~sh
shasum -a 256 -c SHA256SUMS
python3 -I -B curves.py
~~~

To reproduce the Lean checks, install elan and use the pinned Lean 4.35.0 toolchain and mathlib revision. The initial dependency download needs a network connection.

~~~sh
cd lean
lake exe cache get
./verify.sh
~~~

## Arithmetic replay

Run the following commands with Python 3 and its standard library. The four arguments are the coefficients below the leading term of a monic quartic over the rationals, in descending order. Use fractions such as 3/4 when needed.

```sh
python3 curves.py
python3 curves.py 0 -539 1925 -616
```

The first command checks the example, 2,380 split quartics with distinct roots chosen from −8 through 8, the trace-zero span over the two-element field, and the quintic arithmetic. Of these quartics, 308 have a zero pair sum after centering. The second command prints two Weierstrass equations. See arithmetic.log and example.log.

## Proof map and checks

Quartic.lean checks identities for tangent displacements and resolvents, conditional root recovery, and selected group and matrix steps. The global torsion fields, reduction arguments, classification of projective images, CRT density, linear disjointness and optimality proof are written. Finite example checks cannot establish the universal lower bound. The most important review targets are Proposition 3.1 and the passage from one local Klein four action to the impossibility of a single curve in Lemma 3.2.

## Suggested citation

Tom Maciejewski. “[Two elliptic curves for every quartic](https://certxiv.org/abs/certxiv:2612.00121v1).” *certXiv*, 2026, certxiv:2612.00121v1. [BibTeX](citation.bib)

The distribution PDF adds a clickable edition link on page one. The archived edition at certXiv preserves the original submission. The mathematical text is identical.
