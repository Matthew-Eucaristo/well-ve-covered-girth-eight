> **Moved.** This artifact is now maintained in [`Matthew-Eucaristo/math-problems`](https://github.com/Matthew-Eucaristo/math-problems/tree/main/problems/well-ve-covered-girth-eight). This repository is retained as a read-only historical snapshot; corrections, verification updates, issues, and pull requests should use the consolidated repository.

# No well-ve-covered graph with minimum degree ≥ 2 has girth 8

Target: the two conjectures at the end of arXiv:2612.08962 ("girth of well-ve-covered graphs").

| Conjecture | Status here |
|---|---|
| (a) no connected well-ve-covered graph with δ ≥ 2 and girth 8 | **Proved**, self-contained, in `proof.tex` / `proof.pdf`, and **fully formalised in Lean 4 + Mathlib** (`wvc/`, theorem `WVC.no_girth_eight`). Not peer reviewed. |
| (b) no connected well-ve-covered graph with δ ≥ 3 and girth 7 | **Open.** No counterexample found; nothing proved. |

## What is claimed

Theorem. A connected well-ve-covered graph with δ ≥ 2 and girth ≥ 8 is isomorphic to C9.
In particular girth 8 does not occur (and the paper's girth-9 equality case is reproved).

The four results of the preprint that the proof needs (Proposition `domination-bridge`, Lemma
`wvc-efficient-domination`, Lemma `blocks`, Lemma `low-center`) are re-proved for girth ≥ 8 in the
appendix of `proof.tex` and in Lean; nothing is taken from the preprint as a black box.
New ingredients:

1. Shrinking exchange: for a degree-two center `e` with neighbours `x, z` and outside neighbours
   `a ~ x`, `w ~ z` in blocks `C_d`, `C_f`, the set `(D \ {d,e,f}) ∪ {a,w}` would be an independent
   ve-dominating set of size γ − 1 unless an edge `by` joins `C_d \ {a}` to `C_f \ {w}`.
   So every degree-two center lies on a nine-cycle through three centers.
2. A second exchange at `e` produces a second degree-two center on such a nine-cycle.
3. The paper's two-low-centers lemma is extended to girth 8: the only new configuration
   (an 8-cycle, "type II") yields a nine-cycle with three degree-two centers and a vertex of degree 3 on it.

## What is and is not machine-checked

`wvc/` (Lean 4.14.0, Mathlib v4.14.0) contains the whole proof, from definitions to the final statement:

| File | Content |
|---|---|
| `WVC/Defs.lean` | `Dom`, `VeDom`, `Indep`, `MinIVD`, `WellVeCovered`, `MinDegTwo`, `GirthGE8`; private-edge criterion |
| `WVC/Basic.lean` | efficient dominating sets `EDS`, block lemma, blocked-center lemma, efficiency lemma `eds_of_dom` |
| `WVC/Exch.lean`, `Nine.lean`, `ThreeLow.lean`, `Gen.lean`, `Two.lean`, `Main.lean` | exchanges, shrinking exchange, three/two low centers, `nine_of_low` |
| `WVC/LowCenter.lean` | `low_center` |
| `WVC/Bridge.lean`, `Bridge2.lean`, `Bridge3.lean` | domination bridge: `swap1`, `no_single`, `no_A`, `best_dom`, `exists_eds` |
| `WVC/Final.lean` | `main` (the graph is C9) and `no_girth_eight` |

```lean
theorem WVC.no_girth_eight [Fintype V] (hc : G.Connected) (hw : WellVeCovered G) (hm : MinDegTwo G)
    (h3 : ¬ HasCycle G 3) (h4 : ¬ HasCycle G 4) (h5 : ¬ HasCycle G 5) (h6 : ¬ HasCycle G 6)
    (h7 : ¬ HasCycle G 7) : ¬ HasCycle G 8
```

`lake build` succeeds; no `sorry`, `admit`, `native_decide`, `unsafe` or custom axioms;
`#print axioms` for `WVC.main` and `WVC.no_girth_eight` gives `propext, Classical.choice, Quot.sound`.

Caveats on the formal statement (please read before citing):

- Girth is encoded directly: `HasCycle G k` means an injective `c : Fin k → V` with `c i ~ c (i+1)`.
  It is not linked to Mathlib's `SimpleGraph.girth`.
- "C9" is `IsC9`: a surjection `φ : Fin 9 → V` with `φ i ~ φ (i±1)` and no other adjacencies.
- Non-vacuity (C9 is well-ve-covered) is checked by `verify.py`, not in Lean.
- The statement has not been reviewed by anyone else.

`lean/ShrinkExchange.lean` is the earlier standalone (no Mathlib) version of the shrinking exchange.

- Python checks are sanity checks, not proofs:
  - `wve.py`: exact checker (brute force by definition, and CP-SAT min/max via the private-edge criterion).
  - `check_exchanges.py`: on random girth ≥ 8 graphs with a planted efficient dominating set, asserts every
    hypothesis-free claim in the proof (independence, ve-domination, private edges, shape of blocked
    centers, domination by the simultaneous exchange).
  - `search_girth8.py c N`: exhaustive search of connected graphs with δ ≥ 2, girth ≥ 8, cyclomatic number `c`,
    order ≤ `N` (subdivisions of multigraph cores from nauty). Generator validated against `geng` in
    `validate_generator.py`.
  - `search_girth8_random.py`, `search_girth7.py`: random girth-8 (δ ≥ 2) and girth-7 (δ ≥ 3, max degree 3 or 4) graphs.

## Search results (no well-ve-covered graph found)

| Family | Range | Graphs tested (with repeats up to isomorphism) | Well-ve-covered |
|---|---|---|---|
| girth ≥ 8, δ ≥ 2, cyclomatic number 2 | order ≤ 40 | 4,688 | 0 |
| girth ≥ 8, δ ≥ 2, cyclomatic number 3 | order ≤ 28 | 417,087 | 0 |
| girth ≥ 8, δ ≥ 2, cyclomatic number 4 | order ≤ 24 | 2,301,223 | 0 |
| McGee graph ((3,7)-cage) | 24 vertices | 1 | no (sizes 5 and 8 occur) |
| random girth 7, δ ≥ 3, Δ ≤ 4 | 24–40 vertices, seed 1 | see `search_girth7.py` | 0 |

## Reproduce

```
pip install ortools networkx pytest      # nauty (geng, multig) must be on PATH as nauty-geng / nauty-multig
python3 verify.py
python3 -m pytest -q test_verify.py
python3 validate_generator.py
python3 search_girth8.py 4 24
cd wvc && lake exe cache get && lake build   # prints the axioms of the two main theorems
python3 check_exchanges_exhaustive.py 3 24
pdflatex proof.tex
```

## Residual gaps

- Not peer reviewed; the Lean encoding of the hypotheses (see caveats above) is the thing to audit.
- Conjecture (b) is untouched beyond random search.
