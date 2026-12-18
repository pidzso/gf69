# Supplementary material for "A linear lower bound for dissections of regular polygons into rectangles with curved cuts"

This repository contains the paper (on Hexagon as [hexagon:2612.03825](https://hexagonmath.org/2612.03825)) and its supplementary Lean 4 files. The paper has no computer-assisted statements; the Lean files check parts of its proofs.

The paper builds on "Regular polygons with at least five sides cannot be cut into two pieces that form a rectangle" (Kiss, Langi, Pejo), arXiv:2612.28841 (https://arxiv.org/abs/2612.28841). It cites Definition 4 and Lemmas 6, 7, 17, 19 and 20 from that paper, where they are Definition 3 and Lemmas 5, 6, 12, 7 and 9.

## Contents

| File | What it is |
|---|---|
| `gf69-followup.tex`, `gf69-followup.pdf` | The paper (elsarticle class); the Lean files and the statement numbers below refer to it. |
| `gf69-followup-highlights.txt` | Highlights for a journal submission. |
| `lean/Dissection.lean` | Definition 4 (a)-(e) and Convention 5, Lemmas 6, 7, 13(b), 17 and 19, sector facts used in Lemmas 14 and 16(d), and Example 23. |
| `lean/Counting.lean` | The counting step of Lemma 11 from the inequality e <= 2v - 4 on, the derivation of this inequality from Euler's formula and the bound 4f <= 2e, or from e = v - 1 for a tree (Step 3 of the proof), the case k = 2, and Lemma 16(b),(c) for an abstract successor map. |
| `lean/Arithmetic.lean` | The arithmetic in the proofs of Theorems 18, 21 and 1, the angle arithmetic, and the values of the bounds for 5 <= n <= 16. |
| `lean/build.log` | Compiler output of the three Lean files, with SHA-256, command, exit status, wall time and peak memory. |
| `lean/README.md` | Every Lean theorem that corresponds to a statement of the paper (helper lemmas used only inside proofs are not listed), with that statement, the hypotheses it assumes, what is not formalized, the versions and the commands that check the files. |

## Requirements

- To compile the paper: `pdflatex gf69-followup.tex` (three passes), with the LaTeX class elsarticle and the packages lmodern, amsmath, amssymb, amsthm, tikz and hyperref.
- Lean: Lean 4 `leanprover/lean4:v4.36.0` with Mathlib rev `fc4f59e577feb1a4956671bc04ac18aaaf8cd842` (see `lean/README.md`).

## Statements and how to reproduce them

| Statement in the paper | Command | What it does | Expected output | Run time |
|---|---|---|---|---|
| Definition 4 (a)-(e) and Convention 5; Lemmas 6, 7, 13(b), 17, 19; Example 23 | see `lean/README.md` (`Dissection.lean`) | Lean 4 proofs of these statements; for Example 23, that the two pieces form a dissection of the hexagon and, after the translation by (1,-1) of one of them, of the 3 x 1 rectangle; that the hexagon and the rectangle have the same area, 3; and the six interior angles of the hexagon. | Exit status 0; `#print axioms` lists at most `propext`, `Classical.choice`, `Quot.sound` (`lean/build.log`). | about 4 min |
| Lemma 11 (counting step), Lemma 16(b),(c) | see `lean/README.md` (`Counting.lean`) | Lean 4 proofs from explicit hypotheses: the inequality e <= 2v - 4 for the planar bipartite graph of the proof of Lemma 11, and an injective partial successor map for Lemma 16. | As above. | about 1 min |
| Theorems 18, 21 and 1 (arithmetic) | see `lean/README.md` (`Arithmetic.lean`) | Lean 4 derivation of the bounds of Theorems 18, 21 and 1 from the conclusions of Lemmas 11, 12, 13(c), 14 and 16 and the degree bounds from (A) or from the accessibility hypothesis of Theorem 21 (for Theorem 1: k >= 3, from (T) and Theorem 21, and the conclusion of Theorem 18), taken as hypotheses. | As above. | about 1 min |

## Lean formalization

The Lean files do not prove the main theorems as statements about dissections. Not formalized are, among others, the corner transfer (Lemma 14), Lemma 16 (a), (d), and every step that rests on the Jordan curve theorem, on planar embeddings of graphs or on conformal maps; their conclusions enter the formal derivations only as explicit hypotheses. `lean/README.md` lists what is proved, what each theorem assumes and what is not formalized.
