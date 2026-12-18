# Lean 4 formalization of parts of gf69-followup.tex

Paper: "A linear lower bound for dissections of regular polygons into rectangles with curved cuts". Numbers below are the paper's statement numbers (Theorem 1, Lemma 11, ...). The paper cites Definition 4 and Lemmas 6, 7, 17, 19 and 20 from "Regular polygons with at least five sides cannot be cut into two pieces that form a rectangle" (Kiss, Langi, Pejo), arXiv:2612.28841, where they are Definition 3 and Lemmas 5, 6, 12, 7 and 9.

The main results (Theorems 1, 2, 18, 21, Corollaries 3, 22, 27) are not formalized as theorems about dissections. What is formalized: Definition 4 (a)-(e) and Convention 5, Lemmas 6, 7, 13 (b), 17 and 19, the sector facts used in Lemmas 14 and 16 (d), the counting step of Lemma 11, Lemma 16 (b), (c) for an abstract successor map with the properties of Lemma 16 (a), the arithmetic of the proofs of Theorems 18, 21 and 1, and Example 23. The topological steps that connect these parts (planar embeddings, accessibility, corner transfer, the chains of an actual dissection) enter only as explicit hypotheses of theorems, listed below. The files declare no axioms.

## Files

- `Dissection.lean`: definitions (Definition 4 (a)-(e) and Convention 5), Lemmas 6, 7, 13 (b), 17, 19, sector facts, Example 23. Namespace `Dissection`.
- `Counting.lean`: Lemma 11 (counting step), its case k = 2, Step 3 of its proof, Lemma 16 (b), (c) in abstract form (the properties of Lemma 16 (a) are hypotheses). Namespace `Counting`.
- `Arithmetic.lean`: arithmetic of Theorems 18, 21 and 1, angle arithmetic, values of the bounds. Namespace `Arithmetic`.
- `build.log`: compiler output of the check of each file.

Each file imports only Mathlib and is checked on its own.

## Conventions

- The plane is the complex numbers (Lean type `Complex`) with the Euclidean metric; the paper identifies C with R^2. Isometries are Mathlib isometry equivalences of `Complex` (distance preserving bijections, orientation reversing ones included). Area is Lebesgue measure (`volume`).
- In `Dissection.lean` angles are in radians, as in the paper. In `Arithmetic.lean` angles are in degrees: the paper's angle t radians is 180t/pi degrees, so (pi/2, pi) becomes (90, 180).
- `dot z w = re z * re w + im z * im w` is the Euclidean inner product.

## Definitions and their correspondence to the paper

| Lean name | Paper | Meaning |
|---|---|---|
| `Dissection.IsPiece S` | Definition 4 (a) | S is compact, S = closure (interior S), and interior S is connected (hence nonempty). Stated in any topological space. |
| `Dissection.IsDissection P Q K` | Definition 4 (b) | P, Q are pieces, P union Q = K, the interiors are disjoint. |
| `Dissection.IsKDissection k P g K K'` | Convention 5 | pieces P i (i < k) with pairwise disjoint interiors and union K; isometries g i; the images g i (P i) have pairwise disjoint interiors and union K'. |
| `Dissection.sector x a t` | Definition 4 (d) | the set of points x + r e^(i theta) with r >= 0 and a <= theta <= a + t (radians). The restriction 0 < t < pi is carried by the theorems and by `IsFullCorner`. |
| `Dissection.reflexSector x a t` | Definition 4 (d) | the closure of the complement of `sector x a t`. |
| `Dissection.CoincideNear X Y x` | Section 2 | X and Y agree on some open disc B(x, rho), rho > 0. |
| `Dissection.IsFullCorner X x t` | Definition 4 (e) | 0 < t < pi and X coincides near x with some closed t-sector at x. |
| `Dissection.IsArc A` | Section 2 | A is homeomorphic to [0, 1]. |
| `Dissection.IsSimpleClosedCurve A` | Lemma 7 | A is homeomorphic to the unit circle. |
| `Counting.deg I acc b` | Lemma 11, d(b) | the number of indices i in I with `acc i b` ("b is accessible from D_i"). |
| `Counting.Zp`, `Counting.Ip` | proof of Lemma 11 | Z' (the points of degree at least 3) and the set of indices i with Z_i nonempty. |
| `Counting.chain succ s m` | Definition 15 | the m-th state of the chain of the start s under a partial successor map, or `none` after the chain has ended. |
| `Arithmetic.angle n` | Section 2 | 180(n-2)/n (degrees). |
| `Arithmetic.Hyp18` | proof of Theorem 18 | the quantities and facts used in the counting; see the section on hypotheses. |

Definition 4 (c) (isometry) is the Mathlib type of isometry equivalences. Definition 4 (f) (closed Jordan domain), accessibility, and conditions (A), (F), (T), (*) as statements about dissections are not defined in Lean.

## What is proved

### Dissection.lean

| Lean name | Paper | Exact meaning |
|---|---|---|
| `IsPiece.image` | Section 2 | An isometric image of a piece is a piece. |
| `isKDissection_two_iff` | Convention 5, k = 2 | A 2-piece dissection in the sense of Convention 5 with pieces P, Q and isometries g, h is the same as: P, Q form a dissection of K, and g(P), h(Q) form a dissection of K' (Definition 4 (b)). |
| `lemma_6` | Lemma 6 | In any topological space: if interior P and interior Q are disjoint and Q = closure (interior Q), then interior P and Q are disjoint. |
| `lemma_7` | Lemma 7, first sentence | In any topological space, for a finite family of closed sets each locally connected in the subspace topology, the union is locally connected. |
| `lemma_7_curves` | Lemma 7, second sentence | A finite union of arcs and simple closed curves in the plane is locally connected. |
| `volume_image_isometry` | used in Lemma 13 (b) | Isometries of the plane preserve area. |
| `volume_iUnion_eq_sum` | proof of Lemma 13 (b) | For finitely many closed sets with pairwise disjoint interiors and boundaries of area zero, the area of the union is the sum of the areas. |
| `lemma_13b` | Lemma 13 (b) | For a k-piece dissection of K into K' (Convention 5) whose pieces have boundaries of area zero, K and K' have the same area. |
| `sector_dot_ge` | helper | Points z, w of a closed sector of opening t <= pi with apex x satisfy abs(z - x) abs(w - x) cos t <= dot (z - x) (w - x). |
| `sector_pointed` | helper for Lemma 17 | A closed sector with apex x and opening in [0, pi) contains no two points x + w, x - w with w nonzero. |
| `lemma_17` | Lemma 17 | If x is a full corner of a set X, there is r > 0 such that no point of B(x, r) other than x is a full corner of X of any angle in (0, pi). The paper's hypothesis that X is closed is not needed. |
| `sector_subset_le` | helper | If the closed t-sector at x (0 <= t < pi) is contained in a closed s-sector at x (0 <= s <= pi), then t <= s. |
| `obtuse_sector_not_subset_right` | Section 1 ("Idea of the proofs") | A closed sector of opening in (pi/2, pi) is not contained in a closed pi/2-sector at the same apex: a full corner of angle in (pi/2, pi) does not fit into a corner of a rectangle. |
| `reflexSector_not_subset_halfPlane` | Section 2, used in Lemma 14 | For 0 <= t < pi and n nonzero, the closed reflex sector at x is not contained in the closed half-plane of points z with dot (z - x) n <= 0, whose boundary line passes through x. |
| `sector_dot_bisector`, `subset_interior_reflexSector` | helpers | A sector of opening t lies in the cone of half-angle t/2 around its bisector; the open complement of that cone lies in the interior of the reflex sector. |
| `reflexSector_interiors_meet` | Lemma 16 (d), last paragraph | Two closed reflex sectors at the same point (the openings of the sectors in [0, pi)) have intersecting interiors. |
| `hole_key` | key step of Lemma 19 | In a locally connected space: if P union Q = K, the interiors are disjoint, P = closure (interior P), interior Q and the complement of K are preconnected, x0 is not in K, y is not in P and y is not in the component of the complement of P containing x0, then interior Q is the component of the complement of P containing y. |
| `lemma_19_general` | Lemma 19, general form | The conclusion of `lemma_19` in a locally connected, proper, noncompact metric space, assuming P = closure (interior P) and Q compact with Q = closure (interior Q) and preconnected interior. |
| `lemma_19` | Lemma 19 | K, K' compact with connected complements; P, Q form a dissection of K; g(P), h(Q) form a dissection of K'; the complement of P is not connected. Then K' = g(K). |
| `Example23.example_23` | Example 23 | With K the hexagon, P and Q the two quadrilaterals obtained by cutting along y = 1, R = [0,3] x [0,1] and g the translation by (1,-1): the identity on P and g on Q form a 2-piece dissection of K into R in the sense of Convention 5. This includes P union Q = K, P union g(Q) = R, that K, P, Q, R are pieces, and that the interiors are disjoint on both sides. |
| `Example23.P_eq`, `Q_eq`, `image_Q`, `union_PQ`, `union_PQ'` | Example 23 | P = K intersected with {y <= 1}, Q = K intersected with {y >= 1}, g(Q) is the quadrilateral with vertices (1,0), (3,0), (3,1), (2,1), and the two unions. |
| `Example23.volume_K_eq_volume_R` | Example 23 | K and R have the same area, and the area of R is 3. |
| `Example23.example_23_angles` | Example 23 | The interior angles of the hexagon at (0,0), (1,0), (2,1), (2,2), (1,2), (0,1) are pi/2, 3pi/4, 3pi/4, pi/2, 3pi/4, 3pi/4 (Mathlib's Euclidean angle between the two edges at the vertex). |

In Example 23 the polygons are given by the linear inequalities of their edges (for example K is the set of points with 0 <= x <= 2, 0 <= y <= 2, x - y <= 1, y - x <= 1), not as convex hulls of their vertices.

### Counting.lean

| Lean name | Paper | Exact meaning |
|---|---|---|
| `lemma_11` | Lemma 11, counting step | For k >= 1, a finite index set I with at most k + 1 elements, a relation `acc` and a finite set Z: if the sum of d(b) over Z' is at most 2(number of indices with Z_i nonempty + number of points of Z') - 4 whenever Z' is nonempty (hypothesis `hplanar`), then the sum over b in Z of max(0, d(b) - 2) is at most 2k - 2. |
| `three_domains` | remark after Lemma 11 (k = 2) | Under the same hypothesis, with at most 3 indices and every point of Z of degree 3: Z has at most 2 points. |
| `edge_bound_component` | Lemma 11, Step 3, one component | Integers v, e, f with either e = v - 1 and v >= 3 (a tree) or v - e + f = 2 and 4f <= 2e (Euler's formula, faces of length at least 4) satisfy e <= 2v - 4. |
| `edge_bound_sum` | Lemma 11, Step 3, several components | If each member of a nonempty finite family of components satisfies e <= 2v - 4, then so do the totals. |
| `chain_shift`, `lemma_16b` | Lemma 16 (b) | For a partial successor map that is injective and has no start in its range (Lemma 16 (a)): if the p-th state of the chain of s equals the q-th state of the chain of s', then s = s' and p = q. So no chain repeats a state, and two chains with a common state are equal. |
| `lemma_16c` | Lemma 16 (c) | With finitely many states (condition (F)), every chain ends. |

### Arithmetic.lean

| Lean name | Paper | Exact meaning |
|---|---|---|
| `angle_mem` | Section 2 | For n >= 5, 90 < 180(n-2)/n < 180. |
| `three_angles_eq_360_iff` | Section 2 | For n >= 1, 3 * 180(n-2)/n = 360 if and only if n = 6. |
| `star_iff` | Section 2, condition (*) | For the regular n-gon (T = {180(n-2)/n}), (*) holds if and only if n is not 6. |
| `card_le_three`, `card_le_one` | Lemma 16 (d) | Finitely many angles in (90, 180) with sum at most 360 (resp. 180) are at most 3 (resp. 1) in number. |
| `four_obtuse`, `two_obtuse` | Lemma 16 (d) | Four angles in (90, 180) sum to more than 360; two sum to more than 180. |
| `Hyp18.source` | Theorem 18, inequality (source) | s + E_3 <= 2k - 2. |
| `Hyp18.target_facts` | Theorem 18, target side | W_bd >= number of points of Z_0 union Z_1; W_bd + W_int <= 2k - 2; E_1 <= number of points of Z_1; E_2 <= 3 W_int. |
| `Hyp18.E2_star` | Theorem 18, target side | Under (*) (at most 2 chains end at a point of Z_2 lying in 3 pieces): E_2 <= 2 W_int. |
| `Hyp18.bound_star`, `Hyp18.bound` | Theorem 18, conclusion | N <= 6k - 6 - (number of points of Z_0 union Z_1) under (*); N <= 8k - 8 - 2(number of points of Z_0 union Z_1) in general. |
| `theorem_18_first` | Theorem 18, first statement | N <= 6k - 6 under (*), N <= 8k - 8 in general. |
| `theorem_18_second` | Theorem 18, second statement | If Z_0 union Z_1 contains a set Z_0 of two points: N <= 6k - 8 under (*), N <= 8k - 12 in general. |
| `theorem_21_count` | Theorem 21, "Count" | N = s + (number of starts), s <= 2 and at most 2 starts give N <= 4. |
| `ceil_le_iff`, `ceil_div_six` | proof of Theorem 1 | ceil(m/6) <= k if and only if m <= 6k; ceil(m/6) = (m + 5) div 6. |
| `theorem_1_first` | Theorem 1, first bound | For n >= 5 and k >= 3: if n + 6 <= 6k whenever 3 * 180(n-2)/n is not 360, then max(3, ceil((n+6)/6)) <= k. |
| `theorem_1_second` | Theorem 1, second bound | The same with n + 8 <= 6k: max(3, ceil((n+8)/6)) <= k. |
| `table_first` | values | For 5 <= n <= 16, max(3, ceil((n+6)/6)) is 3 for n <= 12 and 4 for n >= 13. |
| `table_second` | Section 1, after Theorem 1 | For 5 <= n <= 16, max(3, ceil((n+8)/6)) is 3 for n <= 10 and 4 for n >= 11. |
| `hexagon_bounds` | proof of Theorem 1 | For n = 6 both bounds are at most 3. |
| `example_23_numbers` | Example 23, Remark 29 (5) | 6 * 2 - 8 = 4 and 3 * 135 is not 360. |

## Explicit hypotheses and the paper statements that supply them

- `Counting.lemma_11`, `Counting.three_domains`, hypothesis `hplanar`: the inequality e <= 2v - 4 for the bipartite graph G of the proof of Lemma 11, with vertex set (indices with Z_i nonempty) union Z' and one edge for each pair (i, b) with b accessible from D_i. In the paper it comes from Steps 1 and 2 of the proof (trees in the domains D_i built from accessing arcs, their union embedded in the sphere, contraction to a simple bipartite planar graph each of whose components contains a point of Z' and its at least three neighbours) and from Step 3. The arithmetic of Step 3 is `edge_bound_component` and `edge_bound_sum`, whose hypotheses are Euler's formula v - e + f = 2 with the face-length bound 4f <= 2e for a plane embedding of a component, or the tree identity e = v - 1.
- `Counting.lemma_16b`, `Counting.lemma_16c`, hypotheses `hinj` (the successor map is injective) and `hs`, `hs'` (no start is a successor): Lemma 16 (a), which rests on Lemma 14. The hypothesis that the type of states is finite in `lemma_16c`: condition (F).
- `Arithmetic.Hyp18`, for a k-piece dissection with N = |V|:
  - `Sp` (spoiled points of V), `Y` (points of int K at which a chain ends in K), `disj_source` (the two sets are disjoint: one lies on the boundary of K, the other in int K);
  - `w_pos` (source-side weight at least 1, that is, degree at least 3): condition (A) with Lemma 6 for spoiled points, Lemma 14 case (E3) for Y;
  - `lemma11_source`, `lemma11_target`: Lemma 11 on the source side and on the target side;
  - `c3_le`, `c1_le`, `c2_le`: Lemma 16 (d) (at most one chain ends at a given point in K or at a given point of the boundary of K'; at most 3 at a point of int K');
  - `Z1_sub`, `disj_target`, `w'_pos`, `m_ge`, `w'_ge`: the definitions of Z_0, Z_1, Z_2, Lemma 12, Lemma 14 cases (E1), (E2), and condition (A) (a point of the boundary of K' in two pieces has degree at least 3; a point of int K' in m >= 2 pieces has degree at least m);
  - `starts`: equation (starts), which uses Lemma 16 (b), (c) (distinct starts have distinct finite chains), with the chains grouped by their end points;
  - the extra hypothesis of `E2_star`, `bound_star` and of the first parts of `theorem_18_first`, `theorem_18_second`: Lemma 16 (d) under (*) (at most 2 chains end at a point of int K' lying in exactly 3 pieces);
  - the two-point set Z_0 in `theorem_18_second`: Lemma 12 (for closed Jordan domains) or Lemma 13 (b), (c) with (T) (equal areas).
- `Arithmetic.theorem_21_count`: s <= 2 and at most 2 starts come from Lemma 11 with k = 2 on both sides, Lemma 14 with k = 2, Lemma 16 (b), (d) and the accessibility hypothesis of Theorem 21.
- `Arithmetic.theorem_1_first`, `Arithmetic.theorem_1_second`: k >= 3 is supplied by (T) (one piece) and Theorem 21 (two pieces); n + 6 <= 6k (resp. n + 8 <= 6k) when (*) holds is Theorem 18 with K the regular n-gon and N = n.
- `Arithmetic.card_le_three`, `Arithmetic.card_le_one`: the angle sums (at most 360 for closed sectors at a point with pairwise disjoint interiors, at most 180 inside a half-plane) are hypotheses.

## Not formalized

- Theorems 1, 2, 18, 21 and Corollaries 3, 22, 27 as statements about dissections; only their arithmetic is formalized, from the hypotheses above.
- Lemma 8 (full corners of pieces bounded by regular C^1 arcs): needs one-sided derivatives of parametrized arcs; not attempted.
- Lemma 9 (accessibility from domains with locally connected boundary), Lemma 10 (closed Jordan domains satisfy (A)), Lemma 20 (a piece with connected complement and locally connected boundary is a closed Jordan domain), Theorem 30 (Caratheodory-Torhorst), Corollary 31: they need the Riemann mapping theorem on the sphere, the boundary extension of conformal maps and the Jordan curve theorem, which are not in Mathlib at this revision.
- Lemma 11, Steps 1 and 2 (the embedded trees and the planar graph G): they need arcs in the Riemann sphere, plane embeddings of graphs and invariance of planarity under edge contraction; Mathlib has no plane embeddings of graphs and no Euler formula. Only the counting from e <= 2v - 4 and the arithmetic of Step 3 are formalized.
- Lemma 12: uses that the boundary of a convex body is a Jordan curve and that a Jordan curve contained in a Jordan curve equals it.
- Lemma 13 (a) (rectifiable arcs and curves have area zero) and Lemma 13 (c): not attempted.
- Lemma 14 (corner transfer) as a whole, and Lemma 16 (a), (d) for an actual dissection: they need a case analysis on convex bodies, sectors and pieces. Formalized are the sector facts they use (`reflexSector_not_subset_halfPlane`, `reflexSector_interiors_meet`, `sector_subset_le`) and the angle arithmetic. The statement that closed sectors at a point with pairwise disjoint interiors have angle sum at most 360 (at most 180 inside a half-plane, exactly 360 if they cover a neighbourhood of the point) is not formalized.
- Lemma 24 (separation lemma of Janiszewski type): its proof uses the Tietze extension theorem and the theorem that a closed disc does not retract onto its boundary circle; not attempted. Proposition 25, Corollary 26: they need Lemma 24, the Torhorst theorem and Lemma 9.
- The facts on convex bodies and closed Jordan domains used in Section 2 (the boundary of a convex body is a Jordan curve; a closed Jordan domain is a piece).
- The upper bound by 2n triangles (Section 1).

## Versions

- Lean: leanprover/lean4:v4.36.0
- Mathlib: revision fc4f59e577feb1a4956671bc04ac18aaaf8cd842

## How to re-check

In a Lake project with the toolchain and Mathlib revision above (with the compiled Mathlib cache), put the three .lean files in a folder of the project and run from the project root, for each file:

    lake env lean <folder>/Dissection.lean
    lake env lean <folder>/Counting.lean
    lake env lean <folder>/Arithmetic.lean

Each command exits with status 0 and prints no errors and no warnings; the only output is the `#print axioms` lines at the end of each file, which list at most `propext`, `Classical.choice` and `Quot.sound` for every theorem named there. The files contain no `sorry`, `admit`, `axiom`, `native_decide` or `unsafe`. `build.log` records, for each file, its SHA-256, the command, the exit status, the wall time, the peak memory and the complete compiler output; checking `Dissection.lean` used about 3.4 GB of memory.
