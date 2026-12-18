/-
Formalized parts of the paper "A linear lower bound for dissections of regular polygons into
rectangles with curved cuts" (gf69-followup.tex): Definition 4 (a)-(e) and
Convention 5, Lemmas 6, 7, 13 (b), 17, 19, the sector facts used in Lemmas 14 and 16 (d), and
Example 23.  Definition 4 and Lemmas 6, 7, 17, 19 are Definition 3 and Lemmas 5, 6, 11, 7 of the
paper "Regular polygons with at least five sides cannot be cut into two pieces that form a
rectangle", which the paper cites for them.  The plane is `ℂ` with its Euclidean metric; angles
are in radians, as in the paper.  See README.md.
-/
import Mathlib

open Set Topology Metric Complex MeasureTheory
open scoped Real

namespace Dissection

/-! ## Definition 4 and Convention 5 -/

/-- Definition 4 (a): a *piece* is a compact set equal to the closure of its interior, with
nonempty connected interior. -/
structure IsPiece {X : Type*} [TopologicalSpace X] (S : Set X) : Prop where
  isCompact : IsCompact S
  eq_closure_interior : S = closure (interior S)
  isConnected_interior : IsConnected (interior S)

/-- Definition 4 (b): `P`, `Q` form a dissection of `K`. -/
structure IsDissection {X : Type*} [TopologicalSpace X] (P Q K : Set X) : Prop where
  pieceP : IsPiece P
  pieceQ : IsPiece Q
  union_eq : P ∪ Q = K
  disjoint_interior : Disjoint (interior P) (interior Q)

/-- Convention 5: pieces `P i` (`i < k`) with pairwise disjoint interiors and union `K`, and
isometries `g i` of the plane (Definition 4 (c): distance preserving bijections, orientation
reversing ones allowed) such that the `g i '' P i` have pairwise disjoint interiors and union
`K'`. -/
structure IsKDissection (k : ℕ) (P : Fin k → Set ℂ) (g : Fin k → ℂ ≃ᵢ ℂ) (K K' : Set ℂ) :
    Prop where
  isPiece : ∀ i, IsPiece (P i)
  iUnion_eq : (⋃ i, P i) = K
  pairwise_disjoint : Pairwise fun i j => Disjoint (interior (P i)) (interior (P j))
  iUnion_image_eq : (⋃ i, g i '' P i) = K'
  pairwise_disjoint_image :
    Pairwise fun i j => Disjoint (interior (g i '' P i)) (interior (g j '' P j))

/-- Section 2: an isometric image of a piece is a piece. -/
theorem IsPiece.image {S : Set ℂ} (hS : IsPiece S) (g : ℂ ≃ᵢ ℂ) : IsPiece (g '' S) := by
  have h1 : g '' interior S = interior (g '' S) := g.toHomeomorph.image_interior S
  have h2 : g '' closure (interior S) = closure (g '' interior S) :=
    g.toHomeomorph.image_closure (interior S)
  refine ⟨hS.isCompact.image g.continuous, ?_, ?_⟩
  · rw [← h1, ← h2, ← hS.eq_closure_interior]
  · rw [← h1]
    exact hS.isConnected_interior.image _ g.continuous.continuousOn

/-- For two pieces, Convention 5 with `k = 2` is the pair of dissections of Definition 4 (b)
used in Theorems 2 and 21. -/
theorem isKDissection_two_iff {P Q K K' : Set ℂ} (g h : ℂ ≃ᵢ ℂ) :
    IsKDissection 2 ![P, Q] ![g, h] K K' ↔
      (IsDissection P Q K ∧ IsDissection (g '' P) (h '' Q) K') := by
  constructor
  · rintro ⟨hp, hu, hd, hu', hd'⟩
    have hP : IsPiece P := by simpa using hp 0
    have hQ : IsPiece Q := by simpa using hp 1
    refine ⟨⟨hP, hQ, ?_, ?_⟩, ⟨hP.image g, hQ.image h, ?_, ?_⟩⟩
    · rw [← hu]; ext; simp [Fin.exists_fin_two]
    · simpa using hd (show (0 : Fin 2) ≠ 1 by decide)
    · rw [← hu']; ext; simp [Fin.exists_fin_two]
    · simpa using hd' (show (0 : Fin 2) ≠ 1 by decide)
  · rintro ⟨⟨hP, hQ, hu, hd⟩, ⟨-, -, hu', hd'⟩⟩
    refine ⟨fun i => ?_, ?_, ?_, ?_, ?_⟩
    · fin_cases i
      · simpa using hP
      · simpa using hQ
    · rw [← hu]; ext; simp [Fin.exists_fin_two]
    · intro i j hij
      fin_cases i <;> fin_cases j
      · exact absurd rfl hij
      · simpa using hd
      · simpa using hd.symm
      · exact absurd rfl hij
    · rw [← hu']; ext; simp [Fin.exists_fin_two]
    · intro i j hij
      fin_cases i <;> fin_cases j
      · exact absurd rfl hij
      · simpa using hd'
      · simpa using hd'.symm
      · exact absurd rfl hij

/-- Definition 4 (d): the closed sector with apex `x`, first bounding direction `α` and
opening `t` (radians): `{x + r (cos θ, sin θ) : r ≥ 0, α ≤ θ ≤ α + t}`. -/
noncomputable def sector (x : ℂ) (α t : ℝ) : Set ℂ :=
  {z | ∃ r : ℝ, 0 ≤ r ∧ ∃ θ ∈ Icc α (α + t), z = x + r * exp (θ * I)}

/-- Definition 4 (d): the closed reflex sector, the closure of the complement of a sector. -/
noncomputable def reflexSector (x : ℂ) (α t : ℝ) : Set ℂ := closure (sector x α t)ᶜ

/-- Section 2: `X` and `Y` coincide near `x`. -/
def CoincideNear (X Y : Set ℂ) (x : ℂ) : Prop := ∃ ρ > 0, X ∩ ball x ρ = Y ∩ ball x ρ

/-- Definition 4 (e): `x` is a full corner of angle `t` of `X` (with `0 < t < π`, as
Definition 4 (d) requires). -/
def IsFullCorner (X : Set ℂ) (x : ℂ) (t : ℝ) : Prop :=
  0 < t ∧ t < π ∧ ∃ α, CoincideNear X (sector x α t) x

/-! ## Lemma 6 -/

/-- **Lemma 6.** If `P`, `Q` have disjoint interiors and `Q = closure (interior Q)`, then
`interior P` and `Q` are disjoint. -/
theorem lemma_6 {X : Type*} [TopologicalSpace X] {P Q : Set X}
    (hPQ : Disjoint (interior P) (interior Q)) (hQ : Q = closure (interior Q)) :
    Disjoint (interior P) Q := by
  rw [hQ]
  exact hPQ.closure_right isOpen_interior

/-! ## Lemma 7 -/

/-- A disjoint union (sigma type) of locally connected spaces is locally connected. -/
theorem locallyConnectedSpace_sigma {ι : Type*} {σ : ι → Type*} [∀ i, TopologicalSpace (σ i)]
    [∀ i, LocallyConnectedSpace (σ i)] : LocallyConnectedSpace (Sigma σ) := by
  rw [locallyConnectedSpace_iff_connected_subsets]
  rintro ⟨i, a⟩ U hU
  rw [Sigma.nhds_mk] at hU
  obtain ⟨V, hV, hVc, hVU⟩ :=
    (locallyConnectedSpace_iff_connected_subsets.1 inferInstance) a _ (Filter.mem_map.1 hU)
  refine ⟨Sigma.mk i '' V, ?_, hVc.image _ continuous_sigmaMk.continuousOn,
    image_subset_iff.2 hVU⟩
  rw [Sigma.nhds_mk]
  exact Filter.image_mem_map hV

/-- **Lemma 7, first sentence.** A finite union of closed, locally connected subsets of a
topological space is locally connected (each with the subspace topology). -/
theorem lemma_7 {X ι : Type*} [TopologicalSpace X] [Finite ι] (Y : ι → Set X)
    (hcl : ∀ i, IsClosed (Y i)) (hlc : ∀ i, LocallyConnectedSpace (Y i)) :
    LocallyConnectedSpace (⋃ i, Y i) := by
  let f : (Σ i, Y i) → (⋃ i, Y i) := fun p => ⟨p.2.1, mem_iUnion.2 ⟨p.1, p.2.2⟩⟩
  have hf : Continuous f := by
    refine continuous_sigma fun i => ?_
    exact Continuous.subtype_mk continuous_subtype_val _
  have hsurj : Function.Surjective f := by
    rintro ⟨x, hx⟩
    obtain ⟨i, hi⟩ := mem_iUnion.1 hx
    exact ⟨⟨i, ⟨x, hi⟩⟩, rfl⟩
  have hclosed : IsClosedMap f := by
    intro C hC
    have himg : f '' C =
        ⋃ i, (Subtype.val ⁻¹' (Subtype.val '' ((fun y : Y i => (⟨i, y⟩ : Σ j, Y j)) ⁻¹' C)) :
          Set (⋃ i, Y i)) := by
      ext ⟨x, hx⟩
      simp only [mem_image, mem_iUnion, mem_preimage]
      constructor
      · rintro ⟨⟨i, y⟩, hyC, hxy⟩
        exact ⟨i, y, hyC, congrArg Subtype.val hxy⟩
      · rintro ⟨i, y, hyC, rfl⟩
        exact ⟨⟨i, y⟩, hyC, rfl⟩
    rw [himg]
    refine isClosed_iUnion_of_finite fun i => ?_
    refine IsClosed.preimage continuous_subtype_val ?_
    exact (hcl i).isClosedMap_subtype_val _ (hC.preimage continuous_sigmaMk)
  have hco : IsCoinducing f := by
    rw [isCoinducing_iff_isClosed]
    intro s
    refine ⟨fun hs => ?_, fun hs => hs.preimage hf⟩
    have h1 := hclosed _ hs
    rwa [image_preimage_eq s hsurj] at h1
  have := locallyConnectedSpace_sigma (σ := fun i => Y i)
  exact hco.locallyConnectedSpace

/-- Section 2: an *arc* is a homeomorphic image of `[0,1]`. -/
def IsArc (A : Set ℂ) : Prop := Nonempty (A ≃ₜ Icc (0 : ℝ) 1)

/-- A *simple closed curve* is a homeomorphic image of the unit circle. -/
def IsSimpleClosedCurve (A : Set ℂ) : Prop := Nonempty (A ≃ₜ Circle)

theorem IsArc.isClosed {A : Set ℂ} (h : IsArc A) : IsClosed A := by
  obtain ⟨e⟩ := h
  have : CompactSpace A := e.symm.compactSpace
  exact (isCompact_iff_compactSpace.2 this).isClosed

theorem IsArc.locallyConnectedSpace {A : Set ℂ} (h : IsArc A) : LocallyConnectedSpace A := by
  obtain ⟨e⟩ := h
  have := (convex_Icc (0 : ℝ) 1).locallyPathConnectedSpace
  exact e.locallyConnectedSpace

theorem IsSimpleClosedCurve.isClosed {A : Set ℂ} (h : IsSimpleClosedCurve A) : IsClosed A := by
  obtain ⟨e⟩ := h
  have : CompactSpace A := e.symm.compactSpace
  exact (isCompact_iff_compactSpace.2 this).isClosed

theorem IsSimpleClosedCurve.locallyConnectedSpace {A : Set ℂ} (h : IsSimpleClosedCurve A) :
    LocallyConnectedSpace A := by
  obtain ⟨e⟩ := h
  have : LocallyPathConnectedSpace (AddCircle (2 * Real.pi)) :=
    inferInstanceAs (LocallyPathConnectedSpace
      (Quotient (QuotientAddGroup.leftRel (AddSubgroup.zmultiples (2 * Real.pi)))))
  have : LocallyPathConnectedSpace Circle := AddCircle.homeomorphCircle'.locallyPathConnectedSpace
  exact e.locallyConnectedSpace

/-- **Lemma 7, second sentence.** A finite union of arcs and simple closed curves is locally
connected. -/
theorem lemma_7_curves {ι : Type*} [Finite ι] (Y : ι → Set ℂ)
    (hY : ∀ i, IsArc (Y i) ∨ IsSimpleClosedCurve (Y i)) : LocallyConnectedSpace (⋃ i, Y i) := by
  refine lemma_7 Y (fun i => ?_) (fun i => ?_)
  · rcases hY i with h | h
    · exact h.isClosed
    · exact h.isClosed
  · rcases hY i with h | h
    · exact h.locallyConnectedSpace
    · exact h.locallyConnectedSpace

/-! ## Lemma 13 (b) -/

/-- Isometries of the plane preserve area. -/
theorem volume_image_isometry (g : ℂ ≃ᵢ ℂ) (S : Set ℂ) : volume (g '' S) = volume S := by
  rw [← InnerProductSpace.euclideanHausdorffMeasure_eq_volume]
  exact g.isometry.euclideanHausdorffMeasure_image S

/-- Area of a union of closed sets with pairwise disjoint interiors and null boundaries. -/
theorem volume_iUnion_eq_sum {k : ℕ} (P : Fin k → Set ℂ) (hcl : ∀ i, IsClosed (P i))
    (hd : Pairwise fun i j => Disjoint (interior (P i)) (interior (P j)))
    (hb : ∀ i, volume (frontier (P i)) = 0) :
    volume (⋃ i, P i) = ∑ i, volume (P i) := by
  have hint : ∀ i, volume (P i) = volume (interior (P i)) := by
    intro i
    refine le_antisymm ?_ (measure_mono interior_subset)
    have h1 : P i = interior (P i) ∪ frontier (P i) := by
      rw [← closure_eq_interior_union_frontier, (hcl i).closure_eq]
    calc volume (P i) = volume (interior (P i) ∪ frontier (P i)) := by rw [← h1]
      _ ≤ volume (interior (P i)) + volume (frontier (P i)) := measure_union_le _ _
      _ = volume (interior (P i)) := by rw [hb i, add_zero]
  refine le_antisymm (measure_iUnion_fintype_le _ _) ?_
  calc ∑ i, volume (P i) = ∑ i, volume (interior (P i)) := by simp_rw [hint]
    _ = volume (⋃ i, interior (P i)) := by
        rw [measure_iUnion hd (fun i => isOpen_interior.measurableSet), tsum_fintype]
    _ ≤ volume (⋃ i, P i) := measure_mono (iUnion_mono fun i => interior_subset)

/-- **Lemma 13 (b).** If the boundaries of all pieces of a `k`-piece dissection of `K` into
`K'` have area zero, then `K` and `K'` have the same area. -/
theorem lemma_13b {k : ℕ} {P : Fin k → Set ℂ} {g : Fin k → ℂ ≃ᵢ ℂ} {K K' : Set ℂ}
    (hd : IsKDissection k P g K K') (hb : ∀ i, volume (frontier (P i)) = 0) :
    volume K = volume K' := by
  have hcl : ∀ i, IsClosed (P i) := fun i => (hd.isPiece i).isCompact.isClosed
  have hcl' : ∀ i, IsClosed (g i '' P i) := fun i => ((hd.isPiece i).image (g i)).isCompact.isClosed
  have hb' : ∀ i, volume (frontier (g i '' P i)) = 0 := by
    intro i
    have : g i '' frontier (P i) = frontier (g i '' P i) := (g i).toHomeomorph.image_frontier _
    rw [← this, volume_image_isometry, hb i]
  rw [← hd.iUnion_eq, ← hd.iUnion_image_eq, volume_iUnion_eq_sum P hcl hd.pairwise_disjoint hb,
    volume_iUnion_eq_sum (fun i => g i '' P i) hcl' hd.pairwise_disjoint_image hb']
  simp_rw [volume_image_isometry]

/-! ## Lemma 17 and sector facts -/

/-- The Euclidean inner product of the plane. -/
def dot (z w : ℂ) : ℝ := z.re * w.re + z.im * w.im

theorem dot_self (z : ℂ) : dot z z = ‖z‖ ^ 2 := by
  rw [Complex.sq_norm, Complex.normSq_apply, dot]

theorem polar_norm {r : ℝ} (hr : 0 ≤ r) (θ : ℝ) : ‖(r : ℂ) * exp (θ * I)‖ = r := by
  rw [norm_mul, Complex.norm_exp_ofReal_mul_I, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg hr, mul_one]

theorem dot_polar (r₁ r₂ θ₁ θ₂ : ℝ) :
    dot ((r₁ : ℂ) * exp (θ₁ * I)) ((r₂ : ℂ) * exp (θ₂ * I)) = r₁ * r₂ * Real.cos (θ₁ - θ₂) := by
  simp only [dot, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im, zero_mul, sub_zero, add_zero]
  rw [Real.cos_sub]
  ring

theorem cos_le_cos_of_abs_le {d t : ℝ} (h : |d| ≤ t) (ht : t ≤ π) : Real.cos t ≤ Real.cos d := by
  rw [← Real.cos_abs d]
  exact Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg d) ht h

/-- Two points of a closed sector of opening `t ≤ π` subtend an angle at most `t` at the apex:
`|z - x| |w - x| cos t ≤ ⟨z - x, w - x⟩`. -/
theorem sector_dot_ge {x z w : ℂ} {α t : ℝ} (ht : t ≤ π) (hz : z ∈ sector x α t)
    (hw : w ∈ sector x α t) : ‖z - x‖ * ‖w - x‖ * Real.cos t ≤ dot (z - x) (w - x) := by
  obtain ⟨r₁, hr₁, θ₁, ⟨h1, h1'⟩, rfl⟩ := hz
  obtain ⟨r₂, hr₂, θ₂, ⟨h2, h2'⟩, rfl⟩ := hw
  simp only [add_sub_cancel_left]
  rw [polar_norm hr₁, polar_norm hr₂, dot_polar]
  have hc : Real.cos t ≤ Real.cos (θ₁ - θ₂) :=
    cos_le_cos_of_abs_le (abs_sub_le_iff.2 ⟨by linarith, by linarith⟩) ht
  exact mul_le_mul_of_nonneg_left hc (mul_nonneg hr₁ hr₂)

theorem neg_one_lt_cos {t : ℝ} (ht : 0 ≤ t) (htπ : t < π) : -1 < Real.cos t := by
  have := Real.cos_lt_cos_of_nonneg_of_le_pi ht le_rfl htπ
  rwa [Real.cos_pi] at this

/-- A closed sector of opening `t < π` contains no pair of opposite vectors. -/
theorem sector_pointed {x w : ℂ} {α t : ℝ} (ht : 0 ≤ t) (htπ : t < π)
    (h₁ : x + w ∈ sector x α t) (h₂ : x - w ∈ sector x α t) : w = 0 := by
  have hb := sector_dot_ge htπ.le h₁ h₂
  have hc := neg_one_lt_cos ht htπ
  simp only [add_sub_cancel_left, sub_sub_cancel_left, norm_neg] at hb
  have hd : dot w (-w) = -‖w‖ ^ 2 := by
    rw [← dot_self]; simp only [dot, Complex.neg_re, Complex.neg_im]; ring
  rw [hd] at hb
  have : ‖w‖ ^ 2 ≤ 0 := by
    by_contra hneg
    push Not at hneg
    have : 0 < ‖w‖ ^ 2 * (1 + Real.cos t) := mul_pos hneg (by linarith)
    nlinarith
  have : ‖w‖ = 0 := by nlinarith [norm_nonneg w]
  exact norm_eq_zero.1 this

/-- **Lemma 17.** Full corners are isolated: if `x` is a full corner of `X`, then no other point
of a disc around `x` is a full corner of `X` of any angle in `(0, π)`.  (The paper assumes `X`
closed; this is not needed.) -/
theorem lemma_17 {X : Set ℂ} {x : ℂ} {t : ℝ} (h : IsFullCorner X x t) :
    ∃ r > 0, ∀ z ∈ ball x r, z ≠ x → ∀ s, ¬ IsFullCorner X z s := by
  obtain ⟨ht0, htπ, α, r, hr, hX⟩ := h
  refine ⟨r, hr, fun z hz hzx s hs => ?_⟩
  obtain ⟨hs0, hsπ, β, ρ, hρ, hXz⟩ := hs
  have hzS' : z ∈ sector z β s := ⟨0, le_rfl, β, ⟨le_rfl, by linarith⟩, by simp⟩
  have hzX : z ∈ X := by
    have h1 : z ∈ sector z β s ∩ ball z ρ := ⟨hzS', mem_ball_self hρ⟩
    rw [← hXz] at h1
    exact h1.1
  have hzS : z ∈ sector x α t := by
    have h1 : z ∈ X ∩ ball x r := ⟨hzX, hz⟩
    rw [hX] at h1
    exact h1.1
  obtain ⟨r₀, hr₀, θ₀, hθ₀, hz₀⟩ := hzS
  have hu0 : z - x ≠ 0 := sub_ne_zero.2 hzx
  have hun : 0 < ‖z - x‖ := norm_pos_iff.2 hu0
  have hur : ‖z - x‖ < r := by rw [← dist_eq_norm]; exact hz
  have hu' : z - x = (r₀ : ℂ) * exp (θ₀ * I) := by rw [hz₀]; ring
  set u := z - x with hu
  set ε : ℝ := min (1 / 2) (min ((r - ‖u‖) / (2 * ‖u‖)) (ρ / (2 * ‖u‖))) with hε
  have hε0 : 0 < ε := by
    refine lt_min (by norm_num) (lt_min ?_ ?_)
    · exact div_pos (by linarith) (by positivity)
    · exact div_pos hρ (by positivity)
  have hε1 : ε ≤ 1 / 2 := min_le_left _ _
  have hε2 : ε * (2 * ‖u‖) ≤ r - ‖u‖ :=
    (le_div_iff₀ (by positivity)).1 (le_trans (min_le_right _ _) (min_le_left _ _))
  have hε3 : ε * (2 * ‖u‖) ≤ ρ :=
    (le_div_iff₀ (by positivity)).1 (le_trans (min_le_right _ _) (min_le_right _ _))
  have key : ∀ c : ℝ, |c| ≤ ε → z + (c : ℂ) * u ∈ sector z β s := by
    intro c hc
    have hc1 : |c| ≤ 1 / 2 := le_trans hc hε1
    have hcl : -(1 / 2) ≤ c ∧ c ≤ 1 / 2 := abs_le.1 hc1
    have hinS : z + (c : ℂ) * u ∈ sector x α t := by
      refine ⟨r₀ * (1 + c), mul_nonneg hr₀ (by linarith), θ₀, hθ₀, ?_⟩
      have e1 : z + (c : ℂ) * u = x + (1 + (c : ℂ)) * u := by rw [hu]; ring
      rw [e1, hu']
      push_cast
      ring
    have hinB : z + (c : ℂ) * u ∈ ball x r := by
      rw [mem_ball, dist_eq_norm]
      have e1 : z + (c : ℂ) * u - x = ((1 + c : ℝ) : ℂ) * u := by rw [hu]; push_cast; ring
      rw [e1, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by linarith)]
      have : c * ‖u‖ ≤ ε * ‖u‖ :=
        mul_le_mul_of_nonneg_right (le_trans (le_abs_self c) hc) (norm_nonneg _)
      nlinarith
    have hinX : z + (c : ℂ) * u ∈ X := by
      have h1 : z + (c : ℂ) * u ∈ sector x α t ∩ ball x r := ⟨hinS, hinB⟩
      rw [← hX] at h1
      exact h1.1
    have hinB' : z + (c : ℂ) * u ∈ ball z ρ := by
      rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_mul, Complex.norm_real,
        Real.norm_eq_abs]
      have : |c| * ‖u‖ ≤ ε * ‖u‖ := mul_le_mul_of_nonneg_right hc (norm_nonneg _)
      nlinarith
    have h1 : z + (c : ℂ) * u ∈ X ∩ ball z ρ := ⟨hinX, hinB'⟩
    rw [hXz] at h1
    exact h1.1
  have hp := key ε (by rw [abs_of_pos hε0])
  have hm := key (-ε) (by rw [abs_neg, abs_of_pos hε0])
  have hm' : z - (ε : ℂ) * u ∈ sector z β s := by
    have : z + ((-ε : ℝ) : ℂ) * u = z - (ε : ℂ) * u := by push_cast; ring
    rwa [this] at hm
  have h0 := sector_pointed hs0.le hsπ hp hm'
  rcases mul_eq_zero.1 h0 with h | h
  · exact hε0.ne' (by exact_mod_cast h)
  · exact hu0 h

/-- A closed sector of opening `t ∈ [0, π)` contained in a closed sector of opening
`s ∈ [0, π]` at the same apex has `t ≤ s`. -/
theorem sector_subset_le {x : ℂ} {α β t s : ℝ} (ht : 0 ≤ t) (htπ : t < π) (hs : 0 ≤ s)
    (hsπ : s ≤ π) (h : sector x α t ⊆ sector x β s) : t ≤ s := by
  have h1 : x + exp (α * I) ∈ sector x α t :=
    ⟨1, zero_le_one, α, ⟨le_rfl, by linarith⟩, by simp⟩
  have h2 : x + exp (((α + t : ℝ) : ℂ) * I) ∈ sector x α t :=
    ⟨1, zero_le_one, α + t, ⟨by linarith, le_rfl⟩, by simp⟩
  have hb := sector_dot_ge hsπ (h h1) (h h2)
  simp only [add_sub_cancel_left, Complex.norm_exp_ofReal_mul_I, one_mul] at hb
  have e : dot (exp (α * I)) (exp (((α + t : ℝ) : ℂ) * I)) = Real.cos t := by
    have := dot_polar 1 1 α (α + t)
    simp only [Complex.ofReal_one, one_mul] at this
    rw [this, show α - (α + t) = -t by ring, Real.cos_neg]
  rw [e] at hb
  by_contra hlt
  push Not at hlt
  have := Real.cos_lt_cos_of_nonneg_of_le_pi hs htπ.le hlt
  linarith

/-- A closed sector of opening `t ∈ (π/2, π)` (in degrees: `t ∈ (90, 180)`) is not contained in
a closed sector of opening `π/2` at the same apex; in particular a full corner of such an angle
does not fit into a corner of a rectangle. -/
theorem obtuse_sector_not_subset_right {x : ℂ} {α β t : ℝ} (ht : π / 2 < t) (htπ : t < π) :
    ¬ sector x α t ⊆ sector x β (π / 2) := by
  intro h
  have := sector_subset_le (by linarith [Real.pi_pos]) htπ (by linarith [Real.pi_pos])
    (by linarith [Real.pi_pos]) h
  linarith

/-- Section 2 (used in Lemma 14): a closed reflex sector at `x` is contained in no closed
half-plane `{z | ⟨z - x, n⟩ ≤ 0}` whose boundary line passes through `x`. -/
theorem reflexSector_not_subset_halfPlane {x n : ℂ} {α t : ℝ} (ht : 0 ≤ t) (htπ : t < π)
    (hn : n ≠ 0) : ¬ reflexSector x α t ⊆ {z | dot (z - x) n ≤ 0} := by
  intro hsub
  have hin : ∀ z, 0 < dot (z - x) n → z ∈ sector x α t := by
    intro z hz
    by_contra hzS
    have h1 : z ∈ reflexSector x α t := subset_closure hzS
    have h2 := hsub h1
    simp only [mem_ofPred_eq] at h2
    linarith
  set c := Real.cos t with hcdef
  have hc : -1 < c := neg_one_lt_cos ht htπ
  have hc1 : c ≤ 1 := Real.cos_le_one t
  set M : ℝ := 2 / (1 + c) with hMdef
  have hM : M * (1 + c) = 2 := by rw [hMdef, div_mul_cancel₀ _ (by linarith : (1 + c) ≠ 0)]
  have hM0 : 0 < M := by rw [hMdef]; exact div_pos two_pos (by linarith)
  have hn2 : 0 < n.re ^ 2 + n.im ^ 2 := by
    rcases (ne_or_eq n.re 0) with h | h
    · positivity
    · have : n.im ≠ 0 := fun h' => hn (Complex.ext h h')
      positivity
  have hpd : dot (n * (1 + M * I)) n = n.re ^ 2 + n.im ^ 2 := by
    simp only [dot, Complex.mul_re, Complex.mul_im, Complex.add_re,
      Complex.add_im, Complex.one_re, Complex.one_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im]
    ring
  have hqd : dot (n * (1 - M * I)) n = n.re ^ 2 + n.im ^ 2 := by
    simp only [dot, Complex.mul_re, Complex.mul_im, Complex.sub_re,
      Complex.sub_im, Complex.one_re, Complex.one_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im]
    ring
  have hp : x + n * (1 + M * I) ∈ sector x α t := hin _ (by rw [add_sub_cancel_left, hpd]; exact hn2)
  have hq : x + n * (1 - M * I) ∈ sector x α t := hin _ (by rw [add_sub_cancel_left, hqd]; exact hn2)
  have hb := sector_dot_ge htπ.le hp hq
  simp only [add_sub_cancel_left] at hb
  have hpp : ‖n * (1 + M * I)‖ ^ 2 = (n.re ^ 2 + n.im ^ 2) * (1 + M ^ 2) := by
    rw [← dot_self]
    simp only [dot, Complex.mul_re, Complex.mul_im, Complex.add_re,
      Complex.add_im, Complex.one_re, Complex.one_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im]
    ring
  have hqq : ‖n * (1 - M * I)‖ ^ 2 = (n.re ^ 2 + n.im ^ 2) * (1 + M ^ 2) := by
    rw [← dot_self]
    simp only [dot, Complex.mul_re, Complex.mul_im, Complex.sub_re,
      Complex.sub_im, Complex.one_re, Complex.one_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im]
    ring
  have hnorm : ‖n * (1 - M * I)‖ = ‖n * (1 + M * I)‖ := by
    have h1 := norm_nonneg (n * (1 - M * I))
    have h2 := norm_nonneg (n * (1 + M * I))
    nlinarith
  have hpq : dot (n * (1 + M * I)) (n * (1 - M * I)) = (n.re ^ 2 + n.im ^ 2) * (1 - M ^ 2) := by
    simp only [dot, Complex.mul_re, Complex.mul_im, Complex.add_re,
      Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.one_re, Complex.one_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
    ring
  rw [hnorm, ← sq, hpp, hpq] at hb
  have h3 : (1 + M ^ 2) * c ≤ 1 - M ^ 2 := by
    by_contra h4
    push Not at h4
    have := mul_lt_mul_of_pos_left h4 hn2
    nlinarith
  nlinarith

/-- A closed sector of opening `t ≤ π` lies in the cone around its bisector:
`|z - x| cos (t/2) ≤ ⟨z - x, e(α + t/2)⟩`. -/
theorem sector_dot_bisector {x z : ℂ} {α t : ℝ} (htπ : t ≤ π) (hz : z ∈ sector x α t) :
    ‖z - x‖ * Real.cos (t / 2) ≤ dot (z - x) (exp (((α + t / 2 : ℝ) : ℂ) * I)) := by
  obtain ⟨r, hr, θ, ⟨h1, h1'⟩, rfl⟩ := hz
  simp only [add_sub_cancel_left]
  have := dot_polar r 1 θ (α + t / 2)
  simp only [Complex.ofReal_one, one_mul, mul_one] at this
  rw [this, polar_norm hr]
  have hc : Real.cos (t / 2) ≤ Real.cos (θ - (α + t / 2)) :=
    cos_le_cos_of_abs_le (abs_sub_le_iff.2 ⟨by linarith, by linarith⟩) (by linarith [Real.pi_pos])
  exact mul_le_mul_of_nonneg_left hc hr

/-- The open set of points outside the bisector cone lies in the interior of the reflex
sector. -/
theorem subset_interior_reflexSector {x : ℂ} {α t : ℝ} (htπ : t ≤ π) :
    {z | dot (z - x) (exp (((α + t / 2 : ℝ) : ℂ) * I)) < ‖z - x‖ * Real.cos (t / 2)} ⊆
      interior (reflexSector x α t) := by
  apply interior_maximal
  · intro z hz
    apply subset_closure
    intro hzS
    have := sector_dot_bisector htπ hzS
    simp only [mem_ofPred_eq] at hz
    linarith
  · apply isOpen_lt
    · simp only [dot]; fun_prop
    · fun_prop

/-- Used in Lemma 16 (d): two closed reflex sectors at the same point have intersecting
interiors. -/
theorem reflexSector_interiors_meet {x : ℂ} {α₁ α₂ t₁ t₂ : ℝ} (h₁ : 0 ≤ t₁) (h₁' : t₁ < π)
    (h₂ : 0 ≤ t₂) (h₂' : t₂ < π) :
    (interior (reflexSector x α₁ t₁) ∩ interior (reflexSector x α₂ t₂)).Nonempty := by
  set m₁ := exp (((α₁ + t₁ / 2 : ℝ) : ℂ) * I) with hm₁def
  set m₂ := exp (((α₂ + t₂ / 2 : ℝ) : ℂ) * I) with hm₂def
  have hm₁ : m₁.re ^ 2 + m₁.im ^ 2 = 1 := by
    rw [hm₁def, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im, add_comm]
    exact Real.sin_sq_add_cos_sq _
  have hm₂ : m₂.re ^ 2 + m₂.im ^ 2 = 1 := by
    rw [hm₂def, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im, add_comm]
    exact Real.sin_sq_add_cos_sq _
  have hc₁ : 0 < Real.cos (t₁ / 2) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith⟩
  have hc₂ : 0 < Real.cos (t₂ / 2) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith⟩
  obtain ⟨d, hd0, hd₁, hd₂⟩ : ∃ d : ℂ, d ≠ 0 ∧ dot d m₁ ≤ 0 ∧ dot d m₂ ≤ 0 := by
    by_cases hs : m₁ + m₂ = 0
    · have hre : m₂.re = -m₁.re := by
        have := congrArg Complex.re hs
        simp only [Complex.add_re, Complex.zero_re] at this
        linarith
      have him : m₂.im = -m₁.im := by
        have := congrArg Complex.im hs
        simp only [Complex.add_im, Complex.zero_im] at this
        linarith
      refine ⟨m₁ * I, ?_, ?_, ?_⟩
      · intro h0
        have h' := congrArg Complex.re h0
        have h'' := congrArg Complex.im h0
        simp only [Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im, Complex.zero_re,
          Complex.zero_im] at h' h''
        nlinarith
      · simp only [dot, Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im]; nlinarith
      · simp only [dot, Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im, hre, him]
        nlinarith
    · refine ⟨-(m₁ + m₂), neg_ne_zero.2 hs, ?_, ?_⟩
      · simp only [dot, Complex.neg_re, Complex.neg_im, Complex.add_re, Complex.add_im]
        nlinarith [sq_nonneg (m₁.re + m₂.re), sq_nonneg (m₁.im + m₂.im)]
      · simp only [dot, Complex.neg_re, Complex.neg_im, Complex.add_re, Complex.add_im]
        nlinarith [sq_nonneg (m₁.re + m₂.re), sq_nonneg (m₁.im + m₂.im)]
  have hdn : 0 < ‖d‖ := norm_pos_iff.2 hd0
  refine ⟨x + d, subset_interior_reflexSector h₁'.le ?_,
    subset_interior_reflexSector h₂'.le ?_⟩
  · simp only [mem_ofPred_eq, add_sub_cancel_left]
    exact lt_of_le_of_lt hd₁ (mul_pos hdn hc₁)
  · simp only [mem_ofPred_eq, add_sub_cancel_left]
    exact lt_of_le_of_lt hd₂ (mul_pos hdn hc₂)

/-! ## Lemma 19 -/

/-- Key step of Lemma 19.  `P ∪ Q = K`, disjoint interiors, `P = closure (interior P)`,
`interior Q` and `Kᶜ` preconnected.  If `x₀ ∉ K`, `y ∉ P` and `y` is not in the component of
`Pᶜ` containing `x₀`, then `interior Q` is the component of `Pᶜ` containing `y`. -/
theorem hole_key {X : Type*} [TopologicalSpace X] [LocallyConnectedSpace X]
    {K P Q : Set X} (hK : P ∪ Q = K) (hdisj : Disjoint (interior P) (interior Q))
    (hP : P = closure (interior P)) (hQc : IsPreconnected (interior Q))
    (hKc : IsPreconnected Kᶜ) {x₀ y : X} (hx₀ : x₀ ∉ K) (hy : y ∉ P)
    (hyx : y ∉ connectedComponentIn Pᶜ x₀) :
    interior Q = connectedComponentIn Pᶜ y := by
  have hPclosed : IsClosed P := by rw [hP]; exact isClosed_closure
  have hKP : Kᶜ ⊆ Pᶜ := compl_subset_compl.2 (hK ▸ subset_union_left)
  have hx₀P : x₀ ∈ Pᶜ := hKP hx₀
  have hKC : Kᶜ ⊆ connectedComponentIn Pᶜ x₀ := hKc.subset_connectedComponentIn hx₀ hKP
  have hUP : connectedComponentIn Pᶜ y ⊆ Pᶜ := connectedComponentIn_subset _ _
  have hUK : connectedComponentIn Pᶜ y ⊆ K := by
    intro z hz
    by_contra hzK
    have h1 : z ∈ connectedComponentIn Pᶜ x₀ := hKC hzK
    have e1 := connectedComponentIn_eq h1
    have e2 := connectedComponentIn_eq hz
    apply hyx
    rw [e1, ← e2]
    exact mem_connectedComponentIn hy
  have hUQ : connectedComponentIn Pᶜ y ⊆ Q := fun z hz => by
    have hzK := hUK hz
    rw [← hK] at hzK
    exact hzK.resolve_left (hUP hz)
  have hUo : IsOpen (connectedComponentIn Pᶜ y) := hPclosed.isOpen_compl.connectedComponentIn
  have hUi : connectedComponentIn Pᶜ y ⊆ interior Q := interior_maximal hUQ hUo
  have hQP : interior Q ⊆ Pᶜ := by
    have hd := lemma_6 hdisj.symm hP
    exact fun z hz hzP => (Set.disjoint_left.1 hd) hz hzP
  have hyU : y ∈ connectedComponentIn Pᶜ y := mem_connectedComponentIn hy
  exact subset_antisymm (hQc.subset_connectedComponentIn (hUi hyU) hQP) hUi

/-- Lemma 19 in a locally connected, proper, noncompact metric space `X`; `g`, `h` are
isometric bijections of `X`. -/
theorem lemma_19_general {X : Type*} [MetricSpace X] [LocallyConnectedSpace X] [ProperSpace X]
    [NoncompactSpace X] {K K' P Q : Set X} (g h : X ≃ᵢ X)
    (hKcpt : IsCompact K) (hKc : IsConnected Kᶜ) (hK'c : IsConnected K'ᶜ)
    (hPeq : P = closure (interior P))
    (hQcpt : IsCompact Q) (hQeq : Q = closure (interior Q)) (hQconn : IsPreconnected (interior Q))
    (hK : P ∪ Q = K) (hdisj : Disjoint (interior P) (interior Q))
    (hK' : g '' P ∪ h '' Q = K')
    (hdisj' : Disjoint (interior (g '' P)) (interior (h '' Q)))
    (hPc : ¬ IsConnected Pᶜ) :
    K' = g '' K := by
  obtain ⟨x₀, hx₀⟩ := hKc.nonempty
  have hKP : Kᶜ ⊆ Pᶜ := compl_subset_compl.2 (hK ▸ subset_union_left)
  have hx₀P : x₀ ∈ Pᶜ := hKP hx₀
  have hex : ∃ y, y ∉ P ∧ y ∉ connectedComponentIn Pᶜ x₀ := by
    by_contra hcon
    push Not at hcon
    apply hPc
    have hall : connectedComponentIn Pᶜ x₀ = Pᶜ :=
      subset_antisymm (connectedComponentIn_subset _ _) (fun y hy => hcon y hy)
    rw [← hall]
    exact isConnected_connectedComponentIn_iff.2 hx₀P
  obtain ⟨y, hyP, hyx⟩ := hex
  have hU : interior Q = connectedComponentIn Pᶜ y :=
    hole_key hK hdisj hPeq hQconn hKc.isPreconnected hx₀ hyP hyx
  have hgP : (g '' P)ᶜ = g '' Pᶜ := (image_compl_eq g.bijective).symm
  have himg : ∀ z ∈ Pᶜ,
      g '' connectedComponentIn Pᶜ z = connectedComponentIn (g '' P)ᶜ (g z) := by
    intro z hz
    rw [hgP]
    exact g.toHomeomorph.image_connectedComponentIn hz
  have hP' : g '' P = closure (interior (g '' P)) := by
    have h1 : g '' interior P = interior (g '' P) := g.toHomeomorph.image_interior P
    have h2 : g '' closure (interior P) = closure (g '' interior P) :=
      g.toHomeomorph.image_closure (interior P)
    rw [← h1, ← h2, ← hPeq]
  have hintQ' : h '' interior Q = interior (h '' Q) := h.toHomeomorph.image_interior Q
  have hQ'pre : IsPreconnected (interior (h '' Q)) := by
    rw [← hintQ']
    exact hQconn.image _ h.continuous.continuousOn
  obtain ⟨x₀', hx₀'⟩ := hK'c.nonempty
  have hgy : g y ∉ g '' P := fun hmem => hyP ((g.injective.mem_set_image).1 hmem)
  have hgx₀ : g x₀ ∉ g '' P := fun hmem => hx₀P ((g.injective.mem_set_image).1 hmem)
  by_cases hc : g y ∈ connectedComponentIn (g '' P)ᶜ x₀'
  · exfalso
    have hgx : g x₀ ∉ connectedComponentIn (g '' P)ᶜ x₀' := by
      intro hmem
      have e1 := connectedComponentIn_eq hmem
      have e2 := connectedComponentIn_eq hc
      have hy' : g y ∈ connectedComponentIn (g '' P)ᶜ (g x₀) := by
        rw [← e1, e2]
        exact mem_connectedComponentIn hgy
      rw [← himg x₀ hx₀P] at hy'
      exact hyx ((g.injective.mem_set_image).1 hy')
    have key := hole_key hK' hdisj' hP' hQ'pre hK'c.isPreconnected hx₀' hgx₀ hgx
    rw [← himg x₀ hx₀P] at key
    have hb1 : Bornology.IsBounded (interior (h '' Q)) :=
      (hQcpt.image h.continuous).isBounded.subset interior_subset
    have hb2 : Bornology.IsBounded (g '' Kᶜ) := by
      refine hb1.subset ?_
      rw [key]
      exact image_mono (hKc.isPreconnected.subset_connectedComponentIn hx₀ hKP)
    have hb3 : Bornology.IsBounded (g '' K ∪ g '' Kᶜ) :=
      (hKcpt.image g.continuous).isBounded.union hb2
    rw [← image_union, union_compl_self, image_univ, g.surjective.range_eq] at hb3
    exact noncompact_univ X (isCompact_of_isClosed_isBounded isClosed_univ hb3)
  · have key := hole_key hK' hdisj' hP' hQ'pre hK'c.isPreconnected hx₀' hgy hc
    rw [← himg y hyP, ← hU] at key
    have hQQ : h '' Q = g '' Q := by
      have h3 : h '' closure (interior Q) = closure (h '' interior Q) :=
        h.toHomeomorph.image_closure (interior Q)
      have h4 : g '' closure (interior Q) = closure (g '' interior Q) :=
        g.toHomeomorph.image_closure (interior Q)
      rw [← hQeq] at h3 h4
      rw [h3, h4, hintQ', key]
    rw [← hK', hQQ, ← image_union, hK]

/-- **Lemma 19.** Let `K`, `K'` be compact sets with connected complements, `P`, `Q` pieces
forming a dissection of `K`, and `g`, `h` isometries such that `g(P)`, `h(Q)` form a dissection
of `K'`.  If `ℂ \ P` is not connected, then `K' = g(K)`. -/
theorem lemma_19 {K K' P Q : Set ℂ} (g h : ℂ ≃ᵢ ℂ)
    (hKcpt : IsCompact K) (hK'cpt : IsCompact K')
    (hKc : IsConnected Kᶜ) (hK'c : IsConnected K'ᶜ)
    (hd : IsDissection P Q K) (hd' : IsDissection (g '' P) (h '' Q) K')
    (hPc : ¬ IsConnected Pᶜ) :
    K' = g '' K := by
  have _ := hK'cpt
  exact lemma_19_general g h hKcpt hKc hK'c hd.pieceP.eq_closure_interior hd.pieceQ.isCompact
    hd.pieceQ.eq_closure_interior hd.pieceQ.isConnected_interior.isPreconnected hd.union_eq
    hd.disjoint_interior hd'.union_eq hd'.disjoint_interior hPc

/-! ## Example 23 -/

namespace Example23

/-- The convex hexagon with vertices `(0,0), (1,0), (2,1), (2,2), (1,2), (0,1)`, as the
intersection of the six closed half-planes bounded by the lines through consecutive
vertices. -/
def K : Set ℂ :=
  {z | 0 ≤ z.re ∧ z.re ≤ 2 ∧ 0 ≤ z.im ∧ z.im ≤ 2 ∧ z.re - z.im ≤ 1 ∧ z.im - z.re ≤ 1}

/-- The quadrilateral with vertices `(0,0), (1,0), (2,1), (0,1)`. -/
def P : Set ℂ := {z | 0 ≤ z.re ∧ 0 ≤ z.im ∧ z.im ≤ 1 ∧ z.re - z.im ≤ 1}

/-- The quadrilateral with vertices `(0,1), (2,1), (2,2), (1,2)`. -/
def Q : Set ℂ := {z | z.re ≤ 2 ∧ 1 ≤ z.im ∧ z.im ≤ 2 ∧ z.im - z.re ≤ 1}

/-- The quadrilateral with vertices `(1,0), (3,0), (3,1), (2,1)`. -/
def Q' : Set ℂ := {z | z.re ≤ 3 ∧ 0 ≤ z.im ∧ z.im ≤ 1 ∧ 1 ≤ z.re - z.im}

/-- The rectangle `[0,3] × [0,1]`. -/
def R : Set ℂ := {z | 0 ≤ z.re ∧ z.re ≤ 3 ∧ 0 ≤ z.im ∧ z.im ≤ 1}

/-- The translation by `(1,-1)`. -/
noncomputable def g : ℂ ≃ᵢ ℂ := IsometryEquiv.addRight (1 - I)

theorem mem_K {z : ℂ} : z ∈ K ↔
    0 ≤ z.re ∧ z.re ≤ 2 ∧ 0 ≤ z.im ∧ z.im ≤ 2 ∧ z.re - z.im ≤ 1 ∧ z.im - z.re ≤ 1 := Iff.rfl
theorem mem_P {z : ℂ} : z ∈ P ↔ 0 ≤ z.re ∧ 0 ≤ z.im ∧ z.im ≤ 1 ∧ z.re - z.im ≤ 1 := Iff.rfl
theorem mem_Q {z : ℂ} : z ∈ Q ↔ z.re ≤ 2 ∧ 1 ≤ z.im ∧ z.im ≤ 2 ∧ z.im - z.re ≤ 1 := Iff.rfl
theorem mem_Q' {z : ℂ} : z ∈ Q' ↔ z.re ≤ 3 ∧ 0 ≤ z.im ∧ z.im ≤ 1 ∧ 1 ≤ z.re - z.im := Iff.rfl
theorem mem_R {z : ℂ} : z ∈ R ↔ 0 ≤ z.re ∧ z.re ≤ 3 ∧ 0 ≤ z.im ∧ z.im ≤ 1 := Iff.rfl

/-- The cut along `y = 1`: `P = K ∩ {y ≤ 1}` and `Q = K ∩ {y ≥ 1}`. -/
theorem P_eq : P = K ∩ {z | z.im ≤ 1} := by
  ext z
  simp only [mem_inter_iff, mem_P, mem_K, mem_ofPred_eq]
  constructor
  · rintro ⟨h1, h2, h3, h4⟩; refine ⟨⟨h1, ?_, h2, ?_, h4, ?_⟩, h3⟩ <;> linarith
  · rintro ⟨⟨h1, -, h2, -, h4, -⟩, h3⟩; exact ⟨h1, h2, h3, h4⟩

theorem Q_eq : Q = K ∩ {z | 1 ≤ z.im} := by
  ext z
  simp only [mem_inter_iff, mem_Q, mem_K, mem_ofPred_eq]
  constructor
  · rintro ⟨h1, h2, h3, h4⟩; refine ⟨⟨?_, h1, ?_, h3, ?_, h4⟩, h2⟩ <;> linarith
  · rintro ⟨⟨-, h1, -, h3, -, h4⟩, h2⟩; exact ⟨h1, h2, h3, h4⟩

theorem union_PQ : P ∪ Q = K := by
  rw [P_eq, Q_eq, ← inter_union_distrib_left]
  ext z
  simp only [mem_inter_iff, mem_union, mem_ofPred_eq]
  constructor
  · exact fun h => h.1
  · intro h; exact ⟨h, le_total z.im 1⟩

/-- The translated piece: `g(Q) = Q'`. -/
theorem image_Q : g '' Q = Q' := by
  ext z
  constructor
  · rintro ⟨w, hw, rfl⟩
    rw [mem_Q] at hw
    obtain ⟨h1, h2, h3, h4⟩ := hw
    simp only [g, IsometryEquiv.addRight_apply, mem_Q', Complex.add_re, Complex.add_im,
      Complex.sub_re, Complex.sub_im, Complex.one_re, Complex.one_im, Complex.I_re,
      Complex.I_im]
    refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith
  · intro hz
    rw [mem_Q'] at hz
    obtain ⟨h1, h2, h3, h4⟩ := hz
    refine ⟨z - (1 - I), ?_, ?_⟩
    · simp only [mem_Q, Complex.sub_re, Complex.sub_im, Complex.one_re, Complex.one_im,
        Complex.I_re, Complex.I_im]
      refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith
    · simp [g]

/-- `P ∪ (Q + (1,-1))` is the rectangle `[0,3] × [0,1]`. -/
theorem union_PQ' : P ∪ Q' = R := by
  ext z
  simp only [mem_union, mem_P, mem_Q', mem_R]
  constructor
  · rintro (⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩)
    · refine ⟨h1, ?_, h2, h3⟩; linarith
    · refine ⟨?_, h1, h2, h3⟩; linarith
  · rintro ⟨h1, h2, h3, h4⟩
    by_cases h : z.re - z.im ≤ 1
    · exact Or.inl ⟨h1, h3, h4, h⟩
    · exact Or.inr ⟨h2, h3, h4, by linarith⟩

theorem lt_of_mem_interior {S : Set ℂ} {a b c : ℝ} (hab : 0 < a ^ 2 + b ^ 2)
    (hS : ∀ z ∈ S, a * z.re + b * z.im ≤ c) {z : ℂ} (hz : z ∈ interior S) :
    a * z.re + b * z.im < c := by
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 isOpen_interior z hz
  set δ := ε / (2 * (|a| + |b| + 1)) with hδ
  have hδ0 : 0 < δ := by positivity
  have hw : z + ⟨δ * a, δ * b⟩ ∈ ball z ε := by
    rw [mem_ball, dist_eq_norm, add_sub_cancel_left]
    have h1 : ‖(⟨δ * a, δ * b⟩ : ℂ)‖ ≤ |δ * a| + |δ * b| := Complex.norm_le_abs_re_add_abs_im _
    have h2 : |δ * a| + |δ * b| = δ * (|a| + |b|) := by
      rw [abs_mul, abs_mul, abs_of_pos hδ0]; ring
    have h3 : δ * (|a| + |b|) < ε := by
      rw [hδ, div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
      have : 0 ≤ |a| + |b| := by positivity
      nlinarith
    linarith
  have h := hS _ (interior_subset (hball hw))
  simp only [Complex.add_re, Complex.add_im] at h
  nlinarith [mul_pos hδ0 hab]

theorem interior_nonempty_of {S : Set ℂ} (c : ℂ)
    (h : ∀ z : ℂ, |z.re - c.re| < 1 / 4 → |z.im - c.im| < 1 / 4 → z ∈ S) :
    (interior S).Nonempty := by
  refine ⟨c, mem_interior.2 ⟨ball c (1 / 4), fun z hz => h z ?_ ?_, isOpen_ball,
    mem_ball_self (by norm_num)⟩⟩
  · rw [mem_ball, dist_eq_norm] at hz
    have := Complex.abs_re_le_norm (z - c)
    rw [Complex.sub_re] at this
    linarith
  · rw [mem_ball, dist_eq_norm] at hz
    have := Complex.abs_im_le_norm (z - c)
    rw [Complex.sub_im] at this
    linarith

theorem isBounded_of_box {S : Set ℂ} (h : ∀ z ∈ S, |z.re| ≤ 3 ∧ |z.im| ≤ 3) :
    Bornology.IsBounded S := by
  refine (Metric.isBounded_iff_subset_closedBall 0).2 ⟨6, fun z hz => ?_⟩
  rw [mem_closedBall, dist_zero_right]
  have := Complex.norm_le_abs_re_add_abs_im z
  linarith [(h z hz).1, (h z hz).2]

theorem isPiece_of {S : Set ℂ} (hc : Convex ℝ S) (hcl : IsClosed S) (hb : Bornology.IsBounded S)
    (hi : (interior S).Nonempty) : IsPiece S :=
  ⟨Metric.isCompact_of_isClosed_isBounded hcl hb,
    by rw [hc.closure_interior_eq_closure_of_nonempty_interior hi, hcl.closure_eq],
    hc.interior.isConnected hi⟩

theorem isPiece_P : IsPiece P := by
  refine isPiece_of ?_ ?_ ?_ ?_
  · intro x hx y hy s t hs ht hst
    rw [mem_P] at hx hy ⊢
    obtain ⟨h1, h2, h3, h4⟩ := hx
    obtain ⟨k1, k2, k3, k4⟩ := hy
    simp only [Complex.add_re, Complex.add_im, Complex.smul_re, Complex.smul_im, smul_eq_mul]
    refine ⟨?_, ?_, ?_, ?_⟩ <;>
      nlinarith [mul_nonneg hs h1, mul_nonneg ht k1, mul_nonneg hs h2, mul_nonneg ht k2,
        mul_nonneg hs (sub_nonneg.2 h3), mul_nonneg ht (sub_nonneg.2 k3),
        mul_nonneg hs (sub_nonneg.2 h4), mul_nonneg ht (sub_nonneg.2 k4)]
  · simp only [P, ofPred_and]
    exact (isClosed_le (by fun_prop) (by fun_prop)).inter ((isClosed_le (by fun_prop)
      (by fun_prop)).inter ((isClosed_le (by fun_prop) (by fun_prop)).inter
      (isClosed_le (by fun_prop) (by fun_prop))))
  · refine isBounded_of_box fun z hz => ?_
    rw [mem_P] at hz
    obtain ⟨h1, h2, h3, h4⟩ := hz
    exact ⟨abs_le.2 ⟨by linarith, by linarith⟩, abs_le.2 ⟨by linarith, by linarith⟩⟩
  · refine interior_nonempty_of ⟨1 / 2, 1 / 2⟩ fun z h1 h2 => ?_
    rw [abs_lt] at h1 h2
    rw [mem_P]
    obtain ⟨a1, a2⟩ := h1
    obtain ⟨b1, b2⟩ := h2
    refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith

theorem isPiece_Q : IsPiece Q := by
  refine isPiece_of ?_ ?_ ?_ ?_
  · intro x hx y hy s t hs ht hst
    rw [mem_Q] at hx hy ⊢
    obtain ⟨h1, h2, h3, h4⟩ := hx
    obtain ⟨k1, k2, k3, k4⟩ := hy
    simp only [Complex.add_re, Complex.add_im, Complex.smul_re, Complex.smul_im, smul_eq_mul]
    refine ⟨?_, ?_, ?_, ?_⟩ <;>
      nlinarith [mul_nonneg hs (sub_nonneg.2 h1), mul_nonneg ht (sub_nonneg.2 k1),
        mul_nonneg hs (sub_nonneg.2 h2), mul_nonneg ht (sub_nonneg.2 k2),
        mul_nonneg hs (sub_nonneg.2 h3), mul_nonneg ht (sub_nonneg.2 k3),
        mul_nonneg hs (sub_nonneg.2 h4), mul_nonneg ht (sub_nonneg.2 k4)]
  · simp only [Q, ofPred_and]
    exact (isClosed_le (by fun_prop) (by fun_prop)).inter ((isClosed_le (by fun_prop)
      (by fun_prop)).inter ((isClosed_le (by fun_prop) (by fun_prop)).inter
      (isClosed_le (by fun_prop) (by fun_prop))))
  · refine isBounded_of_box fun z hz => ?_
    rw [mem_Q] at hz
    obtain ⟨h1, h2, h3, h4⟩ := hz
    exact ⟨abs_le.2 ⟨by linarith, by linarith⟩, abs_le.2 ⟨by linarith, by linarith⟩⟩
  · refine interior_nonempty_of ⟨3 / 2, 3 / 2⟩ fun z h1 h2 => ?_
    rw [abs_lt] at h1 h2
    rw [mem_Q]
    obtain ⟨a1, a2⟩ := h1
    obtain ⟨b1, b2⟩ := h2
    refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith

theorem isPiece_K : IsPiece K := by
  refine isPiece_of ?_ ?_ ?_ ?_
  · intro x hx y hy s t hs ht hst
    rw [mem_K] at hx hy ⊢
    obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hx
    obtain ⟨k1, k2, k3, k4, k5, k6⟩ := hy
    simp only [Complex.add_re, Complex.add_im, Complex.smul_re, Complex.smul_im, smul_eq_mul]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      nlinarith [mul_nonneg hs (sub_nonneg.2 h1), mul_nonneg ht (sub_nonneg.2 k1),
        mul_nonneg hs (sub_nonneg.2 h2), mul_nonneg ht (sub_nonneg.2 k2),
        mul_nonneg hs (sub_nonneg.2 h3), mul_nonneg ht (sub_nonneg.2 k3),
        mul_nonneg hs (sub_nonneg.2 h4), mul_nonneg ht (sub_nonneg.2 k4),
        mul_nonneg hs (sub_nonneg.2 h5), mul_nonneg ht (sub_nonneg.2 k5),
        mul_nonneg hs (sub_nonneg.2 h6), mul_nonneg ht (sub_nonneg.2 k6)]
  · simp only [K, ofPred_and]
    exact (isClosed_le (by fun_prop) (by fun_prop)).inter ((isClosed_le (by fun_prop)
      (by fun_prop)).inter ((isClosed_le (by fun_prop) (by fun_prop)).inter
      ((isClosed_le (by fun_prop) (by fun_prop)).inter ((isClosed_le (by fun_prop)
      (by fun_prop)).inter (isClosed_le (by fun_prop) (by fun_prop))))))
  · refine isBounded_of_box fun z hz => ?_
    rw [mem_K] at hz
    obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hz
    exact ⟨abs_le.2 ⟨by linarith, by linarith⟩, abs_le.2 ⟨by linarith, by linarith⟩⟩
  · refine interior_nonempty_of ⟨1, 1⟩ fun z h1 h2 => ?_
    rw [abs_lt] at h1 h2
    rw [mem_K]
    obtain ⟨a1, a2⟩ := h1
    obtain ⟨b1, b2⟩ := h2
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> linarith

theorem isPiece_R : IsPiece R := by
  refine isPiece_of ?_ ?_ ?_ ?_
  · intro x hx y hy s t hs ht hst
    rw [mem_R] at hx hy ⊢
    obtain ⟨h1, h2, h3, h4⟩ := hx
    obtain ⟨k1, k2, k3, k4⟩ := hy
    simp only [Complex.add_re, Complex.add_im, Complex.smul_re, Complex.smul_im, smul_eq_mul]
    refine ⟨?_, ?_, ?_, ?_⟩ <;>
      nlinarith [mul_nonneg hs (sub_nonneg.2 h1), mul_nonneg ht (sub_nonneg.2 k1),
        mul_nonneg hs (sub_nonneg.2 h2), mul_nonneg ht (sub_nonneg.2 k2),
        mul_nonneg hs (sub_nonneg.2 h3), mul_nonneg ht (sub_nonneg.2 k3),
        mul_nonneg hs (sub_nonneg.2 h4), mul_nonneg ht (sub_nonneg.2 k4)]
  · simp only [R, ofPred_and]
    exact (isClosed_le (by fun_prop) (by fun_prop)).inter ((isClosed_le (by fun_prop)
      (by fun_prop)).inter ((isClosed_le (by fun_prop) (by fun_prop)).inter
      (isClosed_le (by fun_prop) (by fun_prop))))
  · refine isBounded_of_box fun z hz => ?_
    rw [mem_R] at hz
    obtain ⟨h1, h2, h3, h4⟩ := hz
    exact ⟨abs_le.2 ⟨by linarith, by linarith⟩, abs_le.2 ⟨by linarith, by linarith⟩⟩
  · refine interior_nonempty_of ⟨3 / 2, 1 / 2⟩ fun z h1 h2 => ?_
    rw [abs_lt] at h1 h2
    rw [mem_R]
    obtain ⟨a1, a2⟩ := h1
    obtain ⟨b1, b2⟩ := h2
    refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith

theorem disjoint_interior_PQ : Disjoint (interior P) (interior Q) := by
  rw [Set.disjoint_left]
  intro z hP hQ
  have h1 := lt_of_mem_interior (a := 0) (b := 1) (c := 1) (by norm_num)
    (fun w hw => by rw [mem_P] at hw; linarith [hw.2.2.1]) hP
  have h2 := lt_of_mem_interior (a := 0) (b := -1) (c := -1) (by norm_num)
    (fun w hw => by rw [mem_Q] at hw; linarith [hw.2.1]) hQ
  linarith

theorem disjoint_interior_PQ' : Disjoint (interior P) (interior Q') := by
  rw [Set.disjoint_left]
  intro z hP hQ
  have h1 := lt_of_mem_interior (a := 1) (b := -1) (c := 1) (by norm_num)
    (fun w hw => by rw [mem_P] at hw; linarith [hw.2.2.2]) hP
  have h2 := lt_of_mem_interior (a := -1) (b := 1) (c := -1) (by norm_num)
    (fun w hw => by rw [mem_Q'] at hw; linarith [hw.2.2.2]) hQ
  linarith

/-- **Example 23.**  `P`, `Q` form a dissection of the hexagon `K`, and `P`, `g(Q)` form a
dissection of the rectangle `[0,3] × [0,1]`: a two-piece dissection in the sense of
Convention 5, with the identity and the translation by `(1,-1)`. -/
theorem example_23 :
    IsKDissection 2 ![P, Q] ![IsometryEquiv.refl ℂ, g] K R := by
  rw [isKDissection_two_iff]
  have hPid : (IsometryEquiv.refl ℂ) '' P = P := Set.image_id' P
  rw [hPid, image_Q]
  exact ⟨⟨isPiece_P, isPiece_Q, union_PQ, disjoint_interior_PQ⟩,
    ⟨isPiece_P, image_Q ▸ isPiece_Q.image g, union_PQ', disjoint_interior_PQ'⟩⟩

/-! ### Areas -/

theorem volume_graph_null (f : ℝ → ℝ) (hf : Measurable f) :
    volume {z : ℂ | z.im = f z.re} = 0 := by
  have e : {z : ℂ | z.im = f z.re} =
      Complex.measurableEquivRealProd ⁻¹' {q : ℝ × ℝ | q.2 = f q.1} := by
    ext z; simp
  rw [e, Complex.volume_preserving_equiv_real_prod.measure_preimage_equiv,
    Measure.volume_eq_prod, Measure.prod_apply
      (show MeasurableSet {q : ℝ × ℝ | q.2 = f q.1} from
        measurableSet_eq_fun measurable_snd (hf.comp measurable_fst))]
  simp [Set.preimage]

theorem volume_R : volume R = 3 := by
  have e : R = Complex.measurableEquivRealProd ⁻¹' (Icc (0 : ℝ) 3 ×ˢ Icc (0 : ℝ) 1) := by
    ext z
    simp only [mem_R, mem_preimage, Complex.measurableEquivRealProd_apply, mem_prod, mem_Icc]
    tauto
  rw [e, Complex.volume_preserving_equiv_real_prod.measure_preimage_equiv,
    Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Icc, Real.volume_Icc]
  norm_num

/-- **Example 23, areas**: the hexagon and the rectangle both have area `3`. -/
theorem volume_K_eq_volume_R : volume K = volume R ∧ volume R = 3 := by
  refine ⟨?_, volume_R⟩
  have hQm : MeasurableSet Q := isPiece_Q.isCompact.isClosed.measurableSet
  have hQ'm : MeasurableSet Q' := (image_Q ▸ (isPiece_Q.image g)).isCompact.isClosed.measurableSet
  have hPQ : volume (P ∩ Q) = 0 := by
    refine measure_mono_null (fun z hz => ?_) (volume_graph_null (fun _ => 1) measurable_const)
    obtain ⟨hP, hQ⟩ := hz
    rw [mem_P] at hP
    rw [mem_Q] at hQ
    show z.im = 1
    linarith [hP.2.2.1, hQ.2.1]
  have hPQ' : volume (P ∩ Q') = 0 := by
    refine measure_mono_null (fun z hz => ?_)
      (volume_graph_null (fun x => x - 1) (measurable_id.sub_const 1))
    obtain ⟨hP, hQ⟩ := hz
    rw [mem_P] at hP
    rw [mem_Q'] at hQ
    show z.im = z.re - 1
    linarith [hP.2.2.2, hQ.2.2.2]
  have hQQ' : volume Q' = volume Q := by
    have e : Q' = (fun z => z + (I - 1)) ⁻¹' Q := by
      ext z
      simp only [mem_Q', mem_Q, mem_preimage, Complex.add_re, Complex.add_im, Complex.sub_re,
        Complex.sub_im, Complex.one_re, Complex.one_im, Complex.I_re, Complex.I_im]
      constructor
      · rintro ⟨h1, h2, h3, h4⟩; refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith
      · rintro ⟨h1, h2, h3, h4⟩; refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith
    rw [e, measure_preimage_add_right]
  have h1 := measure_union_add_inter P hQm (μ := volume)
  have h2 := measure_union_add_inter P hQ'm (μ := volume)
  rw [hPQ, add_zero, union_PQ] at h1
  rw [hPQ', add_zero, union_PQ', hQQ'] at h2
  rw [h1, h2]

/-! ### Angles -/

theorem norm_eq_sqrt (z : ℂ) : ‖z‖ = √(z.re ^ 2 + z.im ^ 2) := by
  rw [← Real.sqrt_sq (norm_nonneg z), Complex.sq_norm, Complex.normSq_apply]
  ring_nf

theorem angle_eq_arccos (a p b : ℂ) :
    EuclideanGeometry.angle a p b = Real.arccos (dot (a - p) (b - p) / (‖a - p‖ * ‖b - p‖)) := by
  rw [EuclideanGeometry.angle, InnerProductGeometry.angle, Complex.inner]
  simp only [vsub_eq_sub, dot, Complex.mul_re, Complex.conj_re, Complex.conj_im]
  ring_nf

theorem arccos_three_quarter : Real.arccos (-1 / √2) = 3 * π / 4 := by
  have h2 : √2 * √2 = 2 := Real.mul_self_sqrt (by norm_num)
  have hpos : 0 < √2 := by positivity
  have hc : Real.cos (3 * π / 4) = -1 / √2 := by
    rw [show 3 * π / 4 = π - π / 4 by ring, Real.cos_pi_sub, Real.cos_pi_div_four,
      eq_div_iff hpos.ne']
    nlinarith [h2]
  rw [← hc, Real.arccos_cos (by positivity) (by linarith [Real.pi_pos])]

theorem angle_val {a p b : ℂ} {d A B : ℝ} (hd : dot (a - p) (b - p) = d)
    (hA : (a - p).re ^ 2 + (a - p).im ^ 2 = A) (hB : (b - p).re ^ 2 + (b - p).im ^ 2 = B) :
    EuclideanGeometry.angle a p b = Real.arccos (d / (√A * √B)) := by
  rw [angle_eq_arccos, norm_eq_sqrt, norm_eq_sqrt, hd, hA, hB]

/-- **Example 23, angles**: the interior angles of the hexagon at `(0,0), (1,0), (2,1), (2,2),
(1,2), (0,1)` are `90, 135, 135, 90, 135, 135` degrees (`π/2` and `3π/4`). -/
theorem example_23_angles :
    EuclideanGeometry.angle (⟨0, 1⟩ : ℂ) ⟨0, 0⟩ ⟨1, 0⟩ = π / 2 ∧
    EuclideanGeometry.angle (⟨0, 0⟩ : ℂ) ⟨1, 0⟩ ⟨2, 1⟩ = 3 * π / 4 ∧
    EuclideanGeometry.angle (⟨1, 0⟩ : ℂ) ⟨2, 1⟩ ⟨2, 2⟩ = 3 * π / 4 ∧
    EuclideanGeometry.angle (⟨2, 1⟩ : ℂ) ⟨2, 2⟩ ⟨1, 2⟩ = π / 2 ∧
    EuclideanGeometry.angle (⟨2, 2⟩ : ℂ) ⟨1, 2⟩ ⟨0, 1⟩ = 3 * π / 4 ∧
    EuclideanGeometry.angle (⟨1, 2⟩ : ℂ) ⟨0, 1⟩ ⟨0, 0⟩ = 3 * π / 4 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [angle_val (d := 0) (A := 1) (B := 1) (by norm_num [dot]) (by norm_num) (by norm_num)]
    simp
  · rw [angle_val (d := -1) (A := 1) (B := 2) (by norm_num [dot]) (by norm_num) (by norm_num)]
    simpa using arccos_three_quarter
  · rw [angle_val (d := -1) (A := 2) (B := 1) (by norm_num [dot]) (by norm_num) (by norm_num)]
    simpa using arccos_three_quarter
  · rw [angle_val (d := 0) (A := 1) (B := 1) (by norm_num [dot]) (by norm_num) (by norm_num)]
    simp
  · rw [angle_val (d := -1) (A := 1) (B := 2) (by norm_num [dot]) (by norm_num) (by norm_num)]
    simpa using arccos_three_quarter
  · rw [angle_val (d := -1) (A := 2) (B := 1) (by norm_num [dot]) (by norm_num) (by norm_num)]
    simpa using arccos_three_quarter

end Example23

end Dissection

#print axioms Dissection.IsPiece.image
#print axioms Dissection.isKDissection_two_iff
#print axioms Dissection.lemma_6
#print axioms Dissection.lemma_7
#print axioms Dissection.lemma_7_curves
#print axioms Dissection.volume_image_isometry
#print axioms Dissection.lemma_13b
#print axioms Dissection.sector_pointed
#print axioms Dissection.lemma_17
#print axioms Dissection.sector_subset_le
#print axioms Dissection.obtuse_sector_not_subset_right
#print axioms Dissection.reflexSector_not_subset_halfPlane
#print axioms Dissection.reflexSector_interiors_meet
#print axioms Dissection.lemma_19_general
#print axioms Dissection.lemma_19
#print axioms Dissection.Example23.example_23
#print axioms Dissection.Example23.volume_K_eq_volume_R
#print axioms Dissection.Example23.example_23_angles
