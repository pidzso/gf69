/-
Arithmetic parts of the paper "A linear lower bound for dissections of regular polygons into
rectangles with curved cuts" (gf69-followup.tex): the counting in the proof of Theorem 18 from explicit
hypotheses (the conclusions of Lemmas 11, 12, 14 and 16), the count in the proof of Theorem 21,
the derivation of the bounds of Theorem 1 from Theorems 18 and 21, the values of the bounds for
`5 ≤ n ≤ 16`, and the angle arithmetic (angles in degrees; the paper uses radians).  See README.md.
-/
import Mathlib

open Finset

namespace Arithmetic

/-! ## Angles of the regular `n`-gon -/

/-- The interior angle `180 (n - 2) / n` of the regular `n`-gon, in degrees. -/
noncomputable def angle (n : ℕ) : ℝ := 180 * ((n : ℝ) - 2) / n

/-- Section 2: for `n ≥ 5`, `T = {180 (n-2)/n} ⊂ (90, 180)`. -/
theorem angle_mem (n : ℕ) (hn : 5 ≤ n) : 90 < angle n ∧ angle n < 180 := by
  have h5 : (5 : ℝ) ≤ n := by exact_mod_cast hn
  have hpos : (0 : ℝ) < n := by linarith
  unfold angle
  constructor
  · rw [lt_div_iff₀ hpos]; linarith
  · rw [div_lt_iff₀ hpos]; linarith

/-- Three interior angles of a regular `n`-gon sum to `360` only for `n = 6`. -/
theorem three_angles_eq_360_iff (n : ℕ) (hn : 1 ≤ n) : 3 * angle n = 360 ↔ n = 6 := by
  have hpos : (0 : ℝ) < n := by exact_mod_cast hn
  unfold angle
  rw [show 3 * (180 * ((n : ℝ) - 2) / n) = (540 * n - 1080) / n by ring,
    div_eq_iff hpos.ne']
  constructor
  · intro h
    have : (n : ℝ) = 6 := by linarith
    exact_mod_cast this
  · rintro rfl
    norm_num

/-- Section 2: for the regular `n`-gon, condition (*) (no three elements of `T`, not
necessarily distinct, sum to `360`) holds exactly when `n ≠ 6`. -/
theorem star_iff (n : ℕ) (hn : 1 ≤ n) :
    (∀ a ∈ ({angle n} : Set ℝ), ∀ b ∈ ({angle n} : Set ℝ), ∀ c ∈ ({angle n} : Set ℝ),
      a + b + c ≠ 360) ↔ n ≠ 6 := by
  simp only [Set.mem_singleton_iff, forall_eq]
  rw [show angle n + angle n + angle n = 3 * angle n by ring]
  exact (three_angles_eq_360_iff n hn).not

/-- Lemma 16 (d): closed sectors at a point with pairwise disjoint interiors and angles in
`(90, 180)` have angle sum at most `360`, so there are at most three of them.  (The angle-sum
bound is the hypothesis.) -/
theorem card_le_three {α : Type*} (S : Finset α) (a : α → ℝ) (ha : ∀ x ∈ S, 90 < a x)
    (hsum : ∑ x ∈ S, a x ≤ 360) : S.card ≤ 3 := by
  by_contra h
  push Not at h
  have hne : S.Nonempty := Finset.card_pos.1 (by omega)
  have h1 : ∑ x ∈ S, (90 : ℝ) < ∑ x ∈ S, a x := Finset.sum_lt_sum_of_nonempty hne ha
  rw [Finset.sum_const, nsmul_eq_mul] at h1
  have h2 : (4 : ℝ) ≤ S.card := by exact_mod_cast h
  linarith

/-- Lemma 16 (d) at a point of `∂K'`: the sectors lie in a half-plane, so their angle sum is at
most `180`, and there is at most one of them. -/
theorem card_le_one {α : Type*} (S : Finset α) (a : α → ℝ) (ha : ∀ x ∈ S, 90 < a x)
    (hsum : ∑ x ∈ S, a x ≤ 180) : S.card ≤ 1 := by
  by_contra h
  push Not at h
  have hne : S.Nonempty := Finset.card_pos.1 (by omega)
  have h1 : ∑ x ∈ S, (90 : ℝ) < ∑ x ∈ S, a x := Finset.sum_lt_sum_of_nonempty hne ha
  rw [Finset.sum_const, nsmul_eq_mul] at h1
  have h2 : (2 : ℝ) ≤ S.card := by exact_mod_cast h
  linarith

/-- Four angles in `(90, 180)` exceed `360`. -/
theorem four_obtuse (a b c d : ℝ) (ha : 90 < a) (hb : 90 < b) (hc : 90 < c) (hd : 90 < d) :
    360 < a + b + c + d := by linarith

/-- Two angles in `(90, 180)` exceed `180`. -/
theorem two_obtuse (a b : ℝ) (ha : 90 < a) (hb : 90 < b) : 180 < a + b := by linarith

/-! ## Theorem 18 -/

/-- The data and facts used in the counting of the proof of Theorem 18.  Each field is the
conclusion of a lemma of the paper, applied to a `k`-piece dissection with `N = |V|`.

* `Sp`: the spoiled points of `V` (`s = |Sp|`); `Y`: the points of `int K` at which a chain
  ends in `K`; `w`: the source-side weight `max {0, d(b) - 2}`; `c3 y`: the number of chains
  ending at `y` in `K` (Lemma 16 (d): at most one).
* `Zb = Z_0 ∪ Z_1`, `Z1`, `Z2` as in the proof; `w'`: the target-side weight; `m z`: the number
  of pieces `P_i'` containing `z ∈ Z_2`; `c1 z`, `c2 z`: the numbers of chains ending at `z`
  in `K'` (Lemma 16 (d): `c1 z ≤ 1`, `c2 z ≤ min {3, m z}`).
* `w_pos`: degree at least `3` on the source side (by (A) and Lemma 14);
  `lemma11_source`, `lemma11_target`: Lemma 11 on the two sides;
  `w'_pos`, `w'_ge`: degree at least `3` at points of `Z_0 ∪ Z_1` and at least `m` at points of
  `Z_2` (by (A)); `starts`: equation (starts), `N - s = E_1 + E_2 + E_3`, where the chains are
  grouped by their end points. -/
structure Hyp18 (α γ : Type*) [DecidableEq α] [DecidableEq γ] (k N : ℕ) where
  Sp : Finset α
  Y : Finset α
  w : α → ℕ
  c3 : α → ℕ
  Zb : Finset γ
  Z1 : Finset γ
  Z2 : Finset γ
  w' : γ → ℕ
  m : γ → ℕ
  c1 : γ → ℕ
  c2 : γ → ℕ
  disj_source : Disjoint Sp Y
  w_pos : ∀ v ∈ Sp ∪ Y, 1 ≤ w v
  lemma11_source : ((∑ b ∈ Sp ∪ Y, w b : ℕ) : ℤ) ≤ 2 * k - 2
  c3_le : ∀ y ∈ Y, c3 y ≤ 1
  Z1_sub : Z1 ⊆ Zb
  disj_target : Disjoint Zb Z2
  w'_pos : ∀ z ∈ Zb, 1 ≤ w' z
  m_ge : ∀ z ∈ Z2, 3 ≤ m z
  w'_ge : ∀ z ∈ Z2, m z - 2 ≤ w' z
  lemma11_target : ((∑ z ∈ Zb ∪ Z2, w' z : ℕ) : ℤ) ≤ 2 * k - 2
  c1_le : ∀ z ∈ Z1, c1 z ≤ 1
  c2_le : ∀ z ∈ Z2, c2 z ≤ 3
  starts : N = Sp.card + ∑ z ∈ Z1, c1 z + ∑ z ∈ Z2, c2 z + ∑ y ∈ Y, c3 y

variable {α γ : Type*} [DecidableEq α] [DecidableEq γ] {k N : ℕ}

/-- Inequality (source) of the proof of Theorem 18: `s + E_3 ≤ 2k - 2`. -/
theorem Hyp18.source (h : Hyp18 α γ k N) :
    (h.Sp.card : ℤ) + ((∑ y ∈ h.Y, h.c3 y : ℕ) : ℤ) ≤ 2 * k - 2 := by
  have h1 : ∑ y ∈ h.Y, h.c3 y ≤ h.Y.card := by
    calc ∑ y ∈ h.Y, h.c3 y ≤ ∑ y ∈ h.Y, 1 := Finset.sum_le_sum h.c3_le
      _ = h.Y.card := by simp
  have h2 : (h.Sp ∪ h.Y).card ≤ ∑ b ∈ h.Sp ∪ h.Y, h.w b := by
    calc (h.Sp ∪ h.Y).card = ∑ b ∈ h.Sp ∪ h.Y, 1 := by simp
      _ ≤ _ := Finset.sum_le_sum h.w_pos
  have h3 : (h.Sp ∪ h.Y).card = h.Sp.card + h.Y.card := Finset.card_union_of_disjoint h.disj_source
  have h4 := h.lemma11_source
  generalize ∑ b ∈ h.Sp ∪ h.Y, h.w b = W at h2 h4
  generalize ∑ y ∈ h.Y, h.c3 y = E3 at h1 ⊢
  omega

/-- Target side of the proof of Theorem 18: `W_∂ ≥ |Z_0 ∪ Z_1|`, `W_∂ + W_int ≤ 2k - 2`,
`E_1 ≤ |Z_1|`, and `E_2 ≤ 3 W_int`, `E_2 ≤ 2 W_int` under (*). -/
theorem Hyp18.target_facts (h : Hyp18 α γ k N) :
    h.Zb.card ≤ ∑ z ∈ h.Zb, h.w' z ∧
    ((∑ z ∈ h.Zb, h.w' z : ℕ) : ℤ) + ((∑ z ∈ h.Z2, h.w' z : ℕ) : ℤ) ≤ 2 * k - 2 ∧
    ∑ z ∈ h.Z1, h.c1 z ≤ h.Z1.card ∧
    ∑ z ∈ h.Z2, h.c2 z ≤ 3 * ∑ z ∈ h.Z2, h.w' z := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · calc h.Zb.card = ∑ z ∈ h.Zb, 1 := by simp
      _ ≤ _ := Finset.sum_le_sum h.w'_pos
  · have := h.lemma11_target
    rw [Finset.sum_union h.disj_target] at this
    push_cast at this ⊢
    exact this
  · calc ∑ z ∈ h.Z1, h.c1 z ≤ ∑ z ∈ h.Z1, 1 := Finset.sum_le_sum h.c1_le
      _ = h.Z1.card := by simp
  · rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun z hz => ?_
    have := h.c2_le z hz
    have := h.m_ge z hz
    have := h.w'_ge z hz
    omega

/-- Under (*) (`c_z ≤ 2` when `m = 3`): `c_z ≤ 2 (m - 2) ≤ 2 w(z)`, so `E_2 ≤ 2 W_int`. -/
theorem Hyp18.E2_star (h : Hyp18 α γ k N) (hstar : ∀ z ∈ h.Z2, h.m z = 3 → h.c2 z ≤ 2) :
    ∑ z ∈ h.Z2, h.c2 z ≤ 2 * ∑ z ∈ h.Z2, h.w' z := by
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun z hz => ?_
  have := h.c2_le z hz
  have := h.m_ge z hz
  have := h.w'_ge z hz
  have := hstar z hz
  omega

/-- **Theorem 18, counting, under (*)**: `N ≤ 6k - 6 - |Z_0 ∪ Z_1|`. -/
theorem Hyp18.bound_star (h : Hyp18 α γ k N) (hstar : ∀ z ∈ h.Z2, h.m z = 3 → h.c2 z ≤ 2) :
    (N : ℤ) ≤ 6 * k - 6 - h.Zb.card := by
  obtain ⟨t1, t2, t3, -⟩ := h.target_facts
  have t4 := h.E2_star hstar
  have t5 := h.source
  have t6 : h.Z1.card ≤ h.Zb.card := Finset.card_le_card h.Z1_sub
  have t7 := h.starts
  generalize ∑ z ∈ h.Zb, h.w' z = Wb at t1 t2
  generalize ∑ z ∈ h.Z2, h.w' z = Wi at t2 t4
  generalize ∑ z ∈ h.Z1, h.c1 z = E1 at t3 t7
  generalize ∑ z ∈ h.Z2, h.c2 z = E2 at t4 t7
  generalize ∑ y ∈ h.Y, h.c3 y = E3 at t5 t7
  omega

/-- **Theorem 18, counting, general case**: `N ≤ 8k - 8 - 2 |Z_0 ∪ Z_1|`. -/
theorem Hyp18.bound (h : Hyp18 α γ k N) : (N : ℤ) ≤ 8 * k - 8 - 2 * h.Zb.card := by
  obtain ⟨t1, t2, t3, t4⟩ := h.target_facts
  have t5 := h.source
  have t6 : h.Z1.card ≤ h.Zb.card := Finset.card_le_card h.Z1_sub
  have t7 := h.starts
  generalize ∑ z ∈ h.Zb, h.w' z = Wb at t1 t2
  generalize ∑ z ∈ h.Z2, h.w' z = Wi at t2 t4
  generalize ∑ z ∈ h.Z1, h.c1 z = E1 at t3 t7
  generalize ∑ z ∈ h.Z2, h.c2 z = E2 at t4 t7
  generalize ∑ y ∈ h.Y, h.c3 y = E3 at t5 t7
  omega

/-- **Theorem 18, first statement**: `N ≤ 6k - 6` under (*), `N ≤ 8k - 8` in general. -/
theorem theorem_18_first (h : Hyp18 α γ k N) :
    ((∀ z ∈ h.Z2, h.m z = 3 → h.c2 z ≤ 2) → (N : ℤ) ≤ 6 * k - 6) ∧ (N : ℤ) ≤ 8 * k - 8 := by
  refine ⟨fun hstar => ?_, ?_⟩
  · have := h.bound_star hstar; omega
  · have := h.bound; omega

/-- **Theorem 18, second statement**: if `Z_0 ⊆ Z_0 ∪ Z_1` has two points (no piece contains
`∂K'`, Lemma 12 and Lemma 13 (c)), then `N ≤ 6k - 8` under (*) and `N ≤ 8k - 12` in
general. -/
theorem theorem_18_second (h : Hyp18 α γ k N) (Z0 : Finset γ) (hZ0 : Z0 ⊆ h.Zb)
    (hZ0c : Z0.card = 2) :
    ((∀ z ∈ h.Z2, h.m z = 3 → h.c2 z ≤ 2) → (N : ℤ) ≤ 6 * k - 8) ∧ (N : ℤ) ≤ 8 * k - 12 := by
  have hc : 2 ≤ h.Zb.card := hZ0c ▸ Finset.card_le_card hZ0
  refine ⟨fun hstar => ?_, ?_⟩
  · have := h.bound_star hstar; omega
  · have := h.bound; omega

/-! ## Theorem 21, the count -/

/-- **Theorem 21, "Count"**: at most two starts (each chain ends at one of at most two points of
`∂K'` of degree `3`, Lemma 11 with `k = 2`) and at most two spoiled points (same lemma on the
source side) give `N ≤ 4`. -/
theorem theorem_21_count (N s starts : ℕ) (hN : N = s + starts) (hs : s ≤ 2)
    (hstarts : starts ≤ 2) : N ≤ 4 := by omega

/-! ## Theorem 1 from Theorems 18 and 21 -/

theorem ceil_le_iff (m k : ℕ) : ⌈(m : ℝ) / 6⌉₊ ≤ k ↔ m ≤ 6 * k := by
  rw [Nat.ceil_le, div_le_iff₀ (by norm_num : (0 : ℝ) < 6)]
  constructor
  · intro h
    have h' : ((m : ℕ) : ℝ) ≤ ((k * 6 : ℕ) : ℝ) := by push_cast; exact h
    have := Nat.cast_le.1 h'
    omega
  · intro h
    have h' : ((m : ℕ) : ℝ) ≤ ((k * 6 : ℕ) : ℝ) := Nat.cast_le.2 (by omega)
    push_cast at h'
    exact h'

theorem ceil_div_six (m : ℕ) : ⌈(m : ℝ) / 6⌉₊ = (m + 5) / 6 := by
  apply le_antisymm
  · exact (ceil_le_iff m _).2 (by omega)
  · have := (ceil_le_iff m ⌈(m : ℝ) / 6⌉₊).1 le_rfl
    omega

/-- **Theorem 1, first bound, from Theorems 18 and 21.**  For `n ≥ 5`: if `k ≥ 3` (one piece is
excluded by (T), two pieces by Theorem 21) and `n ≤ 6k - 6` whenever (*) holds (Theorem 18 with
`N = n`; (*) holds iff three interior angles do not sum to `360`), then
`k ≥ max {3, ⌈(n+6)/6⌉}`. -/
theorem theorem_1_first (n k : ℕ) (hn : 5 ≤ n) (hk : 3 ≤ k)
    (h18 : 3 * angle n ≠ 360 → n + 6 ≤ 6 * k) : max 3 ⌈((n : ℝ) + 6) / 6⌉₊ ≤ k := by
  refine max_le hk ?_
  rw [show ((n : ℝ) + 6) = ((n + 6 : ℕ) : ℝ) by push_cast; ring, ceil_le_iff]
  by_cases h6 : n = 6
  · omega
  · exact h18 ((three_angles_eq_360_iff n (by omega)).not.2 h6)

/-- **Theorem 1, second bound**: as above with `n ≤ 6k - 8` (Theorem 18, second statement):
`k ≥ max {3, ⌈(n+8)/6⌉}`. -/
theorem theorem_1_second (n k : ℕ) (hn : 5 ≤ n) (hk : 3 ≤ k)
    (h18 : 3 * angle n ≠ 360 → n + 8 ≤ 6 * k) : max 3 ⌈((n : ℝ) + 8) / 6⌉₊ ≤ k := by
  refine max_le hk ?_
  rw [show ((n : ℝ) + 8) = ((n + 8 : ℕ) : ℝ) by push_cast; ring, ceil_le_iff]
  by_cases h6 : n = 6
  · omega
  · exact h18 ((three_angles_eq_360_iff n (by omega)).not.2 h6)

/-- Values of `max {3, ⌈(n+6)/6⌉}` for `5 ≤ n ≤ 16`: `3` for `n ≤ 12`, `4` for `13 ≤ n ≤ 16`. -/
theorem table_first (n : ℕ) (h1 : 5 ≤ n) (h2 : n ≤ 16) :
    max 3 ⌈((n : ℝ) + 6) / 6⌉₊ = if n ≤ 12 then 3 else 4 := by
  rw [show ((n : ℝ) + 6) = ((n + 6 : ℕ) : ℝ) by push_cast; ring, ceil_div_six]
  interval_cases n <;> decide

/-- Values of `max {3, ⌈(n+8)/6⌉}` for `5 ≤ n ≤ 16`: `3` for `n ≤ 10`, `4` for `11 ≤ n ≤ 16`
(Section 1, after Theorem 1). -/
theorem table_second (n : ℕ) (h1 : 5 ≤ n) (h2 : n ≤ 16) :
    max 3 ⌈((n : ℝ) + 8) / 6⌉₊ = if n ≤ 10 then 3 else 4 := by
  rw [show ((n : ℝ) + 8) = ((n + 8 : ℕ) : ℝ) by push_cast; ring, ceil_div_six]
  interval_cases n <;> decide

/-- For `n = 6` both bounds are at most `3` (proof of Theorem 1). -/
theorem hexagon_bounds : ⌈((6 : ℕ) + 6 : ℝ) / 6⌉₊ ≤ 3 ∧ ⌈((6 : ℕ) + 8 : ℝ) / 6⌉₊ ≤ 3 := by
  constructor
  · rw [show (((6 : ℕ) : ℝ) + 6) = ((12 : ℕ) : ℝ) by norm_num, ceil_div_six]
    decide
  · rw [show (((6 : ℕ) : ℝ) + 8) = ((14 : ℕ) : ℝ) by norm_num, ceil_div_six]

/-- Example 23 and Remark 29 (5): for `k = 2` the bound `6k - 8` equals `4`, the number of
`135°` corners of the hexagon of Example 23; `3 · 135 ≠ 360`, so (*) holds there. -/
theorem example_23_numbers : 6 * 2 - 8 = 4 ∧ (3 * 135 : ℕ) ≠ 360 := by decide

end Arithmetic

#print axioms Arithmetic.angle_mem
#print axioms Arithmetic.three_angles_eq_360_iff
#print axioms Arithmetic.star_iff
#print axioms Arithmetic.card_le_three
#print axioms Arithmetic.card_le_one
#print axioms Arithmetic.Hyp18.source
#print axioms Arithmetic.Hyp18.target_facts
#print axioms Arithmetic.Hyp18.E2_star
#print axioms Arithmetic.Hyp18.bound_star
#print axioms Arithmetic.Hyp18.bound
#print axioms Arithmetic.theorem_18_first
#print axioms Arithmetic.theorem_18_second
#print axioms Arithmetic.theorem_21_count
#print axioms Arithmetic.ceil_div_six
#print axioms Arithmetic.theorem_1_first
#print axioms Arithmetic.theorem_1_second
#print axioms Arithmetic.table_first
#print axioms Arithmetic.table_second
#print axioms Arithmetic.hexagon_bounds
#print axioms Arithmetic.example_23_numbers
