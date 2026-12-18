/-
Combinatorial parts of the paper "A linear lower bound for dissections of regular polygons into
rectangles with curved cuts" (gf69-followup.tex): the counting step of Lemma 11 (from the planar bound
`e ≤ 2v - 4`, which is taken as a hypothesis), Step 3 of its proof (the bound from Euler's
formula, with the formula itself as a hypothesis), the case `k = 2`, and Lemma 16 (b), (c) for an
abstract successor map, with the properties of (a) as hypotheses.  See README.md.
-/
import Mathlib

open Finset

namespace Counting

/-! ## Lemma 11 -/

section Lemma11

variable {ι β : Type*}

/-- `d(b)`: the number of indices `i ∈ I` such that `b` is accessible from `D_i`
(`acc i b`). -/
def deg (I : Finset ι) (acc : ι → β → Prop) [DecidableRel acc] (b : β) : ℕ :=
  (I.filter fun i => acc i b).card

/-- `Z'`: the points of `Z` of degree at least three. -/
def Zp (I : Finset ι) (acc : ι → β → Prop) [DecidableRel acc] (Z : Finset β) : Finset β :=
  Z.filter fun b => 3 ≤ deg I acc b

/-- The indices `i` with `Z_i ≠ ∅` (`I` in the paper's proof). -/
def Ip (I : Finset ι) (acc : ι → β → Prop) [DecidableRel acc] (Z : Finset β) : Finset ι :=
  I.filter fun i => ∃ b ∈ Zp I acc Z, acc i b

/-- **Lemma 11, counting step.**  `I` indexes the domains `D_0, ..., D_k` (`|I| ≤ k + 1`),
`acc i b` means that `b` is accessible from `D_i`.  The bipartite graph `G` of the proof has
vertex set `Ip ∪ Zp` and `∑_{b ∈ Zp} d(b)` edges.  The hypothesis `hplanar` is the inequality
`e ≤ 2v - 4` for `G` (Step 3 of the proof; its input, the planarity of `G`, is Steps 1 and 2).
Conclusion: `∑_{b ∈ Z} max {0, d(b) - 2} ≤ 2k - 2`. -/
theorem lemma_11 (k : ℕ) (hk : 1 ≤ k) (I : Finset ι) (hI : I.card ≤ k + 1)
    (acc : ι → β → Prop) [DecidableRel acc] (Z : Finset β)
    (hplanar : (Zp I acc Z).Nonempty →
      ((∑ b ∈ Zp I acc Z, deg I acc b : ℕ) : ℤ) ≤
        2 * (((Ip I acc Z).card : ℤ) + (Zp I acc Z).card) - 4) :
    (∑ b ∈ Z, max 0 ((deg I acc b : ℤ) - 2)) ≤ 2 * k - 2 := by
  have h1 : (∑ b ∈ Z, max 0 ((deg I acc b : ℤ) - 2)) =
      ∑ b ∈ Zp I acc Z, ((deg I acc b : ℤ) - 2) := by
    rw [Zp, Finset.sum_filter]
    refine Finset.sum_congr rfl fun b _ => ?_
    split_ifs with h
    · have : (3 : ℤ) ≤ deg I acc b := by exact_mod_cast h
      exact max_eq_right (by linarith)
    · have : (deg I acc b : ℤ) ≤ 2 := by
        have : deg I acc b ≤ 2 := by omega
        exact_mod_cast this
      exact max_eq_left (by linarith)
  rw [h1]
  rcases (Zp I acc Z).eq_empty_or_nonempty with he | hne
  · rw [he, Finset.sum_empty]
    have : (1 : ℤ) ≤ k := by exact_mod_cast hk
    linarith
  · have h2 := hplanar hne
    have h3 : ∑ b ∈ Zp I acc Z, ((deg I acc b : ℤ) - 2) =
        ((∑ b ∈ Zp I acc Z, deg I acc b : ℕ) : ℤ) - 2 * (Zp I acc Z).card := by
      rw [Finset.sum_sub_distrib, Nat.cast_sum, Finset.sum_const, nsmul_eq_mul]
      ring
    have h4 : (Ip I acc Z).card ≤ k + 1 := le_trans (Finset.card_filter_le _ _) hI
    have h5 : ((Ip I acc Z).card : ℤ) ≤ k + 1 := by exact_mod_cast h4
    rw [h3]
    linarith

/-- **Lemma 11 for `k = 2`** (the remark after Lemma 11): three pairwise disjoint domains have
at most two common accessible boundary points.  Under the planar bound for `G`; for three
points this bound is the non-planarity of `K_{3,3}` (`9 > 2 * 6 - 4`). -/
theorem three_domains (I : Finset ι) (hI : I.card ≤ 3) (acc : ι → β → Prop) [DecidableRel acc]
    (Z : Finset β) (hZ : ∀ b ∈ Z, deg I acc b = 3)
    (hplanar : (Zp I acc Z).Nonempty →
      ((∑ b ∈ Zp I acc Z, deg I acc b : ℕ) : ℤ) ≤
        2 * (((Ip I acc Z).card : ℤ) + (Zp I acc Z).card) - 4) :
    Z.card ≤ 2 := by
  have h := lemma_11 2 (by norm_num) I hI acc Z hplanar
  have h1 : (∑ b ∈ Z, max 0 ((deg I acc b : ℤ) - 2)) = Z.card := by
    rw [Finset.card_eq_sum_ones, Nat.cast_sum]
    refine Finset.sum_congr rfl fun b hb => ?_
    rw [hZ b hb]
    norm_num
  rw [h1] at h
  have : (Z.card : ℤ) ≤ 2 := by push_cast at h; linarith
  exact_mod_cast this

/-- **Step 3 of the proof of Lemma 11, one component.**  A connected simple bipartite plane
graph with `v ≥ 3` vertices and `e` edges that is a tree (`e = v - 1`), or that satisfies Euler's
formula `v - e + f = 2` with every face bounded by a closed walk of length at least `4`
(`4 f ≤ 2 e`), has `e ≤ 2 v - 4`.  The planar embedding, Euler's formula and the face-length bound
are hypotheses. -/
theorem edge_bound_component (v e f : ℤ)
    (h : (e = v - 1 ∧ 3 ≤ v) ∨ (v - e + f = 2 ∧ 4 * f ≤ 2 * e)) : e ≤ 2 * v - 4 := by
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> linarith

/-- **Step 3, several components**: the bounds add up. -/
theorem edge_bound_sum {C : Type*} (cs : Finset C) (hne : cs.Nonempty) (v e : C → ℤ)
    (h : ∀ c ∈ cs, e c ≤ 2 * v c - 4) : ∑ c ∈ cs, e c ≤ 2 * ∑ c ∈ cs, v c - 4 := by
  have h1 : ∑ c ∈ cs, e c ≤ ∑ c ∈ cs, (2 * v c - 4) := Finset.sum_le_sum h
  have h2 : ∑ c ∈ cs, (2 * v c - 4) = 2 * ∑ c ∈ cs, v c - 4 * cs.card := by
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]
    ring
  have h3 : (1 : ℤ) ≤ cs.card := by exact_mod_cast hne.card_pos
  linarith

end Lemma11

/-! ## Lemma 16 (b), (c) for an abstract successor map, with the properties of (a) as hypotheses -/

section Chains

variable {σ : Type*}

/-- The chain of a start `s` under a partial successor map: its `m`-th state, or `none` once
the chain has ended. -/
def chain (succ : σ → Option σ) (s : σ) : ℕ → Option σ
  | 0 => some s
  | m + 1 => (chain succ s m).bind succ

theorem chain_shift (succ : σ → Option σ)
    (hinj : ∀ a b c, succ a = some c → succ b = some c → a = b) {s s' : σ} :
    ∀ (p q : ℕ) (a : σ), chain succ s p = some a → chain succ s' q = some a → p ≤ q →
      chain succ s' (q - p) = some s := by
  intro p
  induction p with
  | zero =>
    intro q a h1 h2 _
    simp only [chain, Option.some.injEq] at h1
    subst h1
    simpa using h2
  | succ p ih =>
    intro q a h1 h2 hpq
    obtain ⟨q', rfl⟩ : ∃ q', q = q' + 1 := ⟨q - 1, by omega⟩
    simp only [chain, Option.bind_eq_some_iff] at h1 h2
    obtain ⟨a₀, ha₀, hs₀⟩ := h1
    obtain ⟨b₀, hb₀, hsb⟩ := h2
    have := hinj a₀ b₀ a hs₀ hsb
    subst this
    have h := ih q' a₀ ha₀ hb₀ (by omega)
    rwa [show q' + 1 - (p + 1) = q' - p by omega]

/-- **Lemma 16 (b).**  If the successor map is injective and no start is a successor
(Lemma 16 (a)), then a state determines its chain and its position in it: if the `p`-th state
of the chain of `s` equals the `q`-th state of the chain of `s'`, then `s = s'` and `p = q`.
With `s = s'` this says that no chain contains a state twice. -/
theorem lemma_16b (succ : σ → Option σ)
    (hinj : ∀ a b c, succ a = some c → succ b = some c → a = b) {s s' a : σ} {p q : ℕ}
    (hs : ∀ b, succ b ≠ some s) (hs' : ∀ b, succ b ≠ some s')
    (h1 : chain succ s p = some a) (h2 : chain succ s' q = some a) : s = s' ∧ p = q := by
  rcases le_total p q with hpq | hqp
  · have h := chain_shift succ hinj p q a h1 h2 hpq
    rcases hm : q - p with _ | m
    · rw [hm] at h
      simp only [chain, Option.some.injEq] at h
      exact ⟨h.symm, by omega⟩
    · rw [hm] at h
      simp only [chain, Option.bind_eq_some_iff] at h
      obtain ⟨b, -, hb⟩ := h
      exact absurd hb (hs b)
  · have h := chain_shift succ hinj q p a h2 h1 hqp
    rcases hm : p - q with _ | m
    · rw [hm] at h
      simp only [chain, Option.some.injEq] at h
      exact ⟨h, by omega⟩
    · rw [hm] at h
      simp only [chain, Option.bind_eq_some_iff] at h
      obtain ⟨b, -, hb⟩ := h
      exact absurd hb (hs' b)

/-- **Lemma 16 (c).**  If there are finitely many states (condition (F)), every chain ends. -/
theorem lemma_16c [Finite σ] (succ : σ → Option σ)
    (hinj : ∀ a b c, succ a = some c → succ b = some c → a = b) {s : σ}
    (hs : ∀ b, succ b ≠ some s) : ∃ m, chain succ s m = none := by
  by_contra hcon
  push Not at hcon
  have hsome : ∀ m, ∃ a, chain succ s m = some a := fun m => Option.ne_none_iff_exists'.1 (hcon m)
  choose f hf using hsome
  apply not_injective_infinite_finite f
  intro p q hpq
  have h2 := hf q
  rw [← hpq] at h2
  exact (lemma_16b succ hinj hs hs (hf p) h2).2

end Chains

end Counting

#print axioms Counting.lemma_11
#print axioms Counting.three_domains
#print axioms Counting.edge_bound_component
#print axioms Counting.edge_bound_sum
#print axioms Counting.chain_shift
#print axioms Counting.lemma_16b
#print axioms Counting.lemma_16c
