/-
Copyright 2026 The Formal Conjectures Authors.
Modifications copyright 2026 Brandon Yee.

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/
module

public import Mathlib

@[expose] public section

/-!
# Solution: lower bounds for multicolour Ramsey numbers of odd cycles

Statements and definitions copied verbatim from google-deepmind/formal-conjectures at commit
2ece0898 (`FormalConjecturesForMathlib/Combinatorics/SimpleGraph/{EdgeColouring,Ramsey}.lean`,
`FormalConjectures/ErdosProblems/{554,556}.lean`); only the category/AMS attributes, which belong to
that repository, are omitted.
-/

open SimpleGraph

namespace SimpleGraph

/-- `IsEdgeColouring H c` asserts that `c : ι → SimpleGraph V` is a partition of the edges
of `H`: the colour classes cover `H` (`H = ⨆ i, c i`) and are pairwise disjoint. -/
def IsEdgeColouring {V ι : Type*} (H : SimpleGraph V) (c : ι → SimpleGraph V) : Prop :=
  H = ⨆ i, c i ∧ ∀ i j, i ≠ j → Disjoint (c i) (c j)

/-- The `k`-colour Ramsey number of a graph `G`. -/
noncomputable def multicolourRamsey {V : Type*} (G : SimpleGraph V) (k : ℕ) : ℕ :=
  sInf {N : ℕ | ∀ c : Fin k → SimpleGraph (Fin N),
    (⊤ : SimpleGraph (Fin N)).IsEdgeColouring c → ∃ i, G ⊑ c i}

/-- The `k`-colour Ramsey number of `G`, via labellings of the complete graph. -/
noncomputable def multicolourGraphRamsey {α : Type*} [Fintype α] (k : ℕ) (G : SimpleGraph α) : ℕ :=
  sInf {n : ℕ | ∀ C : TopEdgeLabeling (Fin n) (Fin k), ∃ i, G.IsContained (C.labelGraph i)}

end SimpleGraph

open SimpleGraph Finset

namespace OddCycleRamsey

/- ### Multicolour Ramsey theorem for cliques -/

theorem ramsey_aux {V : Type*} [DecidableEq V] {k : ℕ} (hk : 0 < k) (c : Fin k → SimpleGraph V)
    (hc : ∀ x y, x ≠ y → ∃ i, (c i).Adj x y) :
    ∀ (S : ℕ) (a : Fin k → ℕ), ∑ i, a i = S →
      ∀ s : Finset V, (k + 1) ^ S ≤ s.card →
      ∃ i, ∃ t ⊆ s, (c i).IsNClique (a i) t := by
  classical
  intro S
  induction S with
  | zero =>
    intro a ha s _
    refine ⟨⟨0, hk⟩, ∅, empty_subset _, ?_⟩
    have : a ⟨0, hk⟩ = 0 := by
      have := (Finset.sum_eq_zero_iff.1 ha) ⟨0, hk⟩ (mem_univ _)
      exact this
    rw [this]
    exact isNClique_empty.2 rfl
  | succ S ih =>
    intro a ha s hs
    by_cases h0 : ∃ i, a i = 0
    · obtain ⟨i, hi⟩ := h0
      exact ⟨i, ∅, empty_subset _, by rw [hi]; exact isNClique_empty.2 rfl⟩
    push Not at h0
    have hpos : 0 < s.card := lt_of_lt_of_le (by positivity) hs
    obtain ⟨v, hv⟩ := card_pos.1 hpos
    let g : V → Fin k := fun u => if h : v ≠ u then (hc v u h).choose else ⟨0, hk⟩
    have hg : ∀ u, v ≠ u → (c (g u)).Adj v u := by
      intro u h
      simp only [g, dif_pos h]
      exact (hc v u h).choose_spec
    let r := s.erase v
    have hr : (k + 1) ^ (S + 1) - 1 ≤ r.card := by
      rw [card_erase_of_mem hv]; omega
    have hmul : (univ : Finset (Fin k)).card * (k + 1) ^ S ≤ r.card := by
      rw [card_univ, Fintype.card_fin]
      refine le_trans ?_ hr
      have : 1 ≤ (k + 1) ^ S := Nat.one_le_pow _ _ (by omega)
      rw [pow_succ]
      generalize (k + 1) ^ S = X at *
      have e : X * (k + 1) = k * X + X := by ring
      rw [e]
      apply Nat.le_sub_of_add_le
      linarith
    obtain ⟨i, -, hi⟩ := exists_le_card_fiber_of_mul_le_card_of_maps_to
      (f := g) (fun _ _ => mem_univ _) ⟨⟨0, hk⟩, mem_univ _⟩ hmul
    let a' := Function.update a i (a i - 1)
    have ha' : ∑ j, a' j = S := by
      have h1 := Finset.sum_update_of_mem (mem_univ i) a (a i - 1)
      have h2 := Finset.add_sum_erase univ a (mem_univ i)
      simp only [a'] at h1 ⊢
      rw [h1]
      have := h0 i
      have h3 : (univ \ {i} : Finset (Fin k)) = univ.erase i := by
        ext x; simp [and_comm]
      rw [h3]
      omega
    obtain ⟨j, t, hts, ht⟩ := ih a' ha' _ hi
    by_cases hji : j = i
    · subst hji
      refine ⟨j, insert v t, ?_, ?_⟩
      · intro x hx
        rcases mem_insert.1 hx with rfl | hx
        · exact hv
        · exact mem_of_mem_erase (mem_filter.1 (hts hx)).1
      · have hins := ht.insert (a := v) fun u hu => by
          have hu' := mem_filter.1 (hts hu)
          have hvu : v ≠ u := fun h => by
            subst h; exact (notMem_erase v s) hu'.1
          have := hg u hvu
          rwa [hu'.2] at this
        have : a' j + 1 = a j := by
          simp only [a', Function.update_self]
          have := h0 j; omega
        rwa [this] at hins
    · refine ⟨j, t, fun x hx => mem_of_mem_erase (mem_filter.1 (hts hx)).1, ?_⟩
      have : a' j = a j := by simp only [a']; rw [Function.update_of_ne hji]
      rwa [this] at ht

/-- Every covering of the complete graph on `(k+1)^(k*m)` vertices by `k` graphs has a
graph containing `K_m`. -/
theorem ramsey_cover {k m : ℕ} (hk : 0 < k) (c : Fin k → SimpleGraph (Fin ((k + 1) ^ (k * m))))
    (hc : ∀ x y, x ≠ y → ∃ i, (c i).Adj x y) : ∃ i, completeGraph (Fin m) ⊑ c i := by
  obtain ⟨i, t, -, ht⟩ := ramsey_aux hk c hc (k * m) (fun _ => m)
    (by simp [sum_const, card_univ, smul_eq_mul]) univ (by simp)
  exact ⟨i, (not_cliqueFree_iff_top_isContained m).1 fun h => h t ht⟩

/- ### No copies of an odd cycle -/

/-- A graph with a proper `Bool`-colouring contains no odd cycle. -/
theorem not_oddCycle_of_bool {V : Type*} {H : SimpleGraph V} (f : V → Bool)
    (hf : ∀ x y, H.Adj x y → f x ≠ f y) {N : ℕ} (h2 : 2 ≤ N) (hN : Odd N) :
    ¬ cycleGraph N ⊑ H := by
  rintro ⟨φ⟩
  let col : (cycleGraph N).Coloring Bool :=
    Coloring.mk (fun v => f (φ v)) fun hadj => hf _ _ (φ.toHom.map_adj hadj)
  have h3 := chromaticNumber_cycleGraph_of_odd N h2 hN
  have hle := col.colorable.chromaticNumber_le
  rw [h3] at hle
  norm_num at hle

/-- If every edge of `H` stays inside a block of the partition `p`, and every block has fewer
than `N` points, then `H` contains no cycle on `N` vertices. -/
theorem not_cycle_of_blocks {B : Type*} {M N : ℕ} {H : SimpleGraph (Fin M × B)}
    (hp : ∀ x y, H.Adj x y → x.2 = y.2) (hMN : M < N) : ¬ cycleGraph N ⊑ H := by
  rintro ⟨φ⟩
  have key : ∀ u v (w : (cycleGraph N).Walk u v), (φ u).2 = (φ v).2 := by
    intro u v w
    induction w with
    | nil => rfl
    | cons h _ ih => exact (hp _ _ (φ.toHom.map_adj h)).trans ih
  have hN : 0 < N := by omega
  let z : Fin N := ⟨0, hN⟩
  have hinj : Function.Injective fun i : Fin N => (φ i).1 := by
    intro i j hij
    apply φ.injective
    have hi := key z i ((preconnected_cycleGraph z i).some)
    have hj := key z j ((preconnected_cycleGraph z j).some)
    exact Prod.ext hij (hi.symm.trans hj)
  have := Fintype.card_le_of_injective _ hinj
  simp at this
  omega

/- ### The colouring -/

variable (n k : ℕ)

/-- Vertex type: `2^k` blocks of size `2n`. -/
abbrev W := Fin (2 * n) × (Fin k → Bool)

/-- First coordinate in which two different block indices differ. -/
noncomputable def firstDiff {k : ℕ} (b b' : Fin k → Bool) (h : b ≠ b') : Fin k :=
  (univ.filter fun j => b j ≠ b' j).min' (by
    obtain ⟨j, hj⟩ := Function.ne_iff.1 h
    exact ⟨j, mem_filter.2 ⟨mem_univ _, hj⟩⟩)

theorem firstDiff_comm {k : ℕ} (b b' : Fin k → Bool) (h : b ≠ b') :
    firstDiff b' b h.symm = firstDiff b b' h := by
  unfold firstDiff
  congr 1
  ext j
  simp [ne_comm]

theorem firstDiff_ne {k : ℕ} (b b' : Fin k → Bool) (h : b ≠ b') :
    b (firstDiff b b' h) ≠ b' (firstDiff b b' h) := by
  have := min'_mem (univ.filter fun j => b j ≠ b' j) (by
    obtain ⟨j, hj⟩ := Function.ne_iff.1 h
    exact ⟨j, mem_filter.2 ⟨mem_univ _, hj⟩⟩)
  exact (mem_filter.1 this).2

/-- The colour of the edge `x y`. -/
noncomputable def col {n k : ℕ} (x y : W n k) : Fin (k + 1) :=
  if h : x.2 = y.2 then 0 else (firstDiff x.2 y.2 h).succ

theorem col_comm {n k : ℕ} (x y : W n k) : col y x = col x y := by
  unfold col
  by_cases h : x.2 = y.2
  · rw [dif_pos h, dif_pos h.symm]
  · rw [dif_neg h, dif_neg (Ne.symm h), firstDiff_comm]

/-- The colouring of the complete graph on `W n k` with `k + 1` colours. -/
noncomputable def C : TopEdgeLabeling (W n k) (Fin (k + 1)) :=
  EdgeLabeling.mk (fun x y _ => col x y) fun x y _ => col_comm x y

theorem C_adj {x y : W n k} {i : Fin (k + 1)} :
    ((C n k).labelGraph i).Adj x y → col x y = i := by
  rw [TopEdgeLabeling.labelGraph_adj]
  rintro ⟨_, h⟩
  exact h

theorem no_cycle (hn : 1 ≤ n) (i : Fin (k + 1)) :
    ¬ cycleGraph (2 * n + 1) ⊑ (C n k).labelGraph i := by
  induction i using Fin.cases with
  | zero =>
    refine not_cycle_of_blocks (fun x y hxy => ?_) (by omega)
    have := C_adj n k hxy
    unfold col at this
    by_contra hne
    rw [dif_neg hne] at this
    exact Fin.succ_ne_zero _ this
  | succ j =>
    refine not_oddCycle_of_bool (fun x => x.2 j) (fun x y hxy => ?_) (by omega) (by simp)
    have := C_adj n k hxy
    unfold col at this
    by_cases hb : x.2 = y.2
    · rw [dif_pos hb] at this; exact absurd this.symm (Fin.succ_ne_zero _)
    · rw [dif_neg hb] at this
      have hj := Fin.succ_injective _ this
      have := firstDiff_ne x.2 y.2 hb
      rwa [hj] at this

theorem card_W : Fintype.card (W n k) = n * 2 ^ (k + 1) := by
  simp [W, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]
  ring

/-- For every `m ≤ n * 2^(k+1)` there is a `(k+1)`-colouring of `K_m` without a monochromatic
`C_{2n+1}`. -/
theorem bad_colouring (hn : 1 ≤ n) {m : ℕ} (hm : m ≤ n * 2 ^ (k + 1)) :
    ∃ D : TopEdgeLabeling (Fin m) (Fin (k + 1)),
      ∀ i, ¬ cycleGraph (2 * n + 1) ⊑ D.labelGraph i := by
  classical
  have : Fintype.card (Fin m) ≤ Fintype.card (W n k) := by rw [Fintype.card_fin, card_W]; exact hm
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le this
  refine ⟨(C n k).pullback e, fun i hi => no_cycle n k hn i (hi.trans ?_)⟩
  refine ⟨⟨⟨e, fun {a b} hab => ?_⟩, e.injective⟩⟩
  rw [TopEdgeLabeling.labelGraph_adj] at hab ⊢
  obtain ⟨hne, h⟩ := hab
  exact ⟨e.injective.ne hne, h⟩

end OddCycleRamsey

open OddCycleRamsey

namespace Erdos554

/-- Bondy and Erdős and Erdős and Graham: $n2^k+1\leq R_k(C_{2n+1})$ for all $n, k \geq 1$. -/
theorem erdos_554.variants.lower_bound :
    ∀ n : ℕ, 1 ≤ n → ∀ k : ℕ, 1 ≤ k →
      n * 2 ^ k + 1 ≤ multicolourGraphRamsey k (cycleGraph (2 * n + 1)) := by
  intro n hn k hk
  obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
  have hne : {m : ℕ | ∀ C : TopEdgeLabeling (Fin m) (Fin (k + 1)),
      ∃ i, (cycleGraph (2 * n + 1)).IsContained (C.labelGraph i)}.Nonempty := by
    refine ⟨(k + 1 + 1) ^ ((k + 1) * (2 * n + 1)), fun D => ?_⟩
    obtain ⟨i, hi⟩ := ramsey_cover (m := 2 * n + 1) (by omega) (fun i => D.labelGraph i)
      (fun x y hxy => ⟨D.get x y hxy, by
        rw [TopEdgeLabeling.labelGraph_adj]; exact ⟨hxy, rfl⟩⟩)
    exact ⟨i, (IsContained.of_le le_top).trans hi⟩
  refine le_csInf hne fun m hm => ?_
  by_contra hlt
  push Not at hlt
  obtain ⟨D, hD⟩ := bad_colouring n k hn (m := m) (by omega)
  obtain ⟨i, hi⟩ := hm D
  exact hD i hi

end Erdos554

namespace Erdos556

/-- For odd $n \geq 3$ the $3$-colour Ramsey number of $C_n$ is at least $4n - 3$. -/
theorem erdos_556.variants.odd_lower_bound (n : ℕ) (hn : 3 ≤ n) (hodd : Odd n) :
    4 * n - 3 ≤ multicolourRamsey (cycleGraph n) 3 := by
  revert n
  intro N hN hodd
  obtain ⟨n, rfl⟩ := hodd
  have hn : 1 ≤ n := by omega
  have hne : {M : ℕ | ∀ c : Fin 3 → SimpleGraph (Fin M),
      (⊤ : SimpleGraph (Fin M)).IsEdgeColouring c →
        ∃ i, cycleGraph (2 * n + 1) ⊑ c i}.Nonempty := by
    refine ⟨(3 + 1) ^ (3 * (2 * n + 1)), fun c hc => ?_⟩
    obtain ⟨i, hi⟩ := ramsey_cover (m := 2 * n + 1) (k := 3) (by omega) c (fun x y hxy => by
      have : (⊤ : SimpleGraph _).Adj x y := hxy
      rw [hc.1, iSup_adj] at this
      exact this)
    exact ⟨i, (IsContained.of_le le_top).trans hi⟩
  refine le_csInf hne fun M hM => ?_
  by_contra hlt
  push Not at hlt
  obtain ⟨D, hD⟩ := bad_colouring n 2 hn (m := M) (by omega)
  obtain ⟨i, hi⟩ := hM (fun i => D.labelGraph i)
    ⟨(EdgeLabeling.iSup_labelGraph D).symm,
      fun i j hij => EdgeLabeling.pairwise_disjoint_labelGraph hij⟩
  exact hD i hi

end Erdos556
