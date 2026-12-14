import WVC.Basic

/-! # Tools for exchange arguments `(D \ R) ∪ T` -/

namespace WVC
open Finset Classical

variable {V : Type*} {G : SimpleGraph V} {D R T : Finset V}

theorem card3 {a b c : V} (h1 : a ≠ b) (h2 : a ≠ c) (h3 : b ≠ c) :
    ({a, b, c} : Finset V).card = 3 := by
  rw [card_insert_of_not_mem (by simp [h1, h2]), card_pair h3]

theorem card4 {a b c d : V} (h1 : a ≠ b) (h2 : a ≠ c) (h3 : a ≠ d) (h4 : b ≠ c) (h5 : b ≠ d)
    (h6 : c ≠ d) : ({a, b, c, d} : Finset V).card = 4 := by
  rw [card_insert_of_not_mem (by simp [h1, h2, h3]), card3 h4 h5 h6]

/-- Independence of an exchanged set: new vertices have their centers in `R` and are
pairwise non-adjacent. -/
theorem indep_exch (E : EDS G D)
    (hc : ∀ s ∈ T, ∃ c ∈ R, c ∈ D ∧ G.Adj c s) (hTT : ∀ s ∈ T, ∀ s' ∈ T, ¬ G.Adj s s') :
    Indep G ((D \ R) ∪ T) := by
  have key : ∀ u ∈ D \ R, ∀ s ∈ T, ¬ G.Adj u s := by
    intro u hu s hs hus
    obtain ⟨c, hcR, hcD, hcs⟩ := hc s hs
    have := E.uniq s u c (mem_sdiff.mp hu).1 hcD hus hcs
    exact (mem_sdiff.mp hu).2 (this ▸ hcR)
  intro u hu v hv huv
  rcases mem_union.mp hu with hu | hu <;> rcases mem_union.mp hv with hv | hv
  · exact E.indep u (mem_sdiff.mp hu).1 v (mem_sdiff.mp hv).1 huv
  · exact key u hu v hv huv
  · exact key v hv u hu huv.symm
  · exact hTT u hu v hv huv

/-- ve-domination of an exchanged set via a per-vertex cover of `N[R]`. -/
theorem ved_cover (E : EDS G D) (bad : V → Prop)
    (hcov : ∀ u, (u ∈ R ∨ ∃ c ∈ R, G.Adj c u) →
      (∃ s ∈ (D \ R) ∪ T, s = u ∨ G.Adj s u) ∨ bad u)
    (hbad : ∀ u v, G.Adj u v → bad u → bad v → False) : VeDom G ((D \ R) ∪ T) := by
  refine ved_of_local E subset_union_left fun u v huv hu hv => ?_
  rcases hcov u hu with ⟨s, hs, h⟩ | bu
  · exact ⟨s, hs, h.elim Or.inl (fun h => Or.inr (Or.inl h))⟩
  rcases hcov v hv with ⟨s, hs, h⟩ | bv
  · exact ⟨s, hs, h.elim (fun h => Or.inr (Or.inr (Or.inl h))) (fun h => Or.inr (Or.inr (Or.inr h)))⟩
  exact (hbad u v huv bu bv).elim

/-- Private edge `c s` where `c ∈ R` is the center of `s ∈ T` and `s` is the only new vertex
in the block of `c`. -/
theorem privA (E : EDS G D) (hR : R ⊆ D) (hT : ∀ t ∈ T, t ∉ D) (hi : Indep G ((D \ R) ∪ T))
    {c s : V} (hc : c ∈ R) (hcs : G.Adj c s) (hs : s ∈ T)
    (honly : ∀ s' ∈ T, G.Adj c s' → s' = s) :
    ∃ u v, G.Adj u v ∧ ∀ t ∈ (D \ R) ∪ T, Dom G t u v → t = s := by
  refine ⟨c, s, hcs, fun t ht hd => ?_⟩
  rcases hd with h | h | h | h
  · subst h
    rcases mem_union.mp ht with ht | ht
    · exact absurd hc (mem_sdiff.mp ht).2
    · exact absurd (hR hc) (hT t ht)
  · rcases mem_union.mp ht with ht | ht
    · exact absurd h (E.indep t (mem_sdiff.mp ht).1 c (hR hc))
    · exact honly t ht h.symm
  · exact h
  · exact absurd h (hi t ht s (mem_union.mpr (Or.inr hs)))

/-- Private edge `s x` where `x` is an outside neighbour of `s ∈ T`, `x` lies in the block of
some `c ∈ R`, and `s` is the only new vertex adjacent to `x`. -/
theorem privB (E : EDS G D) (hR : R ⊆ D) (hi : Indep G ((D \ R) ∪ T))
    {c s x : V} (hs : s ∈ T) (hsx : G.Adj s x) (hc : c ∈ R) (hcx : G.Adj c x) (hxT : x ∉ T)
    (honly : ∀ s' ∈ T, G.Adj s' x → s' = s) :
    ∃ u v, G.Adj u v ∧ ∀ t ∈ (D \ R) ∪ T, Dom G t u v → t = s := by
  refine ⟨s, x, hsx, fun t ht hd => ?_⟩
  rcases hd with h | h | h | h
  · exact h
  · exact absurd h (hi t ht s (mem_union.mpr (Or.inr hs)))
  · subst h
    rcases mem_union.mp ht with ht | ht
    · exact absurd (mem_sdiff.mp ht).1 (E.notin (hR hc) hcx)
    · exact absurd ht hxT
  · rcases mem_union.mp ht with ht | ht
    · have := E.uniq x t c (mem_sdiff.mp ht).1 (hR hc) h hcx
      exact absurd (this ▸ hc) (mem_sdiff.mp ht).2
    · exact honly t ht h

/-- A set whose non-centers have distinct centers, none of which is in the set, is no larger
than `D`. -/
theorem card_le_of_centers (E : EDS G D) (S : Finset V)
    (h1 : ∀ s ∈ S, ∀ s' ∈ S, s ∉ D → s' ∉ D → ∀ c ∈ D, G.Adj c s → G.Adj c s' → s = s')
    (h2 : ∀ s ∈ S, s ∉ D → ∀ c ∈ D, G.Adj c s → c ∉ S) : S.card ≤ D.card := by
  let φ : V → V := fun s => if h : s ∈ D then s else Classical.choose (E.dom s h)
  have hφD : ∀ s, s ∈ D → φ s = s := fun s h => by simp [φ, h]
  have hφN : ∀ s, s ∉ D → φ s ∈ D ∧ G.Adj (φ s) s := fun s h => by
    have := Classical.choose_spec (E.dom s h)
    simp only [φ, h, dite_false]; exact this
  apply card_le_card_of_injOn φ
  · intro s _
    by_cases h : s ∈ D
    · rw [hφD s h]; exact h
    · exact (hφN s h).1
  · intro s hs s' hs' heq
    have hs : s ∈ S := hs
    have hs' : s' ∈ S := hs'
    by_cases h : s ∈ D <;> by_cases h' : s' ∈ D
    · rwa [hφD s h, hφD s' h'] at heq
    · rw [hφD s h] at heq
      exact absurd hs (heq ▸ h2 s' hs' h' _ (hφN s' h').1 (hφN s' h').2)
    · rw [hφD s' h'] at heq
      exact absurd hs' (heq ▸ h2 s hs h _ (hφN s h).1 (hφN s h).2)
    · exact h1 s hs s' hs' h h' _ (hφN s h).1 (hφN s h).2 (heq ▸ (hφN s' h').2)

theorem pw3 {a b c : V} (hab : ¬ G.Adj a b) (hac : ¬ G.Adj a c) (hbc : ¬ G.Adj b c) :
    ∀ s ∈ ({a, b, c} : Finset V), ∀ s' ∈ ({a, b, c} : Finset V), ¬ G.Adj s s' := by
  intro s hs s' hs'
  simp only [mem_insert, mem_singleton] at hs hs'
  rcases hs with rfl | rfl | rfl <;> rcases hs' with rfl | rfl | rfl <;>
    first
    | exact G.loopless _
    | assumption
    | exact fun h => hab h.symm
    | exact fun h => hac h.symm
    | exact fun h => hbc h.symm

theorem pw4 {a b c d : V} (hab : ¬ G.Adj a b) (hac : ¬ G.Adj a c) (had : ¬ G.Adj a d)
    (hbc : ¬ G.Adj b c) (hbd : ¬ G.Adj b d) (hcd : ¬ G.Adj c d) :
    ∀ s ∈ ({a, b, c, d} : Finset V), ∀ s' ∈ ({a, b, c, d} : Finset V), ¬ G.Adj s s' := by
  intro s hs s' hs'
  simp only [mem_insert, mem_singleton] at hs hs'
  rcases hs with rfl | rfl | rfl | rfl <;> rcases hs' with rfl | rfl | rfl | rfl <;>
    first
    | exact G.loopless _
    | assumption
    | exact fun h => hab h.symm
    | exact fun h => hac h.symm
    | exact fun h => had h.symm
    | exact fun h => hbc h.symm
    | exact fun h => hbd h.symm
    | exact fun h => hcd h.symm

end WVC
