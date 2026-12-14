/-!
# The shrinking exchange (Lemma 1 of proof.tex), formalised without Mathlib

Setting: a graph `adj` on `V`, a set `D` of "centers" such that every vertex outside `D`
has exactly one neighbour in `D` (efficient domination) and `D` is independent.
`d e f` are distinct centers, `e` has exactly the two neighbours `x z`, and
`a ∈ N(d)`, `w ∈ N(f)` with `a ~ x`, `z ~ w`.

The girth hypothesis of the paper is replaced by the local facts it is used for
(blocks are independent, at most one edge between two blocks).  If every edge between
`N(d)` and `N(f)` is incident with `a` or `w`, then

  `S = (D \ {d,e,f}) ∪ {a,w}`

is independent and vertex-edge dominating.  It has one vertex fewer than `D`.

This file formalises ONLY this step.  The full theorem (no well-ve-covered graph with
minimum degree ≥ 2 and girth 8) is proved on paper in `proof.tex`; it is not formalised.
-/

namespace WVE

variable {V : Type} (adj : V → V → Prop) (D : V → Prop)

/-- `s` vertex-edge dominates the edge `uv`: `s ∈ N[u] ∪ N[v]`. -/
def VeDom (s u v : V) : Prop := s = u ∨ adj s u ∨ s = v ∨ adj s v

/-- The exchanged set `(D \ {d,e,f}) ∪ {a,w}`. -/
def S (d e f a w : V) (v : V) : Prop := (D v ∧ v ≠ d ∧ v ≠ e ∧ v ≠ f) ∨ v = a ∨ v = w

theorem shrink_exchange
    (symm : ∀ u v, adj u v → adj v u)
    (indepD : ∀ u v, D u → D v → ¬ adj u v)
    (dom : ∀ v, ¬ D v → ∃ c, D c ∧ adj c v)
    (uniq : ∀ v c c', ¬ D v → D c → D c' → adj c v → adj c' v → c = c')
    (block_indep : ∀ c p q, D c → adj c p → adj c q → ¬ adj p q)
    (d e f a x z w : V)
    (hd : D d) (he : D e) (hf : D f)
    (hde : d ≠ e) (hef : e ≠ f) (hdf : d ≠ f)
    (hda : adj d a) (hex : adj e x) (hez : adj e z) (hfw : adj f w)
    (hax : adj a x) (hzw : adj z w)
    (dege : ∀ v, adj e v → v = x ∨ v = z)
    (haw : ¬ adj a w)
    (cross : ∀ p q, adj d p → adj f q → adj p q → p = a ∨ q = w) :
    (∀ u v, S D d e f a w u → S D d e f a w v → ¬ adj u v) ∧
    (∀ u v, adj u v → ∃ s, S D d e f a w s ∧ VeDom adj s u v) := by
  have nDa : ¬ D a := fun h => indepD d a hd h hda
  have nDw : ¬ D w := fun h => indepD f w hf h hfw
  have Sa : S D d e f a w a := Or.inr (Or.inl rfl)
  have Sw : S D d e f a w w := Or.inr (Or.inr rfl)
  constructor
  · -- independence
    intro u v hu hv huv
    have key : ∀ p q, (D p ∧ p ≠ d ∧ p ≠ e ∧ p ≠ f) → (q = a ∨ q = w) → ¬ adj p q := by
      intro p q hp hq hpq
      rcases hq with rfl | rfl
      · exact hp.2.1 (uniq q p d nDa hp.1 hd hpq hda)
      · exact hp.2.2.2 (uniq q p f nDw hp.1 hf hpq hfw)
    rcases hu with hu | hu
    · rcases hv with hv | hv
      · exact indepD u v hu.1 hv.1 huv
      · exact key u v hu hv huv
    · rcases hv with hv | hv
      · exact key v u hv hu (symm u v huv)
      · rcases hu with rfl | rfl
        · rcases hv with rfl | rfl
          · exact block_indep d _ _ hd hda hda huv
          · exact haw huv
        · rcases hv with rfl | rfl
          · exact haw (symm u v huv)
          · exact block_indep f _ _ hf hfw hfw huv
  · -- vertex-edge domination
    -- every vertex is dominated by `S`, or is `e`, or is a non-`a` vertex of `N(d)`,
    -- or a non-`w` vertex of `N(f)`
    have cover : ∀ u, (∃ s, S D d e f a w s ∧ (s = u ∨ adj s u)) ∨ u = e ∨
        (adj d u ∧ u ≠ a) ∨ (adj f u ∧ u ≠ w) := by
      intro u
      have centre : ∀ c, D c → (c = u ∨ adj c u) →
          (∃ s, S D d e f a w s ∧ (s = u ∨ adj s u)) ∨ u = e ∨
            (adj d u ∧ u ≠ a) ∨ (adj f u ∧ u ≠ w) := by
        intro c hc hcu
        rcases Classical.em (c = d) with rfl | hcd
        · rcases hcu with rfl | hcu
          · exact Or.inl ⟨a, Sa, Or.inr (symm _ _ hda)⟩
          · rcases Classical.em (u = a) with rfl | hua
            · exact Or.inl ⟨u, Sa, Or.inl rfl⟩
            · exact Or.inr (Or.inr (Or.inl ⟨hcu, hua⟩))
        · rcases Classical.em (c = e) with rfl | hce
          · rcases hcu with rfl | hcu
            · exact Or.inr (Or.inl rfl)
            · rcases dege u hcu with rfl | rfl
              · exact Or.inl ⟨a, Sa, Or.inr hax⟩
              · exact Or.inl ⟨w, Sw, Or.inr (symm _ _ hzw)⟩
          · rcases Classical.em (c = f) with rfl | hcf
            · rcases hcu with rfl | hcu
              · exact Or.inl ⟨w, Sw, Or.inr (symm _ _ hfw)⟩
              · rcases Classical.em (u = w) with rfl | huw
                · exact Or.inl ⟨u, Sw, Or.inl rfl⟩
                · exact Or.inr (Or.inr (Or.inr ⟨hcu, huw⟩))
            · exact Or.inl ⟨c, Or.inl ⟨hc, hcd, hce, hcf⟩, hcu⟩
      rcases Classical.em (D u) with hu | hu
      · exact centre u hu (Or.inl rfl)
      · obtain ⟨c, hc, hcu⟩ := dom u hu
        exact centre c hc (Or.inr hcu)
    intro u v huv
    have fromU : (∃ s, S D d e f a w s ∧ (s = u ∨ adj s u)) →
        ∃ s, S D d e f a w s ∧ VeDom adj s u v := by
      intro ⟨s, hs, h⟩
      exact ⟨s, hs, h.elim Or.inl (fun h => Or.inr (Or.inl h))⟩
    have fromV : (∃ s, S D d e f a w s ∧ (s = v ∨ adj s v)) →
        ∃ s, S D d e f a w s ∧ VeDom adj s u v := by
      intro ⟨s, hs, h⟩
      exact ⟨s, hs, h.elim (fun h => Or.inr (Or.inr (Or.inl h))) (fun h => Or.inr (Or.inr (Or.inr h)))⟩
    -- a neighbour of `e` is `x` or `z`, both dominated
    have nbrE : ∀ t, adj e t → ∃ s, S D d e f a w s ∧ (s = t ∨ adj s t) := by
      intro t ht
      rcases dege t ht with rfl | rfl
      · exact ⟨a, Sa, Or.inr hax⟩
      · exact ⟨w, Sw, Or.inr (symm _ _ hzw)⟩
    rcases cover u with h | rfl | ⟨hu, hua⟩ | ⟨hu, huw⟩
    · exact fromU h
    · exact fromV (nbrE v huv)
    · rcases cover v with h | rfl | ⟨hv, hva⟩ | ⟨hv, hvw⟩
      · exact fromV h
      · exact fromU (nbrE u (symm _ _ huv))
      · exact absurd huv (block_indep d u v hd hu hv)
      · rcases cross u v hu hv huv with h | h
        · exact absurd h hua
        · exact absurd h hvw
    · rcases cover v with h | rfl | ⟨hv, hva⟩ | ⟨hv, hvw⟩
      · exact fromV h
      · exact fromU (nbrE u (symm _ _ huv))
      · rcases cross v u hv hu (symm _ _ huv) with h | h
        · exact absurd h hva
        · exact absurd h huw
      · exact absurd huv (block_indep f u v hf hu hv)

end WVE

#print axioms WVE.shrink_exchange
