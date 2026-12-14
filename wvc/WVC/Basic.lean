import WVC.Defs

/-! # Efficient dominating sets, blocks, and the generic exchange lemmas -/

namespace WVC
open Finset Classical

variable {V : Type*} {G : SimpleGraph V}

/-- `D` is an efficient dominating set: independent, and every vertex outside `D` has exactly
one neighbour in `D` (so the closed neighbourhoods of `D` partition the vertex set). -/
structure EDS (G : SimpleGraph V) (D : Finset V) : Prop where
  indep : Indep G D
  dom : ∀ v, v ∉ D → ∃ c ∈ D, G.Adj c v
  uniq : ∀ v c c', c ∈ D → c' ∈ D → G.Adj c v → G.Adj c' v → c = c'

namespace EDS
variable {D : Finset V} (E : EDS G D)
include E

theorem notin {c p : V} (hc : c ∈ D) (h : G.Adj c p) : p ∉ D := fun hp => E.indep c hc p hp h

theorem ne {c p : V} (hc : c ∈ D) (hp : p ∉ D) : c ≠ p := fun h => hp (h ▸ hc)

/-- Vertices in blocks of different centers are different. -/
theorem ne_block {c c' s s' : V} (hc : c ∈ D) (hc' : c' ∈ D) (hne : c ≠ c') (h : G.Adj c s)
    (h' : G.Adj c' s') : s ≠ s' := fun e => hne (E.uniq s c c' hc hc' h (e ▸ h'))

/-- Blocks are independent. -/
theorem block_indep (hg : GirthGE8 G) {c p q : V} (h1 : G.Adj c p) (h2 : G.Adj c q) :
    ¬ G.Adj p q := fun h => hg.no3 c p q h1 h h2.symm

/-- At most one edge joins two blocks. -/
theorem block_edge (hg : GirthGE8 G) {c c' p p' q q' : V} (hc : c ∈ D) (hc' : c' ∈ D)
    (hne : c ≠ c') (h1 : G.Adj c p) (h1' : G.Adj c p') (h2 : G.Adj c' q) (h2' : G.Adj c' q')
    (hpq : G.Adj p q) (hpq' : G.Adj p' q') : p = p' ∧ q = q' := by
  have np := E.notin hc h1; have np' := E.notin hc h1'
  have nq := E.notin hc' h2; have nq' := E.notin hc' h2'
  by_cases e1 : p = p'
  · subst e1
    refine ⟨rfl, ?_⟩
    by_contra e2
    exact hg.no4 p q c' q' hpq h2.symm h2' hpq'.symm (E.ne hc' np).symm e2
  · exfalso
    by_cases e2 : q = q'
    · subst e2
      exact hg.no4 c p q p' h1 hpq hpq'.symm h1'.symm (E.ne hc nq) e1
    · exact hg.nb6 h1 hpq h2.symm h2' hpq'.symm h1'.symm (E.ne hc nq) (E.ne hc' np).symm e2
        (E.ne hc' np') (E.ne hc nq').symm (Ne.symm e1)

end EDS

theorem card_exch {D R T : Finset V} (hR : R ⊆ D) (hT : ∀ t ∈ T, t ∉ D) :
    ((D \ R) ∪ T).card + R.card = D.card + T.card := by
  have hdisj : Disjoint (D \ R) T := by
    rw [disjoint_left]; intro a ha hat; exact hT a hat (mem_sdiff.mp ha).1
  rw [card_union_of_disjoint hdisj, card_sdiff hR]
  have := card_le_card hR
  omega

/-- To check that an exchanged set `S ⊇ D \ R` is ve-dominating it suffices to look at edges
both of whose ends lie in `N[R]`. -/
theorem ved_of_local {D R S : Finset V} (E : EDS G D) (hS : D \ R ⊆ S)
    (hloc : ∀ u v, G.Adj u v → (u ∈ R ∨ ∃ c ∈ R, G.Adj c u) → (v ∈ R ∨ ∃ c ∈ R, G.Adj c v) →
      ∃ s ∈ S, Dom G s u v) : VeDom G S := by
  intro u v huv
  have key : ∀ w, ¬ (w ∈ R ∨ ∃ c ∈ R, G.Adj c w) → ∃ s ∈ S, s = w ∨ G.Adj s w := by
    intro w hw
    push_neg at hw
    by_cases hwD : w ∈ D
    · exact ⟨w, hS (mem_sdiff.mpr ⟨hwD, hw.1⟩), Or.inl rfl⟩
    · obtain ⟨c, hc, hcw⟩ := E.dom w hwD
      exact ⟨c, hS (mem_sdiff.mpr ⟨hc, fun h => hw.2 c h hcw⟩), Or.inr hcw⟩
  by_cases hu : u ∈ R ∨ ∃ c ∈ R, G.Adj c u
  · by_cases hv : v ∈ R ∨ ∃ c ∈ R, G.Adj c v
    · exact hloc u v huv hu hv
    · obtain ⟨s, hs, h⟩ := key v hv
      exact ⟨s, hs, h.elim (fun h => Or.inr (Or.inr (Or.inl h))) (fun h => Or.inr (Or.inr (Or.inr h)))⟩
  · obtain ⟨s, hs, h⟩ := key u hu
    exact ⟨s, hs, h.elim Or.inl (fun h => Or.inr (Or.inl h))⟩

/-- **Blocked-center lemma.** Exchange `R ⊆ D` for a larger set `T` of non-centers.  If the
result is independent and ve-dominating and every new vertex has a private edge, then some
remaining center `h` is blocked: each neighbour of `h` has a neighbour in `T`. -/
theorem blocked (hw : WellVeCovered G) {D R T : Finset V} (E : EDS G D) (hD : MinIVD G D)
    (hR : R ⊆ D) (hT : ∀ t ∈ T, t ∉ D) (hcard : R.card < T.card)
    (hi : Indep G ((D \ R) ∪ T)) (hv : VeDom G ((D \ R) ∪ T))
    (hp : ∀ t ∈ T, ∃ u v, G.Adj u v ∧ ∀ s ∈ (D \ R) ∪ T, Dom G s u v → s = t) :
    ∃ h ∈ D, h ∉ R ∧ ∀ u, G.Adj h u → ∃ t ∈ T, G.Adj u t := by
  by_contra hcon
  push_neg at hcon
  have hmin : MinIVD G ((D \ R) ∪ T) := by
    refine minIVD_of_private hi hv fun s hs => ?_
    rcases mem_union.mp hs with hs' | hs'
    · obtain ⟨hsD, hsR⟩ := mem_sdiff.mp hs'
      obtain ⟨u, hsu, hu⟩ := hcon s hsD hsR
      have huD := E.notin hsD hsu
      refine ⟨s, u, hsu, fun t ht hdom => ?_⟩
      rcases mem_union.mp ht with ht' | ht'
      · have htD := (mem_sdiff.mp ht').1
        rcases hdom with h | h | h | h
        · exact h
        · exact absurd h (E.indep t htD s hsD)
        · exact absurd (h ▸ htD) huD
        · exact E.uniq u t s htD hsD h hsu
      · rcases hdom with h | h | h | h
        · exact absurd (h ▸ hsD) (hT t ht')
        · exact absurd h (hi t ht s hs)
        · subst h; exact absurd hsu (hi s hs t ht)
        · exact absurd h.symm (hu t ht')
    · exact hp s hs'
  have h1 := hw _ _ hmin hD
  have h2 := card_exch hR hT
  omega

/-- **Efficiency lemma** (Lemma `wvc-efficient-domination` of the preprint): an independent
dominating set that is no larger than a minimal independent ve-dominating set is efficient. -/
theorem eds_of_dom (hg : GirthGE8 G) (hw : WellVeCovered G) {M₀ D' : Finset V}
    (h₀ : MinIVD G M₀) (hi : Indep G D') (hdom : ∀ v, v ∉ D' → ∃ c ∈ D', G.Adj c v)
    (hc : D'.card ≤ M₀.card) : EDS G D' := by
  refine ⟨hi, hdom, ?_⟩
  intro x c c' hcD hc'D hcx hc'x
  by_contra hne
  have hxD : x ∉ D' := fun h => hi c hcD x h hcx
  let U := D'.filter (fun u => G.Adj x u)
  have hU : U ⊆ D' := filter_subset _ _
  have hT : ∀ t ∈ ({x} : Finset V), t ∉ D' := by
    intro t ht; rw [mem_singleton] at ht; exact ht ▸ hxD
  have hcard := card_exch hU hT
  have hU2 : 2 ≤ U.card := by
    have : ({c, c'} : Finset V) ⊆ U := by
      intro t ht
      rcases mem_insert.mp ht with rfl | ht
      · exact mem_filter.mpr ⟨hcD, hcx.symm⟩
      · rw [mem_singleton] at ht; subst ht; exact mem_filter.mpr ⟨hc'D, hc'x.symm⟩
    have := card_le_card this
    rwa [card_pair hne] at this
  have memS : ∀ s, s ∈ (D' \ U) ∪ {x} ↔ (s ∈ D' ∧ ¬ G.Adj x s) ∨ s = x := by
    intro s
    simp only [mem_union, mem_sdiff, mem_singleton, U, mem_filter]
    constructor
    · rintro (⟨h1, h2⟩ | h)
      · exact Or.inl ⟨h1, fun h => h2 ⟨h1, h⟩⟩
      · exact Or.inr h
    · rintro (⟨h1, h2⟩ | h)
      · exact Or.inl ⟨h1, fun h => h2 h.2⟩
      · exact Or.inr h
  have hiS : Indep G ((D' \ U) ∪ {x}) := by
    intro u hu v hv huv
    rcases (memS u).mp hu with ⟨hu1, hu2⟩ | rfl
    · rcases (memS v).mp hv with ⟨hv1, _⟩ | rfl
      · exact hi u hu1 v hv1 huv
      · exact hu2 huv.symm
    · rcases (memS v).mp hv with ⟨_, hv2⟩ | rfl
      · exact hv2 huv
      · exact G.loopless _ huv
  have hvS : VeDom G ((D' \ U) ∪ {x}) := by
    have cover : ∀ p, (∃ s ∈ (D' \ U) ∪ {x}, s = p ∨ G.Adj s p) ∨
        (p ∉ D' ∧ p ≠ x ∧ ∃ u ∈ D', G.Adj x u ∧ G.Adj u p) := by
      intro p
      by_cases hpx : p = x
      · exact Or.inl ⟨x, (memS x).mpr (Or.inr rfl), Or.inl hpx.symm⟩
      by_cases hpD : p ∈ D'
      · by_cases hxp : G.Adj x p
        · exact Or.inl ⟨x, (memS x).mpr (Or.inr rfl), Or.inr hxp⟩
        · exact Or.inl ⟨p, (memS p).mpr (Or.inl ⟨hpD, hxp⟩), Or.inl rfl⟩
      · obtain ⟨u, hu, hup⟩ := hdom p hpD
        by_cases hxu : G.Adj x u
        · exact Or.inr ⟨hpD, hpx, u, hu, hxu, hup⟩
        · exact Or.inl ⟨u, (memS u).mpr (Or.inl ⟨hu, hxu⟩), Or.inr hup⟩
    intro p q hpq
    rcases cover p with ⟨s, hs, h⟩ | ⟨hpD, hpx, u₁, hu₁, hxu₁, hu₁p⟩
    · exact ⟨s, hs, h.elim Or.inl (fun h => Or.inr (Or.inl h))⟩
    rcases cover q with ⟨s, hs, h⟩ | ⟨hqD, hqx, u₂, hu₂, hxu₂, hu₂q⟩
    · exact ⟨s, hs, h.elim (fun h => Or.inr (Or.inr (Or.inl h))) (fun h => Or.inr (Or.inr (Or.inr h)))⟩
    exfalso
    by_cases e : u₁ = u₂
    · subst e; exact hg.no3 u₁ p q hu₁p hpq hu₂q.symm
    · exact hg.no5 x u₁ p q u₂ hxu₁ hu₁p hpq hu₂q.symm hxu₂.symm (Ne.symm hpx)
        (fun h => hqD (h ▸ hu₁)) (fun h => hpD (h ▸ hu₂)) hqx (Ne.symm e)
  have := hw.card_le h₀ hiS hvS
  simp only [card_singleton] at hcard
  omega

end WVC
