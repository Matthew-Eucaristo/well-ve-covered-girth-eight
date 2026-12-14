import WVC.Basic

/-! # A minimal independent ve-dominating set that is dominating
(Proposition `domination-bridge` of arXiv:2612.08962) -/

namespace WVC
open Finset Classical

variable {V : Type*} {G : SimpleGraph V}

/-- `u` is dominated by `D`. -/
def Dm (G : SimpleGraph V) (D : Finset V) (u : V) : Prop := u ∈ D ∨ ∃ c ∈ D, G.Adj c u

/-- `p` is a private neighbour of `v ∈ D`. -/
def Pr (G : SimpleGraph V) (D : Finset V) (v p : V) : Prop :=
  p ∉ D ∧ G.Adj v p ∧ ∀ c ∈ D, G.Adj c p → c = v

/-- `p` is a private neighbour of `v` with an undominated neighbour. -/
def Av (G : SimpleGraph V) (D : Finset V) (v p : V) : Prop :=
  Pr G D v p ∧ ∃ z, G.Adj p z ∧ ¬ Dm G D z

theorem ved_iff {D : Finset V} : VeDom G D ↔ ∀ u v, G.Adj u v → Dm G D u ∨ Dm G D v := by
  constructor
  · intro h u v huv
    obtain ⟨s, hs, hd⟩ := h u v huv
    rcases hd with h | h | h | h
    · exact Or.inl (Or.inl (h ▸ hs))
    · exact Or.inl (Or.inr ⟨s, hs, h⟩)
    · exact Or.inr (Or.inl (h ▸ hs))
    · exact Or.inr (Or.inr ⟨s, hs, h⟩)
  · intro h u v huv
    rcases h u v huv with (h | ⟨c, hc, h⟩) | (h | ⟨c, hc, h⟩)
    · exact ⟨u, h, Or.inl rfl⟩
    · exact ⟨c, hc, Or.inr (Or.inl h)⟩
    · exact ⟨v, h, Or.inr (Or.inr (Or.inl rfl))⟩
    · exact ⟨c, hc, Or.inr (Or.inr (Or.inr h))⟩

theorem Pr.ne_of_ne {D : Finset V} {v d p t : V} (h1 : Pr G D v p) (h2 : Pr G D d t)
    (hd : d ∈ D) (hvd : v ≠ d) : p ≠ t := fun h => hvd (h1.2.2 d hd (h ▸ h2.2.1)).symm

theorem exists_priv {D : Finset V} (hD : MinIVD G D) {d : V} (hd : d ∈ D) : ∃ u, Pr G D d u := by
  obtain ⟨a, b, hab, hp⟩ := hD.private hd
  have key : ∀ a b, G.Adj a b → (∀ t ∈ D, Dom G t a b → t = d) → (d = a ∨ G.Adj d a) →
      ∃ u, Pr G D d u := by
    intro a b hab hp h
    rcases h with rfl | h
    · refine ⟨b, fun hb => hD.1 d hd b hb hab, hab, fun c hc hcb => ?_⟩
      exact hp c hc (Or.inr (Or.inr (Or.inr hcb)))
    · refine ⟨a, fun ha => hD.1 d hd a ha h, h, fun c hc hca => ?_⟩
      exact hp c hc (Or.inr (Or.inl hca))
  obtain ⟨s, hs, hsd⟩ := hD.2.1 a b hab
  have := hp s hs hsd
  subst this
  rcases hsd with h | h | h | h
  · exact key a b hab hp (Or.inl h)
  · exact key a b hab hp (Or.inr h)
  · refine key b a hab.symm (fun t ht hd' => hp t ht ?_) (Or.inl h)
    rcases hd' with h | h | h | h
    exacts [Or.inr (Or.inr (Or.inl h)), Or.inr (Or.inr (Or.inr h)), Or.inl h, Or.inr (Or.inl h)]
  · refine key b a hab.symm (fun t ht hd' => hp t ht ?_) (Or.inr h)
    rcases hd' with h | h | h | h
    exacts [Or.inr (Or.inr (Or.inl h)), Or.inr (Or.inr (Or.inr h)), Or.inl h, Or.inr (Or.inl h)]

section swaps
variable {D X : Finset V} {v : V}

theorem indep_swap (hi : Indep G D) (hXD : ∀ x ∈ X, ∀ c ∈ D, G.Adj c x → c = v)
    (hXX : ∀ x ∈ X, ∀ x' ∈ X, ¬ G.Adj x x') : Indep G ((D \ {v}) ∪ X) := by
  have key : ∀ u ∈ D \ {v}, ∀ x ∈ X, ¬ G.Adj u x := by
    intro u hu x hx hux
    have := hXD x hx u (mem_sdiff.mp hu).1 hux
    exact (mem_sdiff.mp hu).2 (mem_singleton.mpr this)
  intro a ha b hb hab
  rcases mem_union.mp ha with ha | ha <;> rcases mem_union.mp hb with hb | hb
  · exact hi a (mem_sdiff.mp ha).1 b (mem_sdiff.mp hb).1 hab
  · exact key a ha b hb hab
  · exact key b hb a ha hab.symm
  · exact hXX a ha b hb hab

/-- After replacing `v` by `X`, the set is still ve-dominating provided `v` and all vertices
of `A_v` are dominated. -/
theorem ved_swap (hg : GirthGE8 G) (hD : VeDom G D) {S : Finset V} (hS : D \ {v} ⊆ S)
    (hv : Dm G S v) (hcov : ∀ u, Av G D v u → Dm G S u) : VeDom G S := by
  rw [ved_iff]
  have hD' := ved_iff.mp hD
  have cover : ∀ u, Dm G S u ∨ (¬ Dm G D u ∨ (Pr G D v u ∧ ¬ Av G D v u)) := by
    intro u
    by_cases hu : Dm G D u
    · rcases hu with hu | ⟨c, hc, hcu⟩
      · by_cases h : u = v
        · exact Or.inl (h ▸ hv)
        · exact Or.inl (Or.inl (hS (mem_sdiff.mpr ⟨hu, by simpa using h⟩)))
      · by_cases huD : u ∈ D
        · by_cases h : u = v
          · exact Or.inl (h ▸ hv)
          · exact Or.inl (Or.inl (hS (mem_sdiff.mpr ⟨huD, by simpa using h⟩)))
        by_cases h : ∃ c ∈ D, c ≠ v ∧ G.Adj c u
        · obtain ⟨c', hc', hne, hadj⟩ := h
          exact Or.inl (Or.inr ⟨c', hS (mem_sdiff.mpr ⟨hc', by simpa using hne⟩), hadj⟩)
        · push_neg at h
          have hP : Pr G D v u := by
            refine ⟨huD, ?_, fun c' hc' hadj => by_contra fun hne => h c' hc' hne hadj⟩
            have : c = v := by_contra fun hne => h c hc hne hcu
            exact this ▸ hcu
          by_cases hA : Av G D v u
          · exact Or.inl (hcov u hA)
          · exact Or.inr (Or.inr ⟨hP, hA⟩)
    · exact Or.inr (Or.inl hu)
  intro a b hab
  rcases cover a with h | ha
  · exact Or.inl h
  rcases cover b with h | hb
  · exact Or.inr h
  exfalso
  rcases ha with ha | ⟨ha, ha'⟩ <;> rcases hb with hb | ⟨hb, hb'⟩
  · rcases hD' a b hab with h | h
    exacts [ha h, hb h]
  · exact hb' ⟨hb, a, hab.symm, ha⟩
  · exact ha' ⟨ha, b, hab, hb⟩
  · exact hg.no3 v a b ha.2.1 hab hb.2.1.symm

/-- Old centers keep a private edge. -/
theorem priv_keep (hi : Indep G D) (hXD : ∀ x ∈ X, ∀ c ∈ D, G.Adj c x → c = v) {d u : V}
    (hd : d ∈ D) (hdv : d ≠ v) (hu : Pr G D d u) (hux : ∀ x ∈ X, ¬ G.Adj x u) (huX : u ∉ X) :
    ∃ a b, G.Adj a b ∧ ∀ s ∈ (D \ {v}) ∪ X, Dom G s a b → s = d := by
  refine ⟨d, u, hu.2.1, fun s hs hdom => ?_⟩
  rcases mem_union.mp hs with hs | hs
  · have hsD := (mem_sdiff.mp hs).1
    rcases hdom with h | h | h | h
    · exact h
    · exact absurd h (hi s hsD d hd)
    · exact absurd (h ▸ hsD) hu.1
    · exact hu.2.2 s hsD h
  · rcases hdom with h | h | h | h
    · exact h
    · exact absurd (hXD s hs d hd h.symm) hdv
    · exact absurd (h ▸ hs) huX
    · exact absurd h (hux s hs)

/-- New vertices get a private edge `a x`. -/
theorem priv_new {a x : V} (hax : G.Adj a x) (hx : x ∈ X) (ha : a ∉ X)
    (haD : ∀ c ∈ D, c ≠ v → c ≠ a ∧ ¬ G.Adj c a) (hxD : ∀ c ∈ D, c ≠ v → c ≠ x ∧ ¬ G.Adj c x)
    (haX : ∀ x' ∈ X, G.Adj x' a → x' = x) (hxX : ∀ x' ∈ X, ¬ G.Adj x' x) :
    ∃ a b, G.Adj a b ∧ ∀ s ∈ (D \ {v}) ∪ X, Dom G s a b → s = x := by
  refine ⟨a, x, hax, fun s hs hdom => ?_⟩
  rcases mem_union.mp hs with hs | hs
  · have hsD := (mem_sdiff.mp hs).1
    have hsv : s ≠ v := by simpa using (mem_sdiff.mp hs).2
    rcases hdom with h | h | h | h
    · exact absurd h (haD s hsD hsv).1
    · exact absurd h (haD s hsD hsv).2
    · exact h
    · exact absurd h (hxD s hsD hsv).2
  · rcases hdom with h | h | h | h
    · exact absurd (h ▸ hs) ha
    · exact haX s hs h
    · exact h
    · exact absurd h (hxX s hs)

end swaps

variable [Fintype V]

/-- The closed neighbourhood of `D`. -/
noncomputable def NB (G : SimpleGraph V) (D : Finset V) : Finset V := univ.filter (Dm G D)

/-- Minimal independent ve-dominating sets with `|N[D]|` maximum. -/
def Best (G : SimpleGraph V) (D : Finset V) : Prop :=
  MinIVD G D ∧ ∀ D', MinIVD G D' → (NB G D').card ≤ (NB G D).card

/-- Step 1: singleton private-neighbour swap. -/
theorem swap1 (hw : WellVeCovered G) {D : Finset V} (hB : Best G D) {v p : V} (hv : v ∈ D)
    (hp : Pr G D v p) (huniq : ∀ p', Pr G D v p' → p' = p) :
    Best G ((D \ {v}) ∪ {p}) ∧ (∀ u, Dm G ((D \ {v}) ∪ {p}) u ↔ Dm G D u) := by
  have hD := hB.1
  have hpS : p ∈ (D \ {v}) ∪ ({p} : Finset V) := by simp
  have hi : Indep G ((D \ {v}) ∪ {p}) := by
    refine indep_swap hD.1 ?_ ?_
    · intro x hx c hc hcx; rw [mem_singleton] at hx; subst hx; exact hp.2.2 c hc hcx
    · intro x hx x' hx'; rw [mem_singleton] at hx hx'; subst hx hx'; exact G.loopless _
  have sup : ∀ u, Dm G D u → Dm G ((D \ {v}) ∪ {p}) u := by
    intro u hu
    by_cases huv : u = v
    · exact Or.inr ⟨p, hpS, huv ▸ hp.2.1.symm⟩
    by_cases huD : u ∈ D
    · exact Or.inl (mem_union.mpr (Or.inl (mem_sdiff.mpr ⟨huD, by simpa using huv⟩)))
    by_cases h : ∃ c ∈ D, c ≠ v ∧ G.Adj c u
    · obtain ⟨c, hc, hne, hadj⟩ := h
      exact Or.inr ⟨c, mem_union.mpr (Or.inl (mem_sdiff.mpr ⟨hc, by simpa using hne⟩)), hadj⟩
    · push_neg at h
      rcases hu with hu | ⟨c, hc, hcu⟩
      · exact absurd hu huD
      have : c = v := by_contra fun hne => h c hc hne hcu
      have hP : Pr G D v u :=
        ⟨huD, this ▸ hcu, fun c' hc' hadj => by_contra fun hne => h c' hc' hne hadj⟩
      exact Or.inl (huniq u hP ▸ hpS)
  have hved : VeDom G ((D \ {v}) ∪ {p}) := by
    rw [ved_iff]; intro a b hab
    rcases ved_iff.mp hD.2.1 a b hab with h | h
    exacts [Or.inl (sup a h), Or.inr (sup b h)]
  have hcard := card_exch (D := D) (R := {v}) (T := {p}) (by simpa using hv)
    (by intro t ht; rw [mem_singleton] at ht; exact ht ▸ hp.1)
  simp only [card_singleton] at hcard
  have hmin : MinIVD G ((D \ {v}) ∪ {p}) := hw.min_of_card_le hD hi hved (by omega)
  have hsub : NB G D ⊆ NB G ((D \ {v}) ∪ {p}) := by
    intro u hu; simp only [NB, mem_filter, mem_univ, true_and] at hu ⊢; exact sup u hu
  have heq : NB G D = NB G ((D \ {v}) ∪ {p}) := eq_of_subset_of_card_le hsub (hB.2 _ hmin)
  refine ⟨⟨hmin, fun D' hD' => heq ▸ hB.2 D' hD'⟩, fun u => ⟨fun h => ?_, sup u⟩⟩
  have : u ∈ NB G ((D \ {v}) ∪ {p}) := by simp only [NB, mem_filter, mem_univ, true_and]; exact h
  rw [← heq] at this
  simpa [NB] using this

/-- Private neighbours of `v` after a singleton swap at `d`. -/
theorem swap_priv (hg : GirthGE8 G) {D : Finset V} (hi : Indep G D) {v d t q : V} (hv : v ∈ D)
    (hd : d ∈ D) (hvd : v ≠ d) (ht : Pr G D d t) (hq : Pr G D v q) (hqt : G.Adj q t) (s : V) :
    Pr G ((D \ {d}) ∪ {t}) v s ↔ (Pr G D v s ∧ s ≠ q) := by
  have htS : t ∈ (D \ {d}) ∪ ({t} : Finset V) := by simp
  have mem : ∀ c, c ∈ (D \ {d}) ∪ ({t} : Finset V) ↔ (c ∈ D ∧ c ≠ d) ∨ c = t := by
    intro c; simp
  have tv : t ≠ v := fun h => ht.1 (h ▸ hv)
  constructor
  · rintro ⟨h1, h2, h3⟩
    have hsD : s ∉ D := by
      intro hs
      refine h1 ((mem s).mpr (Or.inl ⟨hs, fun h => ?_⟩))
      exact hi v hv d hd (h ▸ h2)
    have hsq : s ≠ q := by
      intro h; subst h
      exact tv (h3 t htS hqt.symm)
    refine ⟨⟨hsD, h2, fun c hc hcs => ?_⟩, hsq⟩
    by_cases hcd : c = d
    · subst hcd
      exfalso
      have st : s ≠ t := fun h => h1 (h ▸ htS)
      exact hg.no5 v s c t q h2 hcs.symm ht.2.1 hqt.symm hq.2.1.symm hvd st
        (fun h => hq.1 (h ▸ hc)) tv
        (Ne.symm hsq)
    · exact h3 c ((mem c).mpr (Or.inl ⟨hc, hcd⟩)) hcs
  · rintro ⟨⟨h1, h2, h3⟩, hsq⟩
    have st : s ≠ t := Pr.ne_of_ne ⟨h1, h2, h3⟩ ht hd hvd
    refine ⟨fun h => ?_, h2, fun c hc hcs => ?_⟩
    · rcases (mem s).mp h with ⟨h, _⟩ | h
      exacts [h1 h, st h]
    · rcases (mem c).mp hc with ⟨hc, _⟩ | rfl
      · exact h3 c hc hcs
      · exact (hg.no4 v q c s hq.2.1 hqt hcs h2.symm (Ne.symm tv) (Ne.symm hsq)).elim

end WVC
