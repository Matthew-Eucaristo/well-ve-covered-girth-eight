import WVC.ThreeLow

/-! # The blocked-center exchange at a low center of a nine-cycle -/

namespace WVC
open Finset Classical

variable {V : Type*} {G : SimpleGraph V} {D : Finset V} {d a x e p q f y b : V}

macro "dn" : tactic =>
  `(tactic| first
    | assumption
    | (apply Ne.symm; assumption)
    | (intro hh; subst hh; contradiction))

/-- Let `d a x e p q f y b` be a nine-cycle through centers `d, e, f` with `deg e = 2`, and let
`t ∈ C_f \ {q, y}`.  Then there is a center `h ∉ {d, e, f}` of degree two, `C_h = {u, v}`, with
either `x ~ u, v ~ t` or `p ~ u, v ~ b`. -/
theorem gen_blocked (hg : GirthGE8 G) (hw : WellVeCovered G) (hm : MinDegTwo G) (E : EDS G D)
    (hD : MinIVD G D) (N : Nine G D d a x e p q f y b)
    (le : ∀ v, G.Adj e v → v = x ∨ v = p) {t : V} (ft : G.Adj f t) (tq : t ≠ q) (ty : t ≠ y) :
    ∃ h u v, h ∈ D ∧ h ≠ d ∧ h ≠ e ∧ h ≠ f ∧ G.Adj h u ∧ G.Adj h v ∧ u ≠ v ∧
      (∀ m, G.Adj h m → m = u ∨ m = v) ∧
      ((G.Adj x u ∧ G.Adj v t) ∨ (G.Adj p u ∧ G.Adj v b)) := by
  have hd := N.hd; have he := N.he; have hf := N.hf
  have na := N.na E hg; have nb := N.nb E hg; have nx := N.nx E hg
  have np := N.np E hg; have nq := N.nq E hg; have ny := N.ny E hg
  have nt : t ∉ D := E.notin hf ft
  have xb : x ≠ b := (E.ne_block hd he N.de N.db N.ex).symm
  have xt : x ≠ t := E.ne_block he hf N.ef N.ex ft
  have pb : p ≠ b := (E.ne_block hd he N.de N.db N.ep).symm
  have pt : p ≠ t := E.ne_block he hf N.ef N.ep ft
  have bt : b ≠ t := E.ne_block hd hf N.df N.db ft
  have nxp : ¬ G.Adj x p := E.block_indep hg N.ex N.ep
  have nxb : ¬ G.Adj x b := fun h => N.nbx E hg h.symm
  have nxt : ¬ G.Adj x t := fun h =>
    N.xp (E.block_edge hg he hf N.ef N.ex N.ep ft N.fq h N.pq).1
  have npb : ¬ G.Adj p b := fun h =>
    N.ab (E.block_edge hg hd he N.de N.da N.db N.ex N.ep N.ax h.symm).1
  have npt : ¬ G.Adj p t := fun h => tq (N.pf E hg ft h)
  have nbt : ¬ G.Adj b t := fun h => ty (N.bf E hg ft h)
  have hR : ({d, e, f} : Finset V) ⊆ D := by
    intro s hs; simp only [mem_insert, mem_singleton] at hs
    rcases hs with rfl | rfl | rfl <;> assumption
  have hT : ∀ s ∈ ({x, p, b, t} : Finset V), s ∉ D := by
    intro s hs; simp only [mem_insert, mem_singleton] at hs
    rcases hs with rfl | rfl | rfl | rfl <;> assumption
  have hxS : x ∈ (D \ {d, e, f}) ∪ ({x, p, b, t} : Finset V) := by simp
  have hpS : p ∈ (D \ {d, e, f}) ∪ ({x, p, b, t} : Finset V) := by simp
  have hbS : b ∈ (D \ {d, e, f}) ∪ ({x, p, b, t} : Finset V) := by simp
  have htS : t ∈ (D \ {d, e, f}) ∪ ({x, p, b, t} : Finset V) := by simp
  have hi : Indep G ((D \ {d, e, f}) ∪ {x, p, b, t}) := by
    refine indep_exch E ?_ (pw4 nxp nxb nxt npb npt nbt)
    intro s hs; simp only [mem_insert, mem_singleton] at hs
    rcases hs with rfl | rfl | rfl | rfl
    · exact ⟨e, by simp, he, N.ex⟩
    · exact ⟨e, by simp, he, N.ep⟩
    · exact ⟨d, by simp, hd, N.db⟩
    · exact ⟨f, by simp, hf, ft⟩
  have hv : VeDom G ((D \ {d, e, f}) ∪ {x, p, b, t}) := by
    refine ved_cover E (fun u => (G.Adj d u ∧ u ≠ b) ∨ (G.Adj f u ∧ u ≠ y)) ?_ ?_
    · intro u hu
      rcases hu with hu | ⟨c, hc, hcu⟩
      · simp only [mem_insert, mem_singleton] at hu
        rcases hu with rfl | rfl | rfl
        · exact Or.inl ⟨b, hbS, Or.inr N.db.symm⟩
        · exact Or.inl ⟨x, hxS, Or.inr N.ex.symm⟩
        · exact Or.inl ⟨t, htS, Or.inr ft.symm⟩
      · simp only [mem_insert, mem_singleton] at hc
        rcases hc with rfl | rfl | rfl
        · by_cases h : u = b
          · exact Or.inl ⟨b, hbS, Or.inl h.symm⟩
          · exact Or.inr (Or.inl ⟨hcu, h⟩)
        · rcases le u hcu with h | h
          · exact Or.inl ⟨x, hxS, Or.inl h.symm⟩
          · exact Or.inl ⟨p, hpS, Or.inl h.symm⟩
        · by_cases h : u = y
          · exact Or.inl ⟨b, hbS, Or.inr (h ▸ N.yb)⟩
          · exact Or.inr (Or.inr ⟨hcu, h⟩)
    · intro u v huv hu hv
      rcases hu with ⟨hu, hub⟩ | ⟨hu, huy⟩ <;> rcases hv with ⟨hv, hvb⟩ | ⟨hv, hvy⟩
      · exact E.block_indep hg hu hv huv
      · exact hub (E.block_edge hg hd hf N.df hu N.db hv N.fy huv N.yb).1
      · exact hvb (E.block_edge hg hd hf N.df hv N.db hu N.fy huv.symm N.yb).1
      · exact E.block_indep hg hu hv huv
  have hpriv : ∀ s ∈ ({x, p, b, t} : Finset V), ∃ u v, G.Adj u v ∧
      ∀ r ∈ (D \ {d, e, f}) ∪ ({x, p, b, t} : Finset V), Dom G r u v → r = s := by
    intro s hs; simp only [mem_insert, mem_singleton] at hs
    rcases hs with rfl | rfl | rfl | rfl
    · refine privB E hR hi (by simp) N.ax.symm (show d ∈ _ by simp) N.da ?_ ?_
      · simp only [mem_insert, mem_singleton]
        rintro (h | h | h | h)
        · exact E.ne_block hd he N.de N.da N.ex h
        · exact E.ne_block hd he N.de N.da N.ep h
        · exact N.ab h
        · exact E.ne_block hd hf N.df N.da ft h
      · intro s' hs' hadj; simp only [mem_insert, mem_singleton] at hs'
        rcases hs' with rfl | rfl | rfl | rfl
        · rfl
        · exact (N.nap E hg hadj.symm).elim
        · exact (E.block_indep hg N.db N.da hadj).elim
        · exact (N.naf E hg ft hadj.symm).elim
    · refine privB E hR hi (by simp) N.pq (show f ∈ _ by simp) N.fq ?_ ?_
      · simp only [mem_insert, mem_singleton]
        rintro (h | h | h | h)
        · exact nxp (h ▸ N.pq.symm)
        · exact G.loopless _ (h ▸ N.pq)
        · exact npb (h ▸ N.pq)
        · exact tq h.symm
      · intro s' hs' hadj; simp only [mem_insert, mem_singleton] at hs'
        rcases hs' with rfl | rfl | rfl | rfl
        · exact (N.xp (E.block_edge hg he hf N.ef N.ex N.ep N.fq N.fq hadj N.pq).1).elim
        · rfl
        · exact (N.qy (N.bf E hg N.fq hadj)).elim
        · exact (E.block_indep hg ft N.fq hadj).elim
    · refine privA E hR hT hi (show d ∈ _ by simp) N.db (by simp) ?_
      intro s' hs' hadj; simp only [mem_insert, mem_singleton] at hs'
      rcases hs' with rfl | rfl | rfl | rfl
      · exact (N.de (E.uniq _ _ _ hd he hadj N.ex)).elim
      · exact (N.de (E.uniq _ _ _ hd he hadj N.ep)).elim
      · rfl
      · exact (N.df (E.uniq _ _ _ hd hf hadj ft)).elim
    · refine privA E hR hT hi (show f ∈ _ by simp) ft (by simp) ?_
      intro s' hs' hadj; simp only [mem_insert, mem_singleton] at hs'
      rcases hs' with rfl | rfl | rfl | rfl
      · exact (N.ef (E.uniq _ _ _ he hf N.ex hadj)).elim
      · exact (N.ef (E.uniq _ _ _ he hf N.ep hadj)).elim
      · exact (N.df (E.uniq _ _ _ hd hf N.db hadj)).elim
      · rfl
  have hcard : ({d, e, f} : Finset V).card < ({x, p, b, t} : Finset V).card := by
    rw [card3 N.de N.df N.ef, card4 N.xp xb xt pb pt bt]; omega
  obtain ⟨h, hh, hhR, hblk⟩ := blocked hw E hD hR hT hcard hi hv hpriv
  simp only [mem_insert, mem_singleton, not_or] at hhR
  obtain ⟨hhd, hhe, hhf⟩ := hhR
  -- forbidden ordered pairs
  have bad : ∀ u v, G.Adj h u → G.Adj h v → u ≠ v →
      (∀ s, s ∉ D → G.Adj u s → G.Adj v s → False) ∧
      (G.Adj u x → G.Adj v p → False) ∧ (G.Adj u x → G.Adj v b → False) ∧
      (G.Adj u p → G.Adj v t → False) ∧ (G.Adj u b → G.Adj v t → False) := by
    intro u v hu hv huv
    have nu : u ∉ D := E.notin hh hu
    have nv : v ∉ D := E.notin hh hv
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro s hsD h1 h2
      exact hg.no4 s u h v h1.symm hu.symm hv h2 (by dn) huv
    · intro h1 h2
      exact N.xp (E.block_edge hg he hh (Ne.symm hhe) N.ex N.ep hu hv h1.symm h2.symm).1
    · intro h1 h2
      exact hg.nb7 h1.symm hu.symm hv h2 N.db.symm N.da N.ax (by dn) huv (by dn) (by dn)
        (Ne.symm N.ab) (by dn) (E.ne_block hd hh (Ne.symm hhd) N.da hu)
    · intro h1 h2
      exact hg.nb7 h1.symm hu.symm hv h2 ft.symm N.fq N.pq.symm (by dn) huv (by dn) (by dn)
        tq (by dn) (E.ne_block hf hh (Ne.symm hhf) N.fq hu)
    · intro h1 h2
      exact hg.nb7 h1.symm hu.symm hv h2 ft.symm N.fy N.yb.symm (by dn) huv (by dn) (by dn)
        ty (by dn) (E.ne_block hf hh (Ne.symm hhf) N.fy hu)
  have pair : ∀ u v s s', G.Adj h u → G.Adj h v → u ≠ v → s ∈ ({x, p, b, t} : Finset V) →
      s' ∈ ({x, p, b, t} : Finset V) → G.Adj u s → G.Adj v s' →
      (s = x ∧ s' = t) ∨ (s = t ∧ s' = x) ∨ (s = p ∧ s' = b) ∨ (s = b ∧ s' = p) := by
    intro u v s s' hu hv huv hs hs' h1 h2
    obtain ⟨b0, b1, b2, b3, b4⟩ := bad u v hu hv huv
    obtain ⟨c0, c1, c2, c3, c4⟩ := bad v u hv hu (Ne.symm huv)
    simp only [mem_insert, mem_singleton] at hs hs'
    rcases hs with rfl | rfl | rfl | rfl <;> rcases hs' with rfl | rfl | rfl | rfl <;>
      first
      | exact (b0 _ (hT _ (by simp)) h1 h2).elim
      | exact (b1 h1 h2).elim
      | exact (b2 h1 h2).elim
      | exact (b3 h1 h2).elim
      | exact (b4 h1 h2).elim
      | exact (c1 h2 h1).elim
      | exact (c2 h2 h1).elim
      | exact (c3 h2 h1).elim
      | exact (c4 h2 h1).elim
      | simp
  obtain ⟨u, v, huv, hu, hv'⟩ := hm h
  obtain ⟨s, hs, hus⟩ := hblk u hu
  obtain ⟨s', hs', hvs'⟩ := hblk v hv'
  have deg2 : ∀ m, G.Adj h m → m = u ∨ m = v := by
    intro m hm'
    by_contra hcon
    push_neg at hcon
    obtain ⟨s'', hs'', hms''⟩ := hblk m hm'
    have xp := N.xp
    have part : ∀ {s s1 s2 : V},
        ((s = x ∧ s1 = t) ∨ (s = t ∧ s1 = x) ∨ (s = p ∧ s1 = b) ∨ (s = b ∧ s1 = p)) →
        ((s = x ∧ s2 = t) ∨ (s = t ∧ s2 = x) ∨ (s = p ∧ s2 = b) ∨ (s = b ∧ s2 = p)) →
        s1 = s2 := by
      rintro s s1 s2 (⟨r1, r2⟩ | ⟨r1, r2⟩ | ⟨r1, r2⟩ | ⟨r1, r2⟩)
        (⟨r3, r4⟩ | ⟨r3, r4⟩ | ⟨r3, r4⟩ | ⟨r3, r4⟩) <;>
        first
        | exact r2.trans r4.symm
        | exact absurd (r1.symm.trans r3) (by dn)
    have p1 := pair u v s s' hu hv' huv hs hs' hus hvs'
    have p2 := pair u m s s'' hu hm' (Ne.symm hcon.1) hs hs'' hus hms''
    have p3 := pair v m s' s'' hv' hm' (Ne.symm hcon.2) hs' hs'' hvs' hms''
    have e1 : s' = s'' := part p1 p2
    rw [← e1] at p3
    rcases p3 with ⟨r1, r2⟩ | ⟨r1, r2⟩ | ⟨r1, r2⟩ | ⟨r1, r2⟩ <;>
      exact absurd (r1.symm.trans r2) (by dn)
  rcases pair u v s s' hu hv' huv hs hs' hus hvs' with ⟨r1, r2⟩ | ⟨r1, r2⟩ | ⟨r1, r2⟩ | ⟨r1, r2⟩
  · subst r1 r2
    exact ⟨h, u, v, hh, hhd, hhe, hhf, hu, hv', huv, deg2, Or.inl ⟨hus.symm, hvs'⟩⟩
  · subst r1 r2
    exact ⟨h, v, u, hh, hhd, hhe, hhf, hv', hu, Ne.symm huv, fun m hm' => (deg2 m hm').symm,
      Or.inl ⟨hvs'.symm, hus⟩⟩
  · subst r1 r2
    exact ⟨h, u, v, hh, hhd, hhe, hhf, hu, hv', huv, deg2, Or.inr ⟨hus.symm, hvs'⟩⟩
  · subst r1 r2
    exact ⟨h, v, u, hh, hhd, hhe, hhf, hv', hu, Ne.symm huv, fun m hm' => (deg2 m hm').symm,
      Or.inr ⟨hvs'.symm, hus⟩⟩

end WVC
