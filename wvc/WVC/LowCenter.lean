import WVC.Main

/-! # Every efficient dominating set has a center of degree two (Lemma `low-center`) -/

namespace WVC
open Finset Classical

variable {V : Type*} {G : SimpleGraph V} {D : Finset V}

theorem low_center [Nonempty V] (hg : GirthGE8 G) (hw : WellVeCovered G) (hm : MinDegTwo G)
    (E : EDS G D) : ∃ c ∈ D, ∃ u v, ∀ m, G.Adj c m → m = u ∨ m = v := by
  have hD := E.minIVD hm
  by_contra hcon
  push_neg at hcon
  have H3 : ∀ c ∈ D, ∀ u v, ∃ m, G.Adj c m ∧ m ≠ u ∧ m ≠ v := hcon
  have out : ∀ {c s : V}, c ∈ D → G.Adj c s → ∃ r, G.Adj s r ∧ r ∉ D := by
    intro c s hc hcs
    obtain ⟨r1, r2, r12, h1, h2⟩ := hm s
    by_cases h : r1 = c
    · refine ⟨r2, h2, fun hr => ?_⟩
      exact r12 (h.trans (E.uniq s c r2 hc hr hcs h2.symm))
    · exact ⟨r1, h1, fun hr => h (E.uniq s r1 c hr hc h1.symm hcs)⟩
  obtain ⟨d, hd⟩ : ∃ d, d ∈ D := by
    obtain ⟨v0⟩ := ‹Nonempty V›
    by_cases h : v0 ∈ D
    · exact ⟨v0, h⟩
    · obtain ⟨c, hc, _⟩ := E.dom v0 h; exact ⟨c, hc⟩
  obtain ⟨a, b, ab, da, db⟩ := hm d
  obtain ⟨x, ax, nx⟩ := out hd da
  obtain ⟨y, hby, ny⟩ := out hd db
  obtain ⟨e, he, ex⟩ := E.dom x nx
  obtain ⟨f, hf, fy⟩ := E.dom y ny
  have na := E.notin hd da; have nb := E.notin hd db
  have de : d ≠ e := fun h => E.block_indep hg da (h ▸ ex) ax
  have df : d ≠ f := fun h => E.block_indep hg db (h ▸ fy) hby
  have ef : e ≠ f := fun h => ab (E.block_edge hg hd he de da db ex (h ▸ fy) ax hby).1
  obtain ⟨z, w, ez, zx, fw, wy, nzw, cov⟩ : ∃ z w, G.Adj e z ∧ z ≠ x ∧ G.Adj f w ∧ w ≠ y ∧
      ¬ G.Adj z w ∧ ∀ z1 w1, G.Adj e z1 → G.Adj f w1 → G.Adj z1 w1 → z1 = z := by
    by_cases hedge : ∃ z0 w0, G.Adj e z0 ∧ G.Adj f w0 ∧ G.Adj z0 w0
    · obtain ⟨z0, w0, ez0, fw0, zw0⟩ := hedge
      have nw0 := E.notin hf fw0
      have z0x : z0 ≠ x := by
        intro h; subst h
        by_cases hw0 : w0 = y
        · subst hw0
          exact hg.nb5 ax zw0 hby.symm db.symm da (E.ne_block hd hf df da fw0)
            (E.ne_block hd he de db ez0).symm (E.ne hd nw0).symm ab.symm (E.ne hd nx)
        · exact hg.nb7 da ax zw0 fw0.symm fy hby.symm db.symm (E.ne hd nx)
            (E.ne_block hd hf df da fw0) (E.ne hf nx).symm hw0 (E.ne hf nb) (E.ne hd ny).symm
            ab.symm
      obtain ⟨w, fw, wy, ww0⟩ := H3 f hf y w0
      refine ⟨z0, w, ez0, z0x, fw, wy, ?_, ?_⟩
      · intro h
        exact ww0 (E.block_edge hg he hf ef ez0 ez0 fw fw0 h zw0).2
      · intro z1 w1 ez1 fw1 h
        exact (E.block_edge hg he hf ef ez1 ez0 fw1 fw0 h zw0).1
    · push_neg at hedge
      obtain ⟨z, ez, zx, _⟩ := H3 e he x x
      obtain ⟨w, fw, wy, _⟩ := H3 f hf y y
      exact ⟨z, w, ez, zx, fw, wy, hedge z w ez fw, fun z1 w1 h1 h2 h3 => (hedge z1 w1 h1 h2 h3).elim⟩
  have nz := E.notin he ez; have nw := E.notin hf fw
  have az : a ≠ z := E.ne_block hd he de da ez
  have aw : a ≠ w := E.ne_block hd hf df da fw
  have bz : b ≠ z := E.ne_block hd he de db ez
  have bw : b ≠ w := E.ne_block hd hf df db fw
  have zw : z ≠ w := E.ne_block he hf ef ez fw
  have nab : ¬ G.Adj a b := E.block_indep hg da db
  have naz : ¬ G.Adj a z := fun h => zx (E.block_edge hg hd he de da da ex ez ax h).2.symm
  have naw : ¬ G.Adj a w := fun h => ab (E.block_edge hg hd hf df da db fw fy h hby).1
  have nbz : ¬ G.Adj b z := fun h => ab (E.block_edge hg hd he de da db ex ez ax h).1
  have nbw : ¬ G.Adj b w := fun h => wy (E.block_edge hg hd hf df db db fy fw hby h).2.symm
  have nxw : ¬ G.Adj x w := fun h =>
    hg.nb7 da ax h fw.symm fy hby.symm db.symm (E.ne hd nx) aw (E.ne hf nx).symm wy (E.ne hf nb)
      (E.ne hd ny).symm ab.symm
  have nyz : ¬ G.Adj y z := fun h =>
    hg.nb7 db hby h ez.symm ex ax.symm da.symm (E.ne hd ny) bz (E.ne he ny).symm zx (E.ne he na)
      (E.ne hd nx).symm ab
  have hR : ({d, e, f} : Finset V) ⊆ D := by
    intro s hs; simp only [mem_insert, mem_singleton] at hs
    rcases hs with rfl | rfl | rfl <;> assumption
  have hT : ∀ s ∈ ({a, b, z, w} : Finset V), s ∉ D := by
    intro s hs; simp only [mem_insert, mem_singleton] at hs
    rcases hs with rfl | rfl | rfl | rfl <;> assumption
  have haS : a ∈ (D \ {d, e, f}) ∪ ({a, b, z, w} : Finset V) := by simp
  have hbS : b ∈ (D \ {d, e, f}) ∪ ({a, b, z, w} : Finset V) := by simp
  have hzS : z ∈ (D \ {d, e, f}) ∪ ({a, b, z, w} : Finset V) := by simp
  have hwS : w ∈ (D \ {d, e, f}) ∪ ({a, b, z, w} : Finset V) := by simp
  have hi : Indep G ((D \ {d, e, f}) ∪ {a, b, z, w}) := by
    refine indep_exch E ?_ (pw4 nab naz naw nbz nbw nzw)
    intro s hs; simp only [mem_insert, mem_singleton] at hs
    rcases hs with rfl | rfl | rfl | rfl
    · exact ⟨d, by simp, hd, da⟩
    · exact ⟨d, by simp, hd, db⟩
    · exact ⟨e, by simp, he, ez⟩
    · exact ⟨f, by simp, hf, fw⟩
  have hv : VeDom G ((D \ {d, e, f}) ∪ {a, b, z, w}) := by
    refine ved_cover E (fun u => (G.Adj d u ∧ u ≠ a ∧ u ≠ b) ∨ (G.Adj e u ∧ u ≠ z) ∨
      (G.Adj f u ∧ u ≠ w)) ?_ ?_
    · intro u hu
      rcases hu with hu | ⟨c, hc, hcu⟩
      · simp only [mem_insert, mem_singleton] at hu
        rcases hu with rfl | rfl | rfl
        · exact Or.inl ⟨a, haS, Or.inr da.symm⟩
        · exact Or.inl ⟨z, hzS, Or.inr ez.symm⟩
        · exact Or.inl ⟨w, hwS, Or.inr fw.symm⟩
      · simp only [mem_insert, mem_singleton] at hc
        rcases hc with rfl | rfl | rfl
        · by_cases h : u = a
          · exact Or.inl ⟨a, haS, Or.inl h.symm⟩
          by_cases h' : u = b
          · exact Or.inl ⟨b, hbS, Or.inl h'.symm⟩
          · exact Or.inr (Or.inl ⟨hcu, h, h'⟩)
        · by_cases h : u = z
          · exact Or.inl ⟨z, hzS, Or.inl h.symm⟩
          · exact Or.inr (Or.inr (Or.inl ⟨hcu, h⟩))
        · by_cases h : u = w
          · exact Or.inl ⟨w, hwS, Or.inl h.symm⟩
          · exact Or.inr (Or.inr (Or.inr ⟨hcu, h⟩))
    · intro u v huv hu hv
      rcases hu with ⟨hu, hua, hub⟩ | ⟨hu, huz⟩ | ⟨hu, huw⟩ <;>
        rcases hv with ⟨hv, hva, hvb⟩ | ⟨hv, hvz⟩ | ⟨hv, hvw⟩
      · exact E.block_indep hg hu hv huv
      · exact hua (E.block_edge hg hd he de hu da hv ex huv ax).1
      · exact hub (E.block_edge hg hd hf df hu db hv fy huv hby).1
      · exact hva (E.block_edge hg hd he de hv da hu ex huv.symm ax).1
      · exact E.block_indep hg hu hv huv
      · exact huz (cov u v hu hv huv)
      · exact hvb (E.block_edge hg hd hf df hv db hu fy huv.symm hby).1
      · exact hvz (cov v u hv hu huv.symm)
      · exact E.block_indep hg hu hv huv
  have hpriv : ∀ s ∈ ({a, b, z, w} : Finset V), ∃ u v, G.Adj u v ∧
      ∀ r ∈ (D \ {d, e, f}) ∪ ({a, b, z, w} : Finset V), Dom G r u v → r = s := by
    intro s hs; simp only [mem_insert, mem_singleton] at hs
    rcases hs with rfl | rfl | rfl | rfl
    · refine privB E hR hi (by simp) ax (show e ∈ _ by simp) ex ?_ ?_
      · simp only [mem_insert, mem_singleton]
        rintro (h | h | h | h)
        · exact G.loopless _ (h ▸ ax)
        · exact nab (h ▸ ax)
        · exact zx h.symm
        · exact E.ne_block he hf ef ex fw h
      · intro s' hs' hadj; simp only [mem_insert, mem_singleton] at hs'
        rcases hs' with rfl | rfl | rfl | rfl
        · rfl
        · exact (ab (E.block_edge hg hd he de da db ex ex ax hadj).1).elim
        · exact (E.block_indep hg ez ex hadj).elim
        · exact (nxw hadj.symm).elim
    · refine privB E hR hi (by simp) hby (show f ∈ _ by simp) fy ?_ ?_
      · simp only [mem_insert, mem_singleton]
        rintro (h | h | h | h)
        · exact nab (h ▸ hby.symm)
        · exact G.loopless _ (h ▸ hby)
        · exact E.ne_block he hf ef ez fy h.symm
        · exact wy h.symm
      · intro s' hs' hadj; simp only [mem_insert, mem_singleton] at hs'
        rcases hs' with rfl | rfl | rfl | rfl
        · exact (ab (E.block_edge hg hd hf df da db fy fy hadj hby).1).elim
        · rfl
        · exact (nyz hadj.symm).elim
        · exact (E.block_indep hg fw fy hadj).elim
    · refine privA E hR hT hi (show e ∈ _ by simp) ez (by simp) ?_
      intro s' hs' hadj; simp only [mem_insert, mem_singleton] at hs'
      rcases hs' with rfl | rfl | rfl | rfl
      · exact (de (E.uniq _ _ _ hd he da hadj)).elim
      · exact (de (E.uniq _ _ _ hd he db hadj)).elim
      · rfl
      · exact (ef (E.uniq _ _ _ he hf hadj fw)).elim
    · refine privA E hR hT hi (show f ∈ _ by simp) fw (by simp) ?_
      intro s' hs' hadj; simp only [mem_insert, mem_singleton] at hs'
      rcases hs' with rfl | rfl | rfl | rfl
      · exact (df (E.uniq _ _ _ hd hf da hadj)).elim
      · exact (df (E.uniq _ _ _ hd hf db hadj)).elim
      · exact (ef (E.uniq _ _ _ he hf ez hadj)).elim
      · rfl
  have hcard : ({d, e, f} : Finset V).card < ({a, b, z, w} : Finset V).card := by
    rw [card3 de df ef, card4 ab az aw bz bw zw]; omega
  obtain ⟨h, hh, hhR, hblk⟩ := blocked hw E hD hR hT hcard hi hv hpriv
  simp only [mem_insert, mem_singleton, not_or] at hhR
  obtain ⟨hhd, hhe, hhf⟩ := hhR
  have bad : ∀ u v, G.Adj h u → G.Adj h v → u ≠ v →
      (∀ s, s ∉ D → G.Adj u s → G.Adj v s → False) ∧
      (G.Adj u a → G.Adj v b → False) ∧ (G.Adj u a → G.Adj v z → False) ∧
      (G.Adj u b → G.Adj v w → False) := by
    intro u v hu hv' huv
    have nu : u ∉ D := E.notin hh hu
    have nv : v ∉ D := E.notin hh hv'
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro s hsD h1 h2
      exact hg.no4 s u h v h1.symm hu.symm hv' h2 (by dn) huv
    · intro h1 h2
      exact ab (E.block_edge hg hd hh (Ne.symm hhd) da db hu hv' h1.symm h2.symm).1
    · intro h1 h2
      exact hg.nb7 ax ex.symm ez h2.symm hv'.symm hu h1 (by dn) (Ne.symm zx) (by dn) (by dn)
        (Ne.symm huv) (by dn) (E.ne_block he hh (Ne.symm hhe) ex hu).symm
    · intro h1 h2
      exact hg.nb7 hby fy.symm fw h2.symm hv'.symm hu h1 (by dn) (Ne.symm wy) (by dn) (by dn)
        (Ne.symm huv) (by dn) (E.ne_block hf hh (Ne.symm hhf) fy hu).symm
  obtain ⟨u1, u2, u12, hu1, hu2⟩ := hm h
  obtain ⟨u3, hu3, u31, u32⟩ := H3 h hh u1 u2
  obtain ⟨s1, hs1, a1⟩ := hblk u1 hu1
  obtain ⟨s2, hs2, a2⟩ := hblk u2 hu2
  obtain ⟨s3, hs3, a3⟩ := hblk u3 hu3
  obtain ⟨p0, p1, p2, p3⟩ := bad u1 u2 hu1 hu2 u12
  obtain ⟨q0, q1, q2, q3⟩ := bad u2 u1 hu2 hu1 (Ne.symm u12)
  obtain ⟨r0, r1, r2, r3⟩ := bad u1 u3 hu1 hu3 (Ne.symm u31)
  obtain ⟨t0, t1, t2, t3⟩ := bad u3 u1 hu3 hu1 u31
  obtain ⟨v0, v1, v2, v3⟩ := bad u2 u3 hu2 hu3 (Ne.symm u32)
  obtain ⟨w0, w1, w2, w3⟩ := bad u3 u2 hu3 hu2 u32
  simp only [mem_insert, mem_singleton] at hs1 hs2 hs3
  rcases hs1 with rfl | rfl | rfl | rfl <;> rcases hs2 with rfl | rfl | rfl | rfl <;>
    rcases hs3 with rfl | rfl | rfl | rfl <;>
    first
    | exact p0 _ (by assumption) a1 a2
    | exact r0 _ (by assumption) a1 a3
    | exact v0 _ (by assumption) a2 a3
    | exact p1 a1 a2 | exact p2 a1 a2 | exact p3 a1 a2
    | exact q1 a2 a1 | exact q2 a2 a1 | exact q3 a2 a1
    | exact r1 a1 a3 | exact r2 a1 a3 | exact r3 a1 a3
    | exact t1 a3 a1 | exact t2 a3 a1 | exact t3 a3 a1
    | exact v1 a2 a3 | exact v2 a2 a3 | exact v3 a2 a3
    | exact w1 a3 a2 | exact w2 a3 a2 | exact w3 a3 a2

end WVC
