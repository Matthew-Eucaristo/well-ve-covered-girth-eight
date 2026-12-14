import WVC.Two

/-! # Shrinking exchange and the main reduction -/

namespace WVC
open Finset Classical

variable {V : Type*} {G : SimpleGraph V} {D : Finset V}

/-- An efficient dominating set of a graph without isolated vertices is a minimal independent
ve-dominating set. -/
theorem EDS.minIVD (E : EDS G D) (hm : MinDegTwo G) : MinIVD G D := by
  refine minIVD_of_private E.indep ?_ ?_
  · intro u v _
    by_cases hu : u ∈ D
    · exact ⟨u, hu, Or.inl rfl⟩
    · obtain ⟨c, hc, hcu⟩ := E.dom u hu
      exact ⟨c, hc, Or.inr (Or.inl hcu)⟩
  · intro c hc
    obtain ⟨m, _, _, hcm, _⟩ := hm c
    refine ⟨c, m, hcm, fun t ht hd => ?_⟩
    rcases hd with h | h | h | h
    · exact h
    · exact absurd h (E.indep t ht c hc)
    · exact absurd (h ▸ ht) (E.notin hc hcm)
    · exact E.uniq m t c ht hc h hcm

/-- Two-low lemma: a nine-cycle through three centers cannot have exactly two low centers. -/
theorem two_low_false [Fintype V] (hg : GirthGE8 G) (hw : WellVeCovered G) (hm : MinDegTwo G)
    (E : EDS G D) (hD : MinIVD G D) {d a x e p q f y b : V} (N : Nine G D d a x e p q f y b)
    (ld : ∀ v, G.Adj d v → v = a ∨ v = b) (le : ∀ v, G.Adj e v → v = x ∨ v = p)
    {t : V} (ft : G.Adj f t) (tq : t ≠ q) (ty : t ≠ y) : False := by
  obtain ⟨h, u, v, hh, hhd, hhf, hu, hv, huv, deg2, hau, hvt⟩ :=
    typeI hg hw hm E hD N ld le ft tq ty
  have C1 : Nine G D h u a d b y f t v :=
    ⟨hh, N.hd, N.hf, hu, hv, N.da, N.db, N.fy, ft, hau.symm, N.yb, hvt, hhd, N.df, hhf, huv,
      N.ab, Ne.symm ty⟩
  have ht2 := two_low_y hg hw hm E hD C1 deg2 ld
  obtain ⟨h', u', v', hh', _, _, hu', hv', huv', _, hxu', hv't⟩ :=
    typeI hg hw hm E hD N.refl.rot.rot le ld ft ty tq
  rcases ht2 v' hv't.symm with h1 | h1
  · exact E.notin hh' hv' (h1 ▸ N.hf)
  · subst h1
    have : h' = h := E.uniq v' h' h hh' hh hv' hv
    subst this
    rcases deg2 u' hu' with h2 | h2
    · subst h2
      exact hg.no3 a x u' N.ax hxu' hau.symm
    · exact huv' h2

/-- **Shrinking exchange**: a low center lies on a nine-cycle through three centers. -/
theorem shrink (hg : GirthGE8 G) (hw : WellVeCovered G) (E : EDS G D) (hD : MinIVD G D)
    {d a x e z w f : V} (hd : d ∈ D) (he : e ∈ D) (hf : f ∈ D) (da : G.Adj d a)
    (ex : G.Adj e x) (ez : G.Adj e z) (fw : G.Adj f w) (ax : G.Adj a x) (zw : G.Adj z w)
    (xz : x ≠ z) (le : ∀ v, G.Adj e v → v = x ∨ v = z) :
    ∃ y b, Nine G D d a x e z w f y b := by
  have na := E.notin hd da; have nx := E.notin he ex; have nz := E.notin he ez
  have nw := E.notin hf fw
  have de : d ≠ e := fun h => E.block_indep hg da (h ▸ ex) ax
  have ef : e ≠ f := fun h => E.block_indep hg ez (h ▸ fw) zw
  have aw : a ≠ w := fun h =>
    xz (E.block_edge hg hd he de da da ex ez ax (h ▸ zw.symm)).2
  have df : d ≠ f := by
    intro h; subst h
    exact hg.nb6 da ax ex.symm ez zw fw.symm (E.ne hd nx) (E.ne he na).symm xz (E.ne he nw)
      (E.ne hd nz).symm (Ne.symm aw)
  have naw : ¬ G.Adj a w := fun h =>
    hg.nb5 ax ex.symm ez zw h.symm (E.ne he na).symm xz (E.ne he nw) (E.ne_block hd he de da ez).symm
      (E.ne_block he hf ef ex fw).symm
  by_contra hcon
  have hno : ∀ b y, G.Adj d b → G.Adj f y → G.Adj b y → b ≠ a → y ≠ w → False := by
    intro b y db fy hby hba hyw
    exact hcon ⟨y, b, hd, he, hf, da, db, ex, ez, fw, fy, ax, zw, hby, de, ef, df, Ne.symm hba,
      xz, Ne.symm hyw⟩
  have hR : ({d, e, f} : Finset V) ⊆ D := by
    intro s hs; simp only [mem_insert, mem_singleton] at hs
    rcases hs with rfl | rfl | rfl <;> assumption
  have hT : ∀ s ∈ ({a, w} : Finset V), s ∉ D := by
    intro s hs; simp only [mem_insert, mem_singleton] at hs
    rcases hs with rfl | rfl <;> assumption
  have haS : a ∈ (D \ {d, e, f}) ∪ ({a, w} : Finset V) := by simp
  have hwS : w ∈ (D \ {d, e, f}) ∪ ({a, w} : Finset V) := by simp
  have hi : Indep G ((D \ {d, e, f}) ∪ {a, w}) := by
    refine indep_exch E ?_ ?_
    · intro s hs; simp only [mem_insert, mem_singleton] at hs
      rcases hs with rfl | rfl
      · exact ⟨d, by simp, hd, da⟩
      · exact ⟨f, by simp, hf, fw⟩
    · intro s hs s' hs'; simp only [mem_insert, mem_singleton] at hs hs'
      rcases hs with rfl | rfl <;> rcases hs' with rfl | rfl
      · exact G.loopless _
      · exact naw
      · exact fun h => naw h.symm
      · exact G.loopless _
  have hv : VeDom G ((D \ {d, e, f}) ∪ {a, w}) := by
    refine ved_cover E (fun u => u = e ∨ (G.Adj d u ∧ u ≠ a) ∨ (G.Adj f u ∧ u ≠ w)) ?_ ?_
    · intro u hu
      rcases hu with hu | ⟨c, hc, hcu⟩
      · simp only [mem_insert, mem_singleton] at hu
        rcases hu with rfl | rfl | rfl
        · exact Or.inl ⟨a, haS, Or.inr da.symm⟩
        · exact Or.inr (Or.inl rfl)
        · exact Or.inl ⟨w, hwS, Or.inr fw.symm⟩
      · simp only [mem_insert, mem_singleton] at hc
        rcases hc with rfl | rfl | rfl
        · by_cases h : u = a
          · exact Or.inl ⟨a, haS, Or.inl h.symm⟩
          · exact Or.inr (Or.inr (Or.inl ⟨hcu, h⟩))
        · rcases le u hcu with h | h
          · exact Or.inl ⟨a, haS, Or.inr (h ▸ ax)⟩
          · exact Or.inl ⟨w, hwS, Or.inr (h ▸ zw.symm)⟩
        · by_cases h : u = w
          · exact Or.inl ⟨w, hwS, Or.inl h.symm⟩
          · exact Or.inr (Or.inr (Or.inr ⟨hcu, h⟩))
    · intro u v huv hu hv
      rcases hu with rfl | ⟨hu, hua⟩ | ⟨hu, huw⟩ <;> rcases hv with rfl | ⟨hv, hva⟩ | ⟨hv, hvw⟩
      · exact G.loopless _ huv
      · exact de (E.uniq v _ d he hd huv hv).symm
      · exact ef (E.uniq v _ f he hf huv hv)
      · exact de (E.uniq u _ d he hd huv.symm hu).symm
      · exact E.block_indep hg hu hv huv
      · exact hno u v hu hv huv hua hvw
      · exact ef (E.uniq u _ f he hf huv.symm hu)
      · exact hno v u hv hu huv.symm hva huw
      · exact E.block_indep hg hu hv huv
  have h1 := hw.card_le hD hi hv
  have h2 := card_exch hR hT
  rw [card3 de df ef, card_pair aw] at h2
  omega

/-- Core case analysis: `e` low on a nine-cycle and `f` not low is impossible. -/
theorem low_high_false [Fintype V] (hg : GirthGE8 G) (hw : WellVeCovered G) (hm : MinDegTwo G)
    (E : EDS G D) (hD : MinIVD G D) {d a x e p q f y b : V} (N : Nine G D d a x e p q f y b)
    (le : ∀ v, G.Adj e v → v = x ∨ v = p) {t : V} (ft : G.Adj f t) (tq : t ≠ q) (ty : t ≠ y) :
    False := by
  obtain ⟨h, u, v, hh, hhd, hhe, hhf, hu, hv, huv, deg2, hcase⟩ :=
    gen_blocked hg hw hm E hD N le ft tq ty
  rcases hcase with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · have N' : Nine G D h u x e p q f t v :=
      ⟨hh, N.he, N.hf, hu, hv, N.ex, N.ep, N.fq, ft, h1.symm, N.pq, h2, hhe, N.ef, hhf, huv,
        N.xp, Ne.symm tq⟩
    exact two_low_false hg hw hm E hD N' deg2 le N.fy (Ne.symm N.qy) (Ne.symm ty)
  · have N' : Nine G D h u p e x a d b v :=
      ⟨hh, N.he, N.hd, hu, hv, N.ep, N.ex, N.da, N.db, h1.symm, N.ax.symm, h2, hhe,
        Ne.symm N.de, hhd, huv, Ne.symm N.xp, N.ab⟩
    have le' : ∀ v, G.Adj e v → v = p ∨ v = x := fun v h => (le v h).symm
    by_cases Ld : ∀ m, G.Adj d m → m = a ∨ m = b
    · have := (three_low hg hw E hD N' deg2 le' Ld).2.2.2.2.1 y N.yb
      rcases this with h' | h'
      · exact N.ny E hg (h' ▸ N.hd)
      · exact hhf (E.uniq v h f hh N.hf hv (h' ▸ N.fy))
    · push_neg at Ld
      obtain ⟨t', dt', t'a, t'b⟩ := Ld
      exact two_low_false hg hw hm E hD N' deg2 le' dt' t'a t'b

/-- If an efficient dominating set has a center of degree two, then there is a nine-cycle all
of whose vertices have degree two. -/
theorem nine_of_low [Fintype V] (hg : GirthGE8 G) (hw : WellVeCovered G) (hm : MinDegTwo G)
    (E : EDS G D) {e x z : V} (he : e ∈ D) (ex : G.Adj e x) (ez : G.Adj e z) (xz : x ≠ z)
    (le : ∀ v, G.Adj e v → v = x ∨ v = z) :
    ∃ d a x e p q f y b, Nine G D d a x e p q f y b ∧
      (∀ v, G.Adj d v → v = a ∨ v = b) ∧ (∀ v, G.Adj e v → v = x ∨ v = p) ∧
      (∀ v, G.Adj f v → v = q ∨ v = y) ∧
      (∀ v, G.Adj a v → v = d ∨ v = x) ∧ (∀ v, G.Adj x v → v = e ∨ v = a) ∧
      (∀ v, G.Adj p v → v = e ∨ v = q) ∧ (∀ v, G.Adj q v → v = f ∨ v = p) ∧
      (∀ v, G.Adj y v → v = f ∨ v = b) ∧ (∀ v, G.Adj b v → v = d ∨ v = y) := by
  have hD := E.minIVD hm
  have out : ∀ {c s : V}, c ∈ D → G.Adj c s → ∃ r, G.Adj r s ∧ r ∉ D := by
    intro c s hc hcs
    obtain ⟨r1, r2, r12, h1, h2⟩ := hm s
    by_cases h : r1 = c
    · refine ⟨r2, h2.symm, fun hr => ?_⟩
      exact r12 (h.trans (E.uniq s c r2 hc hr hcs h2.symm))
    · exact ⟨r1, h1.symm, fun hr => h (E.uniq s r1 c hr hc h1.symm hcs)⟩
  obtain ⟨a, ax, na⟩ := out he ex
  obtain ⟨w, wz, nw⟩ := out he ez
  obtain ⟨d, hd, da⟩ := E.dom a na
  obtain ⟨f, hf, fw⟩ := E.dom w nw
  obtain ⟨y, b, N⟩ := shrink hg hw E hD hd he hf da ex ez fw ax wz.symm xz le
  have Lf : ∀ m, G.Adj f m → m = w ∨ m = y := by
    by_contra hcon; push_neg at hcon
    obtain ⟨t, ft, tw, ty⟩ := hcon
    exact low_high_false hg hw hm E hD N le ft tw ty
  have Ld : ∀ m, G.Adj d m → m = a ∨ m = b := by
    by_contra hcon; push_neg at hcon
    obtain ⟨t, dt, ta, tb⟩ := hcon
    exact low_high_false hg hw hm E hD N.refl.rot (fun v h => (le v h).symm) dt ta tb
  exact ⟨d, a, x, e, z, w, f, y, b, N, Ld, le, Lf, three_low hg hw E hD N Ld le Lf⟩

end WVC
