import WVC.Bridge2

/-! # Step 2b, Step 3, and existence of an efficient dominating set -/

namespace WVC
open Finset Classical

variable {V : Type*} {G : SimpleGraph V} [Fintype V]

/-- Step 2b: `A_v = ∅`. -/
theorem no_A (hg : GirthGE8 G) (hw : WellVeCovered G) :
    ∀ k (D : Finset V), Best G D → ∀ v ∈ D, (univ.filter (Av G D v)).card = k → k = 0 := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
  intro D hB v hv hk
  by_contra hk0
  have hD := hB.1
  have hi := hD.1
  have hVD := ved_iff.mp hD.2.1
  have mA : ∀ p, p ∈ univ.filter (Av G D v) ↔ Av G D v p := fun p => by simp
  obtain ⟨p1, hp1⟩ : ∃ p1, Av G D v p1 := by
    have : (univ.filter (Av G D v)).Nonempty := card_pos.mp (by omega)
    obtain ⟨p1, h⟩ := this
    exact ⟨p1, (mA p1).mp h⟩
  have hk2 : 2 ≤ k := by
    by_contra h
    have h1 : (univ.filter (Av G D v)).card = 1 := by omega
    obtain ⟨p, hp⟩ := card_eq_one.mp h1
    have hpA : Av G D v p := (mA p).mp (by rw [hp]; simp)
    refine no_single hg hw _ D hB v hv rfl p hpA fun p' hp' => ?_
    have := (mA p').mpr hp'
    rw [hp] at this
    simpa using this
  haveI : Nonempty V := ⟨v⟩
  have hex : ∀ p, Av G D v p → ∃ z, G.Adj p z ∧ ¬ Dm G D z := fun p h => h.2
  choose! ζ hζ using hex
  have ζadj : ∀ {p}, Av G D v p → G.Adj p (ζ p) := fun h => (hζ _ h).1
  have ζZ : ∀ {p}, Av G D v p → ¬ Dm G D (ζ p) := fun h => (hζ _ h).2
  have ζD : ∀ {p}, Av G D v p → ζ p ∉ D := fun h h' => ζZ h (Or.inl h')
  have ζv : ∀ {p}, Av G D v p → v ≠ ζ p := fun h h' => ζD h (h' ▸ hv)
  have cross : ∀ {p p'}, Av G D v p → Av G D v p' → G.Adj p (ζ p') → p = p' := by
    intro p p' hp hp' hadj
    by_contra hne
    exact hg.no4 v p' (ζ p') p hp'.1.2.1 (ζadj hp') hadj.symm hp.1.2.1.symm (ζv hp') (Ne.symm hne)
  have ζinj : ∀ {p p'}, Av G D v p → Av G D v p' → ζ p = ζ p' → p = p' :=
    fun hp hp' h => cross hp hp' (h ▸ ζadj hp)
  let Y : Finset V := ((univ.filter (Av G D v)).erase p1).image ζ
  have mY : ∀ x, x ∈ Y ↔ ∃ p, (Av G D v p ∧ p ≠ p1) ∧ ζ p = x := by
    intro x; simp only [Y, mem_image, mem_erase, mA]
    constructor
    · rintro ⟨p, ⟨h1, h2⟩, h3⟩; exact ⟨p, ⟨h2, h1⟩, h3⟩
    · rintro ⟨p, ⟨h1, h2⟩, h3⟩; exact ⟨p, ⟨h2, h1⟩, h3⟩
  have mX : ∀ x, x ∈ insert p1 Y ↔ x = p1 ∨ ∃ p, (Av G D v p ∧ p ≠ p1) ∧ ζ p = x := by
    intro x; rw [mem_insert, mY]
  have p1Y : p1 ∉ Y := by
    rw [mY]; rintro ⟨p, ⟨hp, _⟩, h⟩
    exact ζZ hp (h ▸ dm_of_adj hv hp1.1.2.1)
  have hcardX : (insert p1 Y).card = k := by
    rw [card_insert_of_not_mem p1Y, card_image_of_injOn, card_erase_of_mem ((mA p1).mpr hp1), hk]
    · omega
    · intro p hp p' hp' h
      exact ζinj ((mA p).mp (mem_of_mem_erase hp)) ((mA p').mp (mem_of_mem_erase hp')) h
  have hXnotD : ∀ x ∈ insert p1 Y, x ∉ D := by
    intro x hx
    rcases (mX x).mp hx with rfl | ⟨p, ⟨hp, _⟩, rfl⟩
    exacts [hp1.1.1, ζD hp]
  have hXD : ∀ x ∈ insert p1 Y, ∀ c ∈ D, G.Adj c x → c = v := by
    intro x hx c hc hcx
    rcases (mX x).mp hx with rfl | ⟨p, ⟨hp, _⟩, rfl⟩
    · exact hp1.1.2.2 c hc hcx
    · exact (ζZ hp (dm_of_adj hc hcx)).elim
  have hXX : ∀ x ∈ insert p1 Y, ∀ x' ∈ insert p1 Y, ¬ G.Adj x x' := by
    intro x hx x' hx' hadj
    rcases (mX x).mp hx with rfl | ⟨p, ⟨hp, hpp⟩, rfl⟩ <;>
      rcases (mX x').mp hx' with rfl | ⟨p', ⟨hp', hpp'⟩, rfl⟩
    · exact G.loopless _ hadj
    · exact hpp' (cross hp1 hp' hadj).symm
    · exact hpp (cross hp1 hp hadj.symm).symm
    · rcases hVD _ _ hadj with h | h
      exacts [ζZ hp h, ζZ hp' h]
  have hp1S : p1 ∈ (D \ {v}) ∪ insert p1 Y := by simp
  have hζS : ∀ {p}, Av G D v p → p ≠ p1 → ζ p ∈ (D \ {v}) ∪ insert p1 Y := fun hp hne =>
    mem_union.mpr (Or.inr ((mX _).mpr (Or.inr ⟨_, ⟨hp, hne⟩, rfl⟩)))
  have hiS := indep_swap hi hXD hXX
  have hvS : VeDom G ((D \ {v}) ∪ insert p1 Y) := by
    refine ved_swap hg hD.2.1 subset_union_left (dm_of_adj hp1S hp1.1.2.1.symm) ?_
    intro u hu
    by_cases h : u = p1
    · exact Or.inl (h ▸ hp1S)
    · exact dm_of_adj (hζS hu h) (ζadj hu).symm
  have hXnD : ∀ x ∈ insert p1 Y, ∀ c ∈ D, c ≠ v → c ≠ x ∧ ¬ G.Adj c x := by
    intro x hx c hc hcv
    exact ⟨fun h => hXnotD x hx (h ▸ hc), fun h => hcv (hXD x hx c hc h)⟩
  have hmin : MinIVD G ((D \ {v}) ∪ insert p1 Y) := by
    refine minIVD_of_private hiS hvS fun s hs => ?_
    rcases mem_union.mp hs with hs' | hs'
    · have hsD := (mem_sdiff.mp hs').1
      have hsv : s ≠ v := by simpa using (mem_sdiff.mp hs').2
      obtain ⟨u, hu, hux⟩ : ∃ u, Pr G D s u ∧ ∀ x ∈ insert p1 Y, ¬ G.Adj x u := by
        by_contra hcon
        push_neg at hcon
        obtain ⟨u0, hu0⟩ := exists_priv hD hsD
        by_cases hsing : ∀ u, Pr G D s u → u = u0
        · obtain ⟨x, hx, hxu⟩ := hcon u0 hu0
          rcases (mX x).mp hx with rfl | ⟨p, ⟨hp, _⟩, rfl⟩
          · obtain ⟨hB', hv', _, hA⟩ :=
              swap_av hg hw hB hv hsD (Ne.symm hsv) hu0 hsing hp1.1 hxu
            have hlt : (univ.filter (Av G ((D \ {s}) ∪ {u0}) v)).card < k := by
              rw [← hk]
              apply card_lt_card
              rw [Finset.ssubset_iff_of_subset]
              · exact ⟨x, (mA x).mpr hp1, by simp [hA]⟩
              · intro t; simp only [mem_filter, mem_univ, true_and]; exact fun h => ((hA t).mp h).1
            have h0 := ih _ hlt _ hB' v hv' rfl
            obtain ⟨p2, hp2, hne⟩ : ∃ p2, Av G D v p2 ∧ p2 ≠ x := by
              by_contra h; push_neg at h
              have : univ.filter (Av G D v) ⊆ {x} := by
                intro t ht; rw [mem_singleton]; exact h t ((mA t).mp ht)
              have := card_le_card this
              rw [hk, card_singleton] at this
              omega
            have : p2 ∈ univ.filter (Av G ((D \ {s}) ∪ {u0}) v) := by
              simp only [mem_filter, mem_univ, true_and]; exact (hA p2).mpr ⟨hp2, hne⟩
            rw [card_eq_zero.mp h0] at this
            simp at this
          · exact ζZ hp (((swap1 hw hB hsD hu0 hsing).2 _).mp (dm_of_adj (by simp) hxu.symm))
        · push_neg at hsing
          obtain ⟨u1, hu1, hne⟩ := hsing
          -- no private neighbour of `s` is adjacent to `p1`
          have np1 : ∀ a b, Pr G D s a → Pr G D s b → a ≠ b → ¬ G.Adj p1 a := by
            intro a b ha hb hab hadj
            obtain ⟨x, hx, hxb⟩ := hcon b hb
            rcases (mX x).mp hx with rfl | ⟨p, ⟨hp, hpp⟩, rfl⟩
            · exact hg.no4 s a x b ha.2.1 hadj.symm hxb hb.2.1.symm
                (fun h => hp1.1.1 (h ▸ hsD)) hab
            · exact hg.nb7 hp1.1.2.1 hadj ha.2.1.symm hb.2.1 hxb.symm (ζadj hp).symm
                hp.1.2.1.symm (fun h => ha.1 (h ▸ hv)) (fun h => hp1.1.1 (h ▸ hsD)) hab
                (fun h => ζD hp (h ▸ hsD)) (Pr.ne_of_ne hb hp.1 hv hsv) (ζv hp).symm hpp
          have other : ∀ a, Pr G D s a → ∃ b, Pr G D s b ∧ a ≠ b := by
            intro a ha
            by_cases h : a = u0
            · exact ⟨u1, hu1, h ▸ hne.symm⟩
            · exact ⟨u0, hu0, h⟩
          have hall : ∀ a, Pr G D s a → ∃ p, (Av G D v p ∧ p ≠ p1) ∧ G.Adj (ζ p) a := by
            intro a ha
            obtain ⟨x, hx, hxa⟩ := hcon a ha
            rcases (mX x).mp hx with rfl | ⟨p, hp, rfl⟩
            · obtain ⟨b, hb, hab⟩ := other a ha
              exact (np1 a b ha hb hab hxa).elim
            · exact ⟨p, hp, hxa⟩
          choose! π hπ using hall
          have hAll : ∀ a, Av G D s a → Pr G D s a := fun a h => h.1
          have hle : (univ.filter (Av G D s)).card ≤ ((univ.filter (Av G D v)).erase p1).card := by
            apply card_le_card_of_injOn π
            · intro a ha
              have ha : Av G D s a := by simpa using ha
              have := (hπ a ha.1).1
              exact mem_coe.mpr (mem_erase.mpr ⟨this.2, (mA _).mpr this.1⟩)
            · intro a ha b hb hab
              have ha : Av G D s a := by simpa using ha
              have hb : Av G D s b := by simpa using hb
              by_contra hne'
              have h1 := (hπ a ha.1).2
              have h2 := (hπ b hb.1).2
              rw [← hab] at h2
              exact hg.no4 s a (ζ (π a)) b ha.1.2.1 h1.symm h2 hb.1.2.1.symm
                (fun h => ζD (hπ a ha.1).1.1 (h ▸ hsD)) hne'
          rw [card_erase_of_mem ((mA p1).mpr hp1), hk] at hle
          have h0 := ih _ (by omega) D hB s hsD rfl
          have : u0 ∈ univ.filter (Av G D s) := by
            simp only [mem_filter, mem_univ, true_and]
            obtain ⟨⟨hp, _⟩, hadj⟩ := hπ u0 hu0
            exact ⟨hu0, ζ (π u0), hadj.symm, ζZ hp⟩
          rw [card_eq_zero.mp h0] at this
          simp at this
      refine priv_keep hi hXD hsD hsv hu hux ?_
      intro huX
      rcases (mX u).mp huX with rfl | ⟨p, ⟨hp, _⟩, rfl⟩
      · exact Pr.ne_of_ne hp1.1 hu hsD (Ne.symm hsv) rfl
      · exact ζZ hp (dm_of_adj hsD hu.2.1)
    · rcases (mX s).mp hs' with rfl | ⟨p, ⟨hp, hpp⟩, rfl⟩
      · refine priv_new hp1.1.2.1 hs' ?_ ?_ (hXnD _ hs') ?_ (fun x' hx' => hXX x' hx' _ hs')
        · intro h; exact hXnotD v h hv
        · intro c hc hcv
          exact ⟨hcv, fun h => hi c hc v hv h⟩
        · intro x' hx' hadj
          rcases (mX x').mp hx' with rfl | ⟨p', ⟨hp', _⟩, rfl⟩
          · rfl
          · exact (ζZ hp' (dm_of_adj hv hadj.symm)).elim
      · refine priv_new (ζadj hp) hs' ?_ ?_ (hXnD _ hs') ?_ (fun x' hx' => hXX x' hx' _ hs')
        · intro h
          rcases (mX p).mp h with h | ⟨p', ⟨hp', _⟩, h⟩
          · exact hpp h
          · exact ζZ hp' (h ▸ dm_of_adj hv hp.1.2.1)
        · intro c hc hcv
          exact ⟨fun h => hp.1.1 (h ▸ hc), fun h => hcv (hp.1.2.2 c hc h)⟩
        · intro x' hx' hadj
          rcases (mX x').mp hx' with rfl | ⟨p', ⟨hp', _⟩, rfl⟩
          · exact (hg.no3 v x' p hp1.1.2.1 hadj hp.1.2.1.symm).elim
          · rw [cross hp hp' hadj.symm]
  have hcard := card_exch (D := D) (R := {v}) (T := insert p1 Y) (by simpa using hv) hXnotD
  rw [card_singleton, hcardX] at hcard
  have := hw _ _ hmin hD
  omega

/-- Step 3: a best set is dominating. -/
theorem best_dom (hg : GirthGE8 G) (hw : WellVeCovered G) (hm : MinDegTwo G) {D : Finset V}
    (hB : Best G D) : ∀ z, Dm G D z := by
  intro z
  by_contra hz
  have hD := hB.1
  have hi := hD.1
  have hVD := ved_iff.mp hD.2.1
  have hA : ∀ v ∈ D, ∀ p, ¬ Av G D v p := by
    intro v hv p hp
    have := no_A hg hw _ D hB v hv rfl
    have hmem : p ∈ univ.filter (Av G D v) := by simpa using hp
    rw [card_eq_zero.mp this] at hmem
    simp at hmem
  obtain ⟨q, _, _, hzq, _⟩ := hm z
  have hqD : q ∉ D := fun h => hz (dm_of_adj h hzq.symm)
  have hq : Dm G D q := (hVD z q hzq).resolve_left hz
  obtain ⟨c0, hc0, hc0q⟩ : ∃ c ∈ D, G.Adj c q := hq.resolve_left hqD
  obtain ⟨c1, hc1, hc1q, hne⟩ : ∃ c ∈ D, G.Adj c q ∧ c ≠ c0 := by
    by_contra h; push_neg at h
    exact hA c0 hc0 q ⟨⟨hqD, hc0q, fun c hc hcq => h c hc hcq⟩, z,
      hzq.symm, hz⟩
  let U := D.filter (fun u => G.Adj q u)
  have hU : U ⊆ D := filter_subset _ _
  have hT : ∀ t ∈ ({q} : Finset V), t ∉ D := by
    intro t ht; rw [mem_singleton] at ht; exact ht ▸ hqD
  have hcard := card_exch hU hT
  have hU2 : 2 ≤ U.card := by
    have : ({c0, c1} : Finset V) ⊆ U := by
      intro t ht
      rcases mem_insert.mp ht with rfl | ht
      · exact mem_filter.mpr ⟨hc0, hc0q.symm⟩
      · rw [mem_singleton] at ht; subst ht; exact mem_filter.mpr ⟨hc1, hc1q.symm⟩
    have := card_le_card this
    rwa [card_pair (Ne.symm hne)] at this
  have memS : ∀ s, s ∈ (D \ U) ∪ {q} ↔ (s ∈ D ∧ ¬ G.Adj q s) ∨ s = q := by
    intro s
    simp only [mem_union, mem_sdiff, mem_singleton, U, mem_filter]
    constructor
    · rintro (⟨h1, h2⟩ | h)
      · exact Or.inl ⟨h1, fun h => h2 ⟨h1, h⟩⟩
      · exact Or.inr h
    · rintro (⟨h1, h2⟩ | h)
      · exact Or.inl ⟨h1, fun h => h2 h.2⟩
      · exact Or.inr h
  have hqS : q ∈ (D \ U) ∪ {q} := (memS q).mpr (Or.inr rfl)
  have hiS : Indep G ((D \ U) ∪ {q}) := by
    intro u hu v hv huv
    rcases (memS u).mp hu with ⟨hu1, hu2⟩ | rfl
    · rcases (memS v).mp hv with ⟨hv1, _⟩ | rfl
      · exact hi u hu1 v hv1 huv
      · exact hu2 huv.symm
    · rcases (memS v).mp hv with ⟨_, hv2⟩ | rfl
      · exact hv2 huv
      · exact G.loopless _ huv
  have qnotPr : ∀ d, ¬ Pr G D d q := by
    intro d h
    exact hne ((h.2.2 c1 hc1 hc1q).trans (h.2.2 c0 hc0 hc0q).symm)
  have hvS : VeDom G ((D \ U) ∪ {q}) := by
    rw [ved_iff]
    have cover : ∀ u, Dm G ((D \ U) ∪ {q}) u ∨
        (¬ Dm G D u ∨ ∃ d ∈ D, G.Adj q d ∧ Pr G D d u) := by
      intro u
      by_cases huq : u = q
      · exact Or.inl (Or.inl (huq ▸ hqS))
      by_cases hu : Dm G D u
      · by_cases huD : u ∈ D
        · by_cases h : G.Adj q u
          · exact Or.inl (dm_of_adj hqS h)
          · exact Or.inl (Or.inl ((memS u).mpr (Or.inl ⟨huD, h⟩)))
        obtain ⟨c, hc, hcu⟩ := hu.resolve_left huD
        by_cases h : ∃ c ∈ D, G.Adj c u ∧ ¬ G.Adj q c
        · obtain ⟨c', hc', hadj, hn⟩ := h
          exact Or.inl (dm_of_adj ((memS c').mpr (Or.inl ⟨hc', hn⟩)) hadj)
        · push_neg at h
          refine Or.inr (Or.inr ⟨c, hc, h c hc hcu, huD, hcu, fun c' hc' hc'u => ?_⟩)
          by_contra hne'
          exact hg.no4 c q c' u (h c hc hcu).symm (h c' hc' hc'u) hc'u hcu.symm (Ne.symm hne')
            (Ne.symm huq)
      · exact Or.inr (Or.inl hu)
    intro a b hab
    rcases cover a with h | ha
    · exact Or.inl h
    rcases cover b with h | hb
    · exact Or.inr h
    exfalso
    rcases ha with ha | ⟨d, hd, hqd, ha⟩ <;> rcases hb with hb | ⟨d', hd', hqd', hb⟩
    · rcases hVD a b hab with h | h
      exacts [ha h, hb h]
    · exact hA d' hd' b ⟨hb, a, hab.symm, ha⟩
    · exact hA d hd a ⟨ha, b, hab, hb⟩
    · by_cases hdd : d = d'
      · subst hdd; exact hg.no3 d a b ha.2.1 hab hb.2.1.symm
      · exact hg.no5 d a b d' q ha.2.1 hab hb.2.1.symm hqd'.symm hqd
          (fun h => hb.1 (h ▸ hd)) (fun h => ha.1 (h ▸ hd'))
          (fun h => qnotPr d' (h ▸ hb)) (Ne.symm hdd) (fun h => qnotPr d (h ▸ ha))
  have := hw.card_le hD hiS hvS
  simp only [card_singleton] at hcard
  omega

/-- There is an independent ve-dominating set (a maximal independent set). -/
theorem exists_ivd : ∃ S : Finset V, Indep G S ∧ VeDom G S := by
  have hne : ((univ : Finset V).powerset.filter (Indep G)).Nonempty :=
    ⟨∅, by simp [Indep]⟩
  obtain ⟨M, hM, hmax⟩ := Finset.exists_maximal _ hne
  have hMi : Indep G M := (mem_filter.mp hM).2
  refine ⟨M, hMi, ?_⟩
  rw [ved_iff]
  intro u v _
  by_cases hu : u ∈ M
  · exact Or.inl (Or.inl hu)
  left
  by_contra hnd
  have hins : Indep G (insert u M) := by
    intro a ha b hb hab
    rcases mem_insert.mp ha with ha' | ha' <;> rcases mem_insert.mp hb with hb' | hb'
    · exact G.loopless _ (ha' ▸ hb' ▸ hab)
    · exact hnd (dm_of_adj hb' (ha' ▸ hab).symm)
    · exact hnd (dm_of_adj ha' (hb' ▸ hab))
    · exact hMi a ha' b hb' hab
  exact hmax (insert u M) (mem_filter.mpr ⟨mem_powerset.mpr (subset_univ _), hins⟩)
    (ssubset_insert hu)

theorem exists_best : ∃ D : Finset V, Best G D := by
  obtain ⟨S, hi, hv⟩ := exists_ivd (G := G)
  obtain ⟨M, _, hM⟩ := exists_min S hi hv
  have hne : ((univ : Finset (Finset V)).filter (MinIVD G)).Nonempty := ⟨M, by simpa using hM⟩
  obtain ⟨D, hD, hmax⟩ := Finset.exists_max_image _ (fun D => (NB G D).card) hne
  exact ⟨D, (mem_filter.mp hD).2, fun D' hD' => hmax D' (by simpa using hD')⟩

/-- **Existence of an efficient dominating set** in a well-ve-covered graph with minimum
degree at least two and girth at least eight. -/
theorem exists_eds (hg : GirthGE8 G) (hw : WellVeCovered G) (hm : MinDegTwo G) :
    ∃ D : Finset V, EDS G D := by
  obtain ⟨D, hB⟩ := exists_best (G := G)
  have hdom := best_dom hg hw hm hB
  exact ⟨D, eds_of_dom hg hw hB.1 hB.1.1 (fun v hv => (hdom v).resolve_left hv) le_rfl⟩

end WVC
