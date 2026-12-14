import WVC.Bridge

/-! # Steps 2a, 2b, 3 of the domination bridge, and existence of an efficient dominating set -/

namespace WVC
open Finset Classical

variable {V : Type*} {G : SimpleGraph V} [Fintype V]

theorem dm_of_adj {D : Finset V} {c u : V} (hc : c ∈ D) (h : G.Adj c u) : Dm G D u :=
  Or.inr ⟨c, hc, h⟩

/-- Consequences of a singleton swap at `d` for the private neighbours of `v`. -/
theorem swap_av (hg : GirthGE8 G) (hw : WellVeCovered G) {D : Finset V} (hB : Best G D)
    {v d t q : V} (hv : v ∈ D) (hd : d ∈ D) (hvd : v ≠ d) (ht : Pr G D d t)
    (htu : ∀ t', Pr G D d t' → t' = t) (hq : Pr G D v q) (hqt : G.Adj q t) :
    Best G ((D \ {d}) ∪ {t}) ∧ v ∈ (D \ {d}) ∪ ({t} : Finset V) ∧
    (∀ s, Pr G ((D \ {d}) ∪ {t}) v s ↔ (Pr G D v s ∧ s ≠ q)) ∧
    (∀ s, Av G ((D \ {d}) ∪ {t}) v s ↔ (Av G D v s ∧ s ≠ q)) := by
  obtain ⟨hB', hDm⟩ := swap1 hw hB hd ht htu
  have hP := swap_priv hg hB.1.1 hv hd hvd ht hq hqt
  refine ⟨hB', by simp [hv, hvd], hP, fun s => ?_⟩
  unfold Av
  rw [hP s]
  constructor
  · rintro ⟨⟨h1, h2⟩, z, hz, hz'⟩
    exact ⟨⟨h1, z, hz, fun h => hz' ((hDm z).mpr h)⟩, h2⟩
  · rintro ⟨⟨h1, z, hz, hz'⟩, h2⟩
    exact ⟨⟨h1, h2⟩, z, hz, fun h => hz' ((hDm z).mp h)⟩

/-- Step 2a: `|A_v| ≠ 1`. -/
theorem no_single (hg : GirthGE8 G) (hw : WellVeCovered G) :
    ∀ n (D : Finset V), Best G D → ∀ v ∈ D, (univ.filter (Pr G D v)).card = n →
      ∀ p, Av G D v p → (∀ p', Av G D v p' → p' = p) → False := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro D hB v hv hn p hp hpu
  have hD := hB.1
  have hi := hD.1
  obtain ⟨hpP, z, hpz, hz⟩ := hp
  have hpA : Av G D v p := ⟨hpP, z, hpz, hz⟩
  obtain ⟨q, hq, hqp⟩ : ∃ q, Pr G D v q ∧ q ≠ p := by
    by_contra h; push_neg at h
    exact hz (((swap1 hw hB hv hpP h).2 z).mp (dm_of_adj (by simp) hpz))
  have hqA : ¬ Av G D v q := fun h => hqp (hpu q h)
  have zD : z ∉ D := fun h => hz (Or.inl h)
  have vz : v ≠ z := fun h => zD (h ▸ hv)
  have nzq : ¬ G.Adj z q := fun h => hg.no4 v p z q hpP.2.1 hpz h hq.2.1.symm vz (Ne.symm hqp)
  have zq : z ≠ q := fun h => hz (h ▸ dm_of_adj hv hq.2.1)
  have claim : ∀ d ∈ D, d ≠ v → ∀ t, Pr G D d t → (∀ t', Pr G D d t' → t' = t) →
      ¬ G.Adj q t := by
    intro d hd hdv t ht htu hqt
    obtain ⟨hB', hv', hP, hA⟩ := swap_av hg hw hB hv hd (Ne.symm hdv) ht htu hq hqt
    have hlt : (univ.filter (Pr G ((D \ {d}) ∪ {t}) v)).card < n := by
      rw [← hn]
      apply card_lt_card
      rw [Finset.ssubset_iff_of_subset]
      · exact ⟨q, by simpa using hq, by simp [hP]⟩
      · intro s; simp only [mem_filter, mem_univ, true_and]; exact fun h => ((hP s).mp h).1
    exact ih _ hlt _ hB' v hv' rfl p ((hA p).mpr ⟨hpA, Ne.symm hqp⟩)
      (fun p' h => hpu p' ((hA p').mp h).1)
  -- the exchange
  have hXD : ∀ x ∈ ({z, q} : Finset V), ∀ c ∈ D, G.Adj c x → c = v := by
    intro x hx c hc hcx; simp only [mem_insert, mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact (hz (dm_of_adj hc hcx)).elim
    · exact hq.2.2 c hc hcx
  have hXX : ∀ x ∈ ({z, q} : Finset V), ∀ x' ∈ ({z, q} : Finset V), ¬ G.Adj x x' := by
    intro x hx x' hx'; simp only [mem_insert, mem_singleton] at hx hx'
    rcases hx with rfl | rfl <;> rcases hx' with rfl | rfl
    · exact G.loopless _
    · exact nzq
    · exact fun h => nzq h.symm
    · exact G.loopless _
  have hzS : z ∈ (D \ {v}) ∪ ({z, q} : Finset V) := by simp
  have hqS : q ∈ (D \ {v}) ∪ ({z, q} : Finset V) := by simp
  have hiS := indep_swap hi hXD hXX
  have hvS : VeDom G ((D \ {v}) ∪ {z, q}) := by
    refine ved_swap hg hD.2.1 subset_union_left (dm_of_adj hqS hq.2.1.symm) ?_
    intro u hu
    rw [hpu u hu]
    exact dm_of_adj hzS hpz.symm
  have hXnD : ∀ x ∈ ({z, q} : Finset V), ∀ c ∈ D, c ≠ v → c ≠ x ∧ ¬ G.Adj c x := by
    intro x hx c hc hcv
    refine ⟨?_, fun h => hcv (hXD x hx c hc h)⟩
    simp only [mem_insert, mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact fun h => zD (h ▸ hc)
    · exact fun h => hq.1 (h ▸ hc)
  have hmin : MinIVD G ((D \ {v}) ∪ {z, q}) := by
    refine minIVD_of_private hiS hvS fun s hs => ?_
    rcases mem_union.mp hs with hs' | hs'
    · have hsD := (mem_sdiff.mp hs').1
      have hsv : s ≠ v := by simpa using (mem_sdiff.mp hs').2
      -- find a private neighbour of `s` with no neighbour in `{z, q}`
      obtain ⟨u, hu, hux⟩ : ∃ u, Pr G D s u ∧ ¬ G.Adj z u ∧ ¬ G.Adj q u := by
        obtain ⟨u0, hu0⟩ := exists_priv hD hsD
        by_cases hsing : ∀ u, Pr G D s u → u = u0
        · refine ⟨u0, hu0, fun h => ?_, claim s hsD hsv u0 hu0 hsing⟩
          exact hz (((swap1 hw hB hsD hu0 hsing).2 z).mp (dm_of_adj (by simp) h.symm))
        · push_neg at hsing
          obtain ⟨u1, hu1, hne⟩ := hsing
          by_contra hcon
          push_neg at hcon
          have b0 := hcon u0 hu0
          have b1 := hcon u1 hu1
          have sz : s ≠ z := fun h => zD (h ▸ hsD)
          have sq : s ≠ q := fun h => hq.1 (h ▸ hsD)
          have c1 : ∀ w, G.Adj w u0 → G.Adj w u1 → w ≠ s → False := fun w h0 h1 hws =>
            hg.no4 s u0 w u1 hu0.2.1 h0.symm h1 hu1.2.1.symm (Ne.symm hws) (Ne.symm hne)
          have c2 : ∀ a b, Pr G D s a → Pr G D s b → a ≠ b → G.Adj q a → G.Adj z b → False :=
            fun a b ha hb hab hqa hzb =>
              hg.nb7 hq.2.1 hqa ha.2.1.symm hb.2.1 hzb.symm hpz.symm hpP.2.1.symm
                (fun h => ha.1 (h ▸ hv)) (Ne.symm sq) hab sz
                (Pr.ne_of_ne hb hpP hv hsv) (Ne.symm vz) hqp.symm
          by_cases h0 : G.Adj z u0
          · by_cases h1 : G.Adj z u1
            · exact c1 z h0 h1 (Ne.symm sz)
            · exact c2 u1 u0 hu1 hu0 hne (b1 h1) h0
          · by_cases h1 : G.Adj z u1
            · exact c2 u0 u1 hu0 hu1 (Ne.symm hne) (b0 h0) h1
            · exact c1 q (b0 h0) (b1 h1) (Ne.symm sq)
      refine priv_keep hi hXD hsD hsv hu ?_ ?_
      · intro x hx; simp only [mem_insert, mem_singleton] at hx
        rcases hx with rfl | rfl
        exacts [hux.1, hux.2]
      · simp only [mem_insert, mem_singleton]
        rintro (h | h)
        · exact hz (h ▸ dm_of_adj hsD hu.2.1)
        · exact Pr.ne_of_ne hq hu hsD (Ne.symm hsv) h.symm
    · simp only [mem_insert, mem_singleton] at hs'
      rcases hs' with rfl | rfl
      · refine priv_new hpz (by simp) ?_ ?_ (hXnD _ (by simp)) ?_ (fun x' hx' => hXX x' hx' _ (by simp))
        · simp only [mem_insert, mem_singleton]
          rintro (h | h)
          · exact hz (h ▸ dm_of_adj hv hpP.2.1)
          · exact hqp h.symm
        · intro c hc hcv
          exact ⟨fun h => hpP.1 (h ▸ hc), fun h => hcv (hpP.2.2 c hc h)⟩
        · intro x' hx' hadj; simp only [mem_insert, mem_singleton] at hx'
          rcases hx' with rfl | rfl
          · rfl
          · exact (hg.no3 v x' p hq.2.1 hadj hpP.2.1.symm).elim
      · refine priv_new hq.2.1 (by simp) ?_ ?_ (hXnD _ (by simp)) ?_ (fun x' hx' => hXX x' hx' _ (by simp))
        · simp only [mem_insert, mem_singleton]
          rintro (h | h)
          · exact vz h
          · exact hq.1 (h ▸ hv)
        · intro c hc hcv
          exact ⟨hcv, fun h => hi c hc v hv h⟩
        · intro x' hx' hadj; simp only [mem_insert, mem_singleton] at hx'
          rcases hx' with rfl | rfl
          · exact (hz (dm_of_adj hv hadj.symm)).elim
          · rfl
  have hcard := card_exch (D := D) (R := {v}) (T := {z, q}) (by simpa using hv) (by
    intro t ht; simp only [mem_insert, mem_singleton] at ht
    rcases ht with rfl | rfl
    exacts [zD, hq.1])
  rw [card_singleton, card_pair zq] at hcard
  have := hw _ _ hmin hD
  omega

end WVC
