import WVC.Gen

/-! # Two low centers on a nine-cycle: the third center is low as well -/

namespace WVC
open Finset Classical

variable {V : Type*} {G : SimpleGraph V} {D : Finset V} {d a x e p q f y b : V}

/-- Step 1–3: with `d, e` of degree two, every `t ∈ C_f \ {q, y}` yields a degree-two center
`h` with `C_h = {u, v}`, `a ~ u`, `v ~ t`. -/
theorem typeI (hg : GirthGE8 G) (hw : WellVeCovered G) (hm : MinDegTwo G) (E : EDS G D)
    (hD : MinIVD G D) (N : Nine G D d a x e p q f y b)
    (ld : ∀ v, G.Adj d v → v = a ∨ v = b) (le : ∀ v, G.Adj e v → v = x ∨ v = p)
    {t : V} (ft : G.Adj f t) (tq : t ≠ q) (ty : t ≠ y) :
    ∃ h u v, h ∈ D ∧ h ≠ d ∧ h ≠ f ∧ G.Adj h u ∧ G.Adj h v ∧ u ≠ v ∧
      (∀ m, G.Adj h m → m = u ∨ m = v) ∧ G.Adj a u ∧ G.Adj v t := by
  obtain ⟨h, u, v, hh, hhe, hhd, hhf, hu, hv, huv, deg2, hcase⟩ :=
    gen_blocked hg hw hm E hD N.refl.rot.rot ld ft ty tq
  rcases hcase with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact ⟨h, u, v, hh, hhd, hhf, hu, hv, huv, deg2, h1, h2⟩
  · exfalso
    have N' : Nine G D d a x e p v h u b :=
      ⟨N.hd, N.he, hh, N.da, N.db, N.ex, N.ep, hv, hu, N.ax, h2.symm, h1, N.de, Ne.symm hhe,
        Ne.symm hhd, N.ab, N.xp, Ne.symm huv⟩
    have := (three_low hg hw E hD N' ld le (fun m hm' => (deg2 m hm').symm)).2.2.2.2.2 y N.yb
    rcases this with h' | h'
    · exact N.ny E hg (h' ▸ N.hd)
    · exact hhf (E.uniq u h f hh N.hf hu (h' ▸ N.fy))

/-- Step 4: with `d, e` of degree two, `y` has degree two. -/
theorem two_low_y [Fintype V] (hg : GirthGE8 G) (hw : WellVeCovered G) (hm : MinDegTwo G)
    (E : EDS G D) (hD : MinIVD G D) (N : Nine G D d a x e p q f y b)
    (ld : ∀ v, G.Adj d v → v = a ∨ v = b) (le : ∀ v, G.Adj e v → v = x ∨ v = p) :
    ∀ m, G.Adj y m → m = f ∨ m = b := by
  have hd := N.hd; have he := N.he; have hf := N.hf
  have na := N.na E hg; have nb := N.nb E hg; have ny := N.ny E hg
  have hA : ∀ s, G.Adj f s ∧ s ≠ y → ∃ h u v, h ∈ D ∧ h ≠ d ∧ h ≠ f ∧ G.Adj h u ∧ G.Adj h v ∧
      u ≠ v ∧ (∀ m, G.Adj h m → m = u ∨ m = v) ∧ G.Adj a u ∧ G.Adj v s := by
    rintro s ⟨fs, sy⟩
    by_cases sq : s = q
    · subst sq
      exact ⟨e, x, p, he, Ne.symm N.de, N.ef, N.ex, N.ep, N.xp, le, N.ax, N.pq⟩
    · exact typeI hg hw hm E hD N ld le fs sq sy
  haveI : Nonempty V := ⟨d⟩
  choose! H U W spec using hA
  have HD : ∀ {t}, G.Adj f t ∧ t ≠ y → H t ∈ D := fun h => (spec _ h).1
  have Hd : ∀ {t}, G.Adj f t ∧ t ≠ y → H t ≠ d := fun h => (spec _ h).2.1
  have Hf : ∀ {t}, G.Adj f t ∧ t ≠ y → H t ≠ f := fun h => (spec _ h).2.2.1
  have HU : ∀ {t}, G.Adj f t ∧ t ≠ y → G.Adj (H t) (U t) := fun h => (spec _ h).2.2.2.1
  have HW : ∀ {t}, G.Adj f t ∧ t ≠ y → G.Adj (H t) (W t) := fun h => (spec _ h).2.2.2.2.1
  have UW : ∀ {t}, G.Adj f t ∧ t ≠ y → U t ≠ W t := fun h => (spec _ h).2.2.2.2.2.1
  have H2 : ∀ {t}, G.Adj f t ∧ t ≠ y → ∀ m, G.Adj (H t) m → m = U t ∨ m = W t :=
    fun h => (spec _ h).2.2.2.2.2.2.1
  have aU : ∀ {t}, G.Adj f t ∧ t ≠ y → G.Adj a (U t) := fun h => (spec _ h).2.2.2.2.2.2.2.1
  have Wt : ∀ {t}, G.Adj f t ∧ t ≠ y → G.Adj (W t) t := fun h => (spec _ h).2.2.2.2.2.2.2.2
  have nU : ∀ {t}, G.Adj f t ∧ t ≠ y → U t ∉ D := fun h => E.notin (HD h) (HU h)
  have nW : ∀ {t}, G.Adj f t ∧ t ≠ y → W t ∉ D := fun h => E.notin (HD h) (HW h)
  have Hinj : ∀ {s t}, G.Adj f s ∧ s ≠ y → G.Adj f t ∧ t ≠ y → H s = H t → s = t := by
    intro s t hs ht hst
    exact (E.block_edge hg hf (HD hs) (Ne.symm (Hf hs)) hs.1 ht.1 (HW hs) (hst ▸ HW ht)
      (Wt hs).symm (Wt ht).symm).1
  let P : V → Prop := fun s => (s ∈ D ∧ s ≠ d ∧ s ≠ f ∧ ∀ t, G.Adj f t ∧ t ≠ y → s ≠ H t) ∨
    s = a ∨ s = y ∨ ∃ t, (G.Adj f t ∧ t ≠ y) ∧ s = W t
  let S : Finset V := univ.filter P
  have mS : ∀ s, s ∈ S ↔ P s := fun s => by simp [S]
  have F_Da : ∀ c, c ∈ D → c ≠ d → ¬ G.Adj c a := fun c hc hcd h =>
    hcd (E.uniq a c d hc hd h N.da)
  have F_Dy : ∀ c, c ∈ D → c ≠ f → ¬ G.Adj c y := fun c hc hcf h =>
    hcf (E.uniq y c f hc hf h N.fy)
  have F_DW : ∀ c t, G.Adj f t ∧ t ≠ y → c ∈ D → c ≠ H t → ¬ G.Adj c (W t) :=
    fun c t ht hc hcH h => hcH (E.uniq (W t) c (H t) hc (HD ht) h (HW ht))
  have F_ay : ¬ G.Adj a y := N.naf E hg N.fy
  have F_aW : ∀ t, G.Adj f t ∧ t ≠ y → ¬ G.Adj a (W t) := fun t ht h =>
    UW ht (E.block_edge hg hd (HD ht) (Ne.symm (Hd ht)) N.da N.da (HU ht) (HW ht) (aU ht) h).2
  have F_yW : ∀ t, G.Adj f t ∧ t ≠ y → ¬ G.Adj y (W t) := fun t ht h =>
    ht.2 (E.block_edge hg hf (HD ht) (Ne.symm (Hf ht)) N.fy ht.1 (HW ht) (HW ht) h
      (Wt ht).symm).1.symm
  have F_WW : ∀ s t, G.Adj f s ∧ s ≠ y → G.Adj f t ∧ t ≠ y → ¬ G.Adj (W s) (W t) := by
    intro s t hs ht h
    by_cases hst : H s = H t
    · have := Hinj hs ht hst
      subst this; exact G.loopless _ h
    · exact hg.nb7 (HW hs).symm (HU hs) (aU hs).symm (aU ht) (HU ht).symm (HW ht) h.symm
        (Ne.symm (UW hs)) (E.ne (HD hs) na) (E.ne_block (HD hs) (HD ht) hst (HU hs) (HU ht))
        (E.ne (HD ht) na).symm (UW ht) (E.ne (HD ht) (nW hs)) (E.ne (HD hs) (nW ht)).symm
  have hiS : Indep G S := by
    intro u hu v hv huv
    rcases (mS u).mp hu with ⟨uD, ud, uf, uH⟩ | rfl | rfl | ⟨s, hs, rfl⟩ <;>
    rcases (mS v).mp hv with ⟨vD, vd, vf, vH⟩ | rfl | rfl | ⟨t, ht, rfl⟩
    · exact E.indep u uD v vD huv
    · exact F_Da u uD ud huv
    · exact F_Dy u uD uf huv
    · exact F_DW u t ht uD (uH t ht) huv
    · exact F_Da v vD vd huv.symm
    · exact G.loopless _ huv
    · exact F_ay huv
    · exact F_aW t ht huv
    · exact F_Dy v vD vf huv.symm
    · exact F_ay huv.symm
    · exact G.loopless _ huv
    · exact F_yW t ht huv
    · exact F_DW v s hs vD (vH s hs) huv.symm
    · exact F_aW s hs huv.symm
    · exact F_yW s hs huv.symm
    · exact F_WW s t hs ht huv
  have haS : a ∈ S := (mS a).mpr (Or.inr (Or.inl rfl))
  have hyS : y ∈ S := (mS y).mpr (Or.inr (Or.inr (Or.inl rfl)))
  have hWS : ∀ t, G.Adj f t ∧ t ≠ y → W t ∈ S := fun t ht =>
    (mS _).mpr (Or.inr (Or.inr (Or.inr ⟨t, ht, rfl⟩)))
  -- every vertex outside `S` has a designated neighbour in `S`
  have hdomS : ∀ v, v ∉ S → ∃ c ∈ S, G.Adj c v := by
    intro v hv
    by_cases hvD : v ∈ D
    · by_cases h1 : v = d
      · exact ⟨a, haS, h1 ▸ N.da.symm⟩
      by_cases h2 : v = f
      · exact ⟨y, hyS, h2 ▸ N.fy.symm⟩
      by_cases h3 : ∀ t, G.Adj f t ∧ t ≠ y → v ≠ H t
      · exact absurd ((mS v).mpr (Or.inl ⟨hvD, h1, h2, h3⟩)) hv
      · push_neg at h3
        obtain ⟨t, ht, rfl⟩ := h3
        exact ⟨W t, hWS t ht, (HW ht).symm⟩
    · obtain ⟨c, hc, hcv⟩ := E.dom v hvD
      by_cases h1 : c = d
      · subst h1
        rcases ld v hcv with rfl | rfl
        · exact absurd haS hv
        · exact ⟨y, hyS, N.yb.symm⟩
      by_cases h2 : c = f
      · subst h2
        by_cases h : v = y
        · exact absurd (h ▸ hyS) hv
        · exact ⟨W v, hWS v ⟨hcv, h⟩, Wt ⟨hcv, h⟩⟩
      by_cases h3 : ∀ t, G.Adj f t ∧ t ≠ y → c ≠ H t
      · exact ⟨c, (mS c).mpr (Or.inl ⟨hc, h1, h2, h3⟩), hcv⟩
      · push_neg at h3
        obtain ⟨t, ht, rfl⟩ := h3
        rcases H2 ht v hcv with rfl | rfl
        · exact ⟨a, haS, aU ht⟩
        · exact absurd (hWS t ht) hv
  have hcard : S.card ≤ D.card := by
    apply card_le_of_centers E
    · intro s hs s' hs' hsD hs'D c hc hcs hcs'
      rcases (mS s).mp hs with ⟨sD, _⟩ | rfl | rfl | ⟨t, ht, rfl⟩
      · exact absurd sD hsD
      all_goals rcases (mS s').mp hs' with ⟨sD', _⟩ | rfl | rfl | ⟨t', ht', rfl⟩
      all_goals first
        | exact absurd sD' hs'D
        | rfl
        | skip
      · exact absurd ((E.uniq _ _ _ hd hc N.da hcs).trans (E.uniq _ _ _ hc hf hcs' N.fy)) N.df
      · exact absurd ((E.uniq _ _ _ hd hc N.da hcs).trans (E.uniq _ _ _ hc (HD ht') hcs' (HW ht')))
          (Ne.symm (Hd ht'))
      · exact absurd ((E.uniq _ _ _ hd hc N.da hcs').trans (E.uniq _ _ _ hc hf hcs N.fy)) N.df
      · exact absurd ((E.uniq _ _ _ hf hc N.fy hcs).trans (E.uniq _ _ _ hc (HD ht') hcs' (HW ht')))
          (Ne.symm (Hf ht'))
      · exact absurd ((E.uniq _ _ _ hd hc N.da hcs').trans (E.uniq _ _ _ hc (HD ht) hcs (HW ht)))
          (Ne.symm (Hd ht))
      · exact absurd ((E.uniq _ _ _ hf hc N.fy hcs').trans (E.uniq _ _ _ hc (HD ht) hcs (HW ht)))
          (Ne.symm (Hf ht))
      · have h1 : H t = H t' :=
          (E.uniq _ _ _ (HD ht) hc (HW ht) hcs).trans (E.uniq _ _ _ hc (HD ht') hcs' (HW ht'))
        rw [Hinj ht ht' h1]
    · intro s hs hsD c hc hcs hcS
      rcases (mS c).mp hcS with ⟨_, cd, cf, cH⟩ | rfl | rfl | ⟨t', ht', rfl⟩
      · rcases (mS s).mp hs with ⟨sD, _⟩ | rfl | rfl | ⟨t, ht, rfl⟩
        · exact hsD sD
        · exact cd (E.uniq _ _ _ hc hd hcs N.da)
        · exact cf (E.uniq _ _ _ hc hf hcs N.fy)
        · exact cH t ht (E.uniq _ _ _ hc (HD ht) hcs (HW ht))
      · exact na hc
      · exact ny hc
      · exact nW ht' hc
  have ES : EDS G S := eds_of_dom hg hw hD hiS hdomS hcard
  intro m hym
  have hmS : m ∉ S := fun h => hiS y hyS m h hym
  have only : ∀ c, c ∈ S → G.Adj c m → c = y := fun c hc hcm => ES.uniq m c y hc hyS hcm hym
  by_cases hmD : m ∈ D
  · left
    exact (E.uniq y m f hmD hf hym.symm N.fy)
  · right
    obtain ⟨c, hc, hcm⟩ := E.dom m hmD
    by_cases h1 : c = d
    · subst h1
      rcases ld m hcm with rfl | rfl
      · exact absurd haS hmS
      · rfl
    exfalso
    by_cases h2 : c = f
    · subst h2
      exact E.block_indep hg N.fy hcm hym
    by_cases h3 : ∀ t, G.Adj f t ∧ t ≠ y → c ≠ H t
    · have := only c ((mS c).mpr (Or.inl ⟨hc, h1, h2, h3⟩)) hcm
      exact ny (this ▸ hc)
    · push_neg at h3
      obtain ⟨t, ht, rfl⟩ := h3
      rcases H2 ht m hcm with rfl | rfl
      · have := only a haS (aU ht)
        exact E.ne_block hd hf N.df N.da N.fy this
      · exact hmS (hWS t ht)

end WVC
