import WVC.Nine

/-! # Three low centers on a nine-cycle force degree two around the cycle -/

namespace WVC
open Finset Classical

variable {V : Type*} {G : SimpleGraph V} {D : Finset V} {d a x e p q f y b : V}

/-- If the three centers of the nine-cycle have degree two, then `a` has degree two. -/
theorem three_low_a (hg : GirthGE8 G) (hw : WellVeCovered G) (E : EDS G D) (hD : MinIVD G D)
    (N : Nine G D d a x e p q f y b)
    (ld : ∀ v, G.Adj d v → v = a ∨ v = b) (le : ∀ v, G.Adj e v → v = x ∨ v = p)
    (lf : ∀ v, G.Adj f v → v = q ∨ v = y) : ∀ v, G.Adj a v → v = d ∨ v = x := by
  have na := N.na E hg; have np := N.np E hg; have ny := N.ny E hg
  have nap := N.nap E hg
  have nay : ¬ G.Adj a y := N.naf E hg N.fy
  have npy : ¬ G.Adj p y := fun h => N.qy (N.pf E hg N.fy h).symm
  have hR : ({d, e, f} : Finset V) ⊆ D := by
    intro s hs; simp only [mem_insert, mem_singleton] at hs
    rcases hs with rfl | rfl | rfl
    exacts [N.hd, N.he, N.hf]
  have hT : ∀ t ∈ ({a, p, y} : Finset V), t ∉ D := by
    intro s hs; simp only [mem_insert, mem_singleton] at hs
    rcases hs with rfl | rfl | rfl
    exacts [na, np, ny]
  have haS : a ∈ (D \ {d, e, f}) ∪ ({a, p, y} : Finset V) := by simp
  have hpS : p ∈ (D \ {d, e, f}) ∪ ({a, p, y} : Finset V) := by simp
  have hyS : y ∈ (D \ {d, e, f}) ∪ ({a, p, y} : Finset V) := by simp
  have hi : Indep G ((D \ {d, e, f}) ∪ {a, p, y}) := by
    refine indep_exch E ?_ (pw3 nap nay npy)
    intro s hs; simp only [mem_insert, mem_singleton] at hs
    rcases hs with rfl | rfl | rfl
    · exact ⟨d, by simp, N.hd, N.da⟩
    · exact ⟨e, by simp, N.he, N.ep⟩
    · exact ⟨f, by simp, N.hf, N.fy⟩
  have hdom : ∀ v, v ∉ (D \ {d, e, f}) ∪ ({a, p, y} : Finset V) →
      ∃ c ∈ (D \ {d, e, f}) ∪ ({a, p, y} : Finset V), G.Adj c v := by
    intro v hv
    by_cases hvD : v ∈ D
    · have : v ∈ ({d, e, f} : Finset V) := by
        by_contra h; exact hv (mem_union.mpr (Or.inl (mem_sdiff.mpr ⟨hvD, h⟩)))
      simp only [mem_insert, mem_singleton] at this
      rcases this with h | h | h
      · exact ⟨a, haS, h ▸ N.da.symm⟩
      · exact ⟨p, hpS, h ▸ N.ep.symm⟩
      · exact ⟨y, hyS, h ▸ N.fy.symm⟩
    · obtain ⟨c, hc, hcv⟩ := E.dom v hvD
      by_cases hcR : c ∈ ({d, e, f} : Finset V)
      · simp only [mem_insert, mem_singleton] at hcR
        rcases hcR with h | h | h
        · rw [h] at hcv
          rcases ld v hcv with h' | h'
          · exact absurd (h' ▸ haS) hv
          · exact ⟨y, hyS, h' ▸ N.yb.symm⟩
        · rw [h] at hcv
          rcases le v hcv with h' | h'
          · exact ⟨a, haS, h' ▸ N.ax⟩
          · exact absurd (h' ▸ hpS) hv
        · rw [h] at hcv
          rcases lf v hcv with h' | h'
          · exact ⟨p, hpS, h' ▸ N.pq⟩
          · exact absurd (h' ▸ hyS) hv
      · exact ⟨c, mem_union.mpr (Or.inl (mem_sdiff.mpr ⟨hc, hcR⟩)), hcv⟩
  have hcard := card_exch hR hT
  rw [card3 N.de N.df N.ef, card3 (E.ne_block N.hd N.he N.de N.da N.ep)
    (E.ne_block N.hd N.hf N.df N.da N.fy) (E.ne_block N.he N.hf N.ef N.ep N.fy)] at hcard
  have ES : EDS G ((D \ {d, e, f}) ∪ {a, p, y}) := eds_of_dom hg hw hD hi hdom (by omega)
  intro v hav
  by_contra hcon
  push_neg at hcon
  have hvD : v ∉ D := fun h => hcon.1 (E.uniq a v d h N.hd hav.symm N.da)
  obtain ⟨c, hc, hcv⟩ := E.dom v hvD
  by_cases hcR : c ∈ ({d, e, f} : Finset V)
  · simp only [mem_insert, mem_singleton] at hcR
    rcases hcR with h | h | h
    · rw [h] at hcv
      rcases ld v hcv with h' | h'
      · exact G.loopless a (h' ▸ hav)
      · exact E.block_indep hg N.da N.db (h' ▸ hav)
    · rw [h] at hcv
      rcases le v hcv with h' | h'
      · exact hcon.2 h'
      · exact nap (h' ▸ hav)
    · rw [h] at hcv
      exact N.naf E hg hcv hav
  · have hcS : c ∈ (D \ {d, e, f}) ∪ ({a, p, y} : Finset V) :=
      mem_union.mpr (Or.inl (mem_sdiff.mpr ⟨hc, hcR⟩))
    have := ES.uniq v c a hcS haS hcv hav
    exact na (this ▸ hc)

/-- With three low centers, all six non-centers of the nine-cycle have degree two. -/
theorem three_low (hg : GirthGE8 G) (hw : WellVeCovered G) (E : EDS G D) (hD : MinIVD G D)
    (N : Nine G D d a x e p q f y b)
    (ld : ∀ v, G.Adj d v → v = a ∨ v = b) (le : ∀ v, G.Adj e v → v = x ∨ v = p)
    (lf : ∀ v, G.Adj f v → v = q ∨ v = y) :
    (∀ v, G.Adj a v → v = d ∨ v = x) ∧ (∀ v, G.Adj x v → v = e ∨ v = a) ∧
    (∀ v, G.Adj p v → v = e ∨ v = q) ∧ (∀ v, G.Adj q v → v = f ∨ v = p) ∧
    (∀ v, G.Adj y v → v = f ∨ v = b) ∧ (∀ v, G.Adj b v → v = d ∨ v = y) := by
  have ld' : ∀ v, G.Adj d v → v = b ∨ v = a := fun v h => (ld v h).symm
  have le' : ∀ v, G.Adj e v → v = p ∨ v = x := fun v h => (le v h).symm
  have lf' : ∀ v, G.Adj f v → v = y ∨ v = q := fun v h => (lf v h).symm
  refine ⟨three_low_a hg hw E hD N ld le lf, ?_, ?_, ?_, ?_, ?_⟩
  · exact three_low_a hg hw E hD N.refl.rot.rot le ld lf'
  · exact three_low_a hg hw E hD N.rot le' lf ld'
  · exact three_low_a hg hw E hD N.refl.rot lf le' ld
  · exact three_low_a hg hw E hD N.rot.rot lf' ld' le
  · exact three_low_a hg hw E hD N.refl ld' lf' le'

end WVC
