import WVC.LowCenter
import WVC.Bridge3

/-! # Main theorem: no connected well-ve-covered graph with δ ≥ 2 has girth 8 -/

namespace WVC
open Finset Classical

variable {V : Type*} {G : SimpleGraph V}

/-- `G` contains a cycle of length `k` (for `k ≥ 3`): `k` distinct vertices, cyclically
adjacent. -/
def HasCycle (G : SimpleGraph V) (k : ℕ) [NeZero k] : Prop :=
  ∃ c : Fin k → V, Function.Injective c ∧ ∀ i, G.Adj (c i) (c (i + 1))

theorem inj3 {a b c : V} (h1 : a ≠ b) (h2 : b ≠ c) (h3 : c ≠ a) :
    Function.Injective ![a, b, c] := by
  intro i j h; fin_cases i <;> fin_cases j <;> simp_all

/-- Girth at least eight, i.e. no cycles of length 3,…,7, gives the explicit form. -/
theorem girthGE8_of (h3 : ¬ HasCycle G 3) (h4 : ¬ HasCycle G 4) (h5 : ¬ HasCycle G 5)
    (h6 : ¬ HasCycle G 6) (h7 : ¬ HasCycle G 7) : GirthGE8 G := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro a b c hab hbc hca
    refine h3 ⟨(fun i : Fin 3 => match i with | 0 => a | 1 => b | 2 => c), ?_, ?_⟩
    · have := hab.ne; have := hbc.ne; have := hca.ne
      intro i j h; fin_cases i <;> fin_cases j <;>
        first | rfl | exact absurd h (by assumption) | exact absurd h.symm (by assumption)
    · intro i; fin_cases i <;> assumption
  · intro a b c d hab hbc hcd hda n1 n2
    refine h4 ⟨(fun i : Fin 4 => match i with | 0 => a | 1 => b | 2 => c | 3 => d), ?_, ?_⟩
    · have := hab.ne; have := hbc.ne; have := hcd.ne; have := hda.ne
      intro i j h; fin_cases i <;> fin_cases j <;>
        first | rfl | exact absurd h (by assumption) | exact absurd h.symm (by assumption)
    · intro i; fin_cases i <;> assumption
  · intro a b c d e hab hbc hcd hde hea n1 n2 n3 n4 n5
    refine h5 ⟨(fun i : Fin 5 => match i with | 0 => a | 1 => b | 2 => c | 3 => d | 4 => e), ?_, ?_⟩
    · have := hab.ne; have := hbc.ne; have := hcd.ne; have := hde.ne; have := hea.ne
      intro i j h; fin_cases i <;> fin_cases j <;>
        first | rfl | exact absurd h (by assumption) | exact absurd h.symm (by assumption)
    · intro i; fin_cases i <;> assumption
  · intro a b c d e f hab hbc hcd hde hef hfa n1 n2 n3 n4 n5 n6 n7 n8 n9
    refine h6 ⟨(fun i : Fin 6 => match i with | 0 => a | 1 => b | 2 => c | 3 => d | 4 => e | 5 => f), ?_, ?_⟩
    · have := hab.ne; have := hbc.ne; have := hcd.ne; have := hde.ne; have := hef.ne
      have := hfa.ne
      intro i j h; fin_cases i <;> fin_cases j <;>
        first | rfl | exact absurd h (by assumption) | exact absurd h.symm (by assumption)
    · intro i; fin_cases i <;> assumption
  · intro a b c d e f g hab hbc hcd hde hef hfg hga n1 n2 n3 n4 n5 n6 n7 n8 n9 n10 n11 n12 n13 n14
    refine h7 ⟨(fun i : Fin 7 => match i with | 0 => a | 1 => b | 2 => c | 3 => d | 4 => e | 5 => f | 6 => g), ?_, ?_⟩
    · have := hab.ne; have := hbc.ne; have := hcd.ne; have := hde.ne; have := hef.ne
      have := hfg.ne; have := hga.ne
      intro i j h; fin_cases i <;> fin_cases j <;>
        first | rfl | exact absurd h (by assumption) | exact absurd h.symm (by assumption)
    · intro i; fin_cases i <;> assumption

/-- `G` is a nine-cycle: there is a surjection `φ : Fin 9 → V` with `φ i ~ φ (i+1)` and no
other adjacencies. -/
def IsC9 (G : SimpleGraph V) : Prop :=
  ∃ φ : Fin 9 → V, (∀ i, G.Adj (φ i) (φ (i + 1))) ∧
    (∀ i u, G.Adj (φ i) u → u = φ (i + 1) ∨ u = φ (i - 1)) ∧ ∀ v, ∃ i, v = φ i

/-- **Main theorem.** A connected well-ve-covered graph with minimum degree at least two and
girth at least eight is the nine-cycle. -/
theorem main [Fintype V] (hc : G.Connected) (hg : GirthGE8 G) (hw : WellVeCovered G)
    (hm : MinDegTwo G) : IsC9 G := by
  haveI : Nonempty V := hc.nonempty
  obtain ⟨D, E⟩ := exists_eds hg hw hm
  obtain ⟨e0, he0, u0, v0, hlow⟩ := low_center hg hw hm E
  obtain ⟨x0, z0, hxz, hex, hez⟩ := hm e0
  have le0 : ∀ v, G.Adj e0 v → v = x0 ∨ v = z0 := by
    intro v hv
    rcases hlow x0 hex with h1 | h1 <;> rcases hlow z0 hez with h2 | h2 <;>
      rcases hlow v hv with h3 | h3
    all_goals first
      | exact absurd (h1.trans h2.symm) hxz
      | exact Or.inl (h3.trans h1.symm)
      | exact Or.inr (h3.trans h2.symm)
  obtain ⟨d, a, x, e, p, q, f, y, b, N, Ld, Le, Lf, La, Lx, Lp, Lq, Ly, Lb⟩ :=
    nine_of_low hg hw hm E he0 hex hez hxz le0
  let φ : Fin 9 → V := fun i => match i with
    | 0 => d | 1 => a | 2 => x | 3 => e | 4 => p | 5 => q | 6 => f | 7 => y | 8 => b
  have hadj : ∀ i, G.Adj (φ i) (φ (i + 1)) := by
    intro i
    fin_cases i
    exacts [N.da, N.ax, N.ex.symm, N.ep, N.pq, N.fq.symm, N.fy, N.yb.symm, N.db.symm]
  have hnb : ∀ i u, G.Adj (φ i) u → u = φ (i + 1) ∨ u = φ (i - 1) := by
    intro i
    fin_cases i
    exacts [fun u h => Ld u h, fun u h => (La u h).symm, fun u h => Lx u h,
      fun u h => (Le u h).symm, fun u h => (Lp u h).symm, fun u h => Lq u h,
      fun u h => (Lf u h).symm, fun u h => (Ly u h).symm, fun u h => Lb u h]
  refine ⟨φ, hadj, hnb, ?_⟩
  have closed : ∀ u v (w : G.Walk u v), (∃ i, u = φ i) → ∃ i, v = φ i := by
    intro u v w
    induction w with
    | nil => exact id
    | cons h _ ih =>
      rintro ⟨i, rfl⟩
      rcases hnb i _ h with h' | h'
      exacts [ih ⟨_, h'⟩, ih ⟨_, h'⟩]
  intro v
  obtain ⟨w⟩ := hc.preconnected d v
  exact closed d v w ⟨0, rfl⟩

/-- The nine-cycle contains no eight-cycle. -/
theorem IsC9.no8 (h : IsC9 G) : ¬ HasCycle G 8 := by
  rintro ⟨c, cinj, cadj⟩
  obtain ⟨φ, hadj, hnb, hsurj⟩ := h
  let γ : ℕ → V := fun n => c (n : Fin 8)
  have γadj : ∀ n, G.Adj (γ n) (γ (n + 1)) := by
    intro n
    have := cadj (n : Fin 8)
    simpa [γ] using this
  have γne : ∀ n, γ (n + 2) ≠ γ n := by
    intro n h
    have := cinj h
    have h2 : ((n + 2 : ℕ) : Fin 8) = (n : Fin 8) + 2 := by push_cast; rfl
    rw [h2] at this
    have : (2 : Fin 8) = 0 := by simpa using this
    exact absurd this (by decide)
  have γ8 : γ 8 = γ 0 := by simp [γ]
  obtain ⟨j, hj⟩ := hsurj (γ 0)
  have key : ∀ s : Fin 9, (s = 1 ∨ s = -1) → γ 1 = φ (j + s) →
      ∀ n : ℕ, γ n = φ (j + n * s) ∧ γ (n + 1) = φ (j + (n + 1 : ℕ) * s) := by
    intro s hs h1 n
    induction n with
    | zero => exact ⟨by simpa using hj, by simpa using h1⟩
    | succ n ih =>
      refine ⟨ih.2, ?_⟩
      have hstep := γadj (n + 1)
      rw [ih.2] at hstep
      have hne := γne n
      rw [ih.1] at hne
      rcases hs with rfl | rfl
      · rcases hnb _ _ hstep with h' | h'
        · rw [h']; congr 1; push_cast; ring
        · exfalso; apply hne; rw [h']; congr 1; push_cast; ring
      · rcases hnb _ _ hstep with h' | h'
        · exfalso; apply hne; rw [h']; congr 1; push_cast; ring
        · rw [h']; congr 1; push_cast; ring
  have fin : ∀ s : Fin 9, (s = 1 ∨ s = -1) → γ 1 = φ (j + s) → False := by
    intro s hs h1
    have h8 := (key s hs h1 8).1
    rw [γ8, hj] at h8
    rcases hs with rfl | rfl
    · have e1 : j + ((8 : ℕ) : Fin 9) * 1 = j - 1 := by
        have : ((8 : ℕ) : Fin 9) = -1 := by decide
        rw [this]; ring
      rw [e1] at h8
      have := hadj (j - 1)
      rw [sub_add_cancel, ← h8] at this
      exact G.loopless _ this
    · have e1 : j + ((8 : ℕ) : Fin 9) * (-1) = j + 1 := by
        have : ((8 : ℕ) : Fin 9) = -1 := by decide
        rw [this]; ring
      rw [e1] at h8
      have := hadj j
      rw [← h8] at this
      exact G.loopless _ this
  have h01 := γadj 0
  rw [hj] at h01
  rcases hnb j _ h01 with h' | h'
  · exact fin 1 (Or.inl rfl) h'
  · exact fin (-1) (Or.inr rfl) (by rw [h', sub_eq_add_neg])

/-- **Conjecture (a) of arXiv:2612.08962.** No connected well-ve-covered graph with minimum
degree at least two has girth eight. -/
theorem no_girth_eight [Fintype V] (hc : G.Connected) (hw : WellVeCovered G) (hm : MinDegTwo G)
    (h3 : ¬ HasCycle G 3) (h4 : ¬ HasCycle G 4) (h5 : ¬ HasCycle G 5) (h6 : ¬ HasCycle G 6)
    (h7 : ¬ HasCycle G 7) : ¬ HasCycle G 8 :=
  (main hc (girthGE8_of h3 h4 h5 h6 h7) hw hm).no8

end WVC

#print axioms WVC.main
#print axioms WVC.no_girth_eight
