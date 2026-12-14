import Mathlib

/-!
# Well-ve-covered graphs: definitions (following arXiv:2612.08962) and basic lemmas
-/

set_option linter.unusedSectionVars false

namespace WVC
open Finset Classical

variable {V : Type*} (G : SimpleGraph V)

/-- `s` ve-dominates the edge `uv`, i.e. `s ∈ N[u] ∪ N[v]`. -/
def Dom (s u v : V) : Prop := s = u ∨ G.Adj s u ∨ s = v ∨ G.Adj s v

/-- `S` is vertex-edge dominating: every edge is ve-dominated by a vertex of `S`. -/
def VeDom (S : Finset V) : Prop := ∀ u v, G.Adj u v → ∃ s ∈ S, Dom G s u v

def Indep (S : Finset V) : Prop := ∀ u ∈ S, ∀ v ∈ S, ¬ G.Adj u v

/-- Minimal independent ve-dominating set: independent, ve-dominating, and no proper subset
is ve-dominating. -/
def MinIVD (S : Finset V) : Prop :=
  Indep G S ∧ VeDom G S ∧ ∀ T, T ⊆ S → VeDom G T → T = S

/-- All minimal independent ve-dominating sets have the same cardinality. -/
def WellVeCovered : Prop := ∀ S T, MinIVD G S → MinIVD G T → S.card = T.card

/-- Minimum degree at least two. -/
def MinDegTwo : Prop := ∀ v, ∃ a b, a ≠ b ∧ G.Adj v a ∧ G.Adj v b

/-- Girth at least eight: no cycle of length 3,…,7.  A cycle of length `k` is a cyclic
sequence of `k` pairwise distinct vertices with consecutive ones adjacent; distinctness of
adjacent vertices is automatic, so only the non-adjacent pairs are listed. -/
structure GirthGE8 : Prop where
  no3 : ∀ a b c, G.Adj a b → G.Adj b c → G.Adj c a → False
  no4 : ∀ a b c d, G.Adj a b → G.Adj b c → G.Adj c d → G.Adj d a → a ≠ c → b ≠ d → False
  no5 : ∀ a b c d e, G.Adj a b → G.Adj b c → G.Adj c d → G.Adj d e → G.Adj e a →
    a ≠ c → b ≠ d → c ≠ e → d ≠ a → e ≠ b → False
  no6 : ∀ a b c d e f, G.Adj a b → G.Adj b c → G.Adj c d → G.Adj d e → G.Adj e f → G.Adj f a →
    a ≠ c → b ≠ d → c ≠ e → d ≠ f → e ≠ a → f ≠ b → a ≠ d → b ≠ e → c ≠ f → False
  no7 : ∀ a b c d e f g, G.Adj a b → G.Adj b c → G.Adj c d → G.Adj d e → G.Adj e f →
    G.Adj f g → G.Adj g a →
    a ≠ c → b ≠ d → c ≠ e → d ≠ f → e ≠ g → f ≠ a → g ≠ b →
    a ≠ d → b ≠ e → c ≠ f → d ≠ g → e ≠ a → f ≠ b → g ≠ c → False

variable {G}

/-- Closed walks of length 6 with no immediate backtracking do not exist. -/
theorem GirthGE8.nb6 (h : GirthGE8 G) {a b c d e f : V} (h1 : G.Adj a b) (h2 : G.Adj b c)
    (h3 : G.Adj c d) (h4 : G.Adj d e) (h5 : G.Adj e f) (h6 : G.Adj f a)
    (n1 : a ≠ c) (n2 : b ≠ d) (n3 : c ≠ e) (n4 : d ≠ f) (n5 : e ≠ a) (n6 : f ≠ b) : False := by
  by_cases e1 : a = d
  · subst e1; exact h.no3 a b c h1 h2 h3
  by_cases e2 : b = e
  · subst e2; exact h.no3 b c d h2 h3 h4
  by_cases e3 : c = f
  · subst e3; exact h.no3 c d e h3 h4 h5
  exact h.no6 a b c d e f h1 h2 h3 h4 h5 h6 n1 n2 n3 n4 n5 n6 e1 e2 e3

/-- Closed walks of length 7 with no immediate backtracking do not exist. -/
theorem GirthGE8.nb7 (h : GirthGE8 G) {a b c d e f g : V} (h1 : G.Adj a b) (h2 : G.Adj b c)
    (h3 : G.Adj c d) (h4 : G.Adj d e) (h5 : G.Adj e f) (h6 : G.Adj f g) (h7 : G.Adj g a)
    (n1 : a ≠ c) (n2 : b ≠ d) (n3 : c ≠ e) (n4 : d ≠ f) (n5 : e ≠ g) (n6 : f ≠ a)
    (n7 : g ≠ b) : False := by
  by_cases e1 : a = d
  · subst e1; exact h.no3 a b c h1 h2 h3
  by_cases e2 : b = e
  · subst e2; exact h.no3 b c d h2 h3 h4
  by_cases e3 : c = f
  · subst e3; exact h.no3 c d e h3 h4 h5
  by_cases e4 : d = g
  · subst e4; exact h.no3 d e f h4 h5 h6
  by_cases e5 : e = a
  · subst e5; exact h.no3 e f g h5 h6 h7
  by_cases e6 : f = b
  · subst e6; exact h.no3 f g a h6 h7 h1
  by_cases e7 : g = c
  · subst e7; exact h.no3 g a b h7 h1 h2
  exact h.no7 a b c d e f g h1 h2 h3 h4 h5 h6 h7 n1 n2 n3 n4 n5 n6 n7 e1 e2 e3 e4 e5 e6 e7

theorem GirthGE8.nb5 (h : GirthGE8 G) {a b c d e : V} (h1 : G.Adj a b) (h2 : G.Adj b c)
    (h3 : G.Adj c d) (h4 : G.Adj d e) (h5 : G.Adj e a)
    (n1 : a ≠ c) (n2 : b ≠ d) (n3 : c ≠ e) (n4 : d ≠ a) (n5 : e ≠ b) : False :=
  h.no5 a b c d e h1 h2 h3 h4 h5 n1 n2 n3 n4 n5

theorem Indep.mono {S T : Finset V} (h : Indep G S) (hTS : T ⊆ S) : Indep G T :=
  fun u hu v hv => h u (hTS hu) v (hTS hv)

/-- Every independent ve-dominating set contains a minimal one. -/
theorem exists_min : ∀ S : Finset V, Indep G S → VeDom G S → ∃ M, M ⊆ S ∧ MinIVD G M := by
  intro S
  induction S using Finset.strongInduction with
  | H S ih =>
    intro hi hv
    by_cases h : ∀ T, T ⊆ S → VeDom G T → T = S
    · exact ⟨S, Subset.refl S, hi, hv, h⟩
    · push_neg at h
      obtain ⟨T, hTS, hT, hne⟩ := h
      have hss : T ⊂ S := Finset.ssubset_iff_subset_ne.mpr ⟨hTS, hne⟩
      obtain ⟨M, hM, hMin⟩ := ih T hss (hi.mono hTS) hT
      exact ⟨M, hM.trans hTS, hMin⟩

/-- (W1) No independent ve-dominating set is smaller than a minimal one. -/
theorem WellVeCovered.card_le (hw : WellVeCovered G) {M₀ S : Finset V} (h₀ : MinIVD G M₀)
    (hi : Indep G S) (hv : VeDom G S) : M₀.card ≤ S.card := by
  obtain ⟨M, hM, hMin⟩ := exists_min S hi hv
  rw [hw M₀ M h₀ hMin]; exact card_le_card hM

/-- (W2) An independent ve-dominating set of the common cardinality is minimal. -/
theorem WellVeCovered.min_of_card_le (hw : WellVeCovered G) {M₀ S : Finset V}
    (h₀ : MinIVD G M₀) (hi : Indep G S) (hv : VeDom G S) (hc : S.card ≤ M₀.card) :
    MinIVD G S := by
  obtain ⟨M, hM, hMin⟩ := exists_min S hi hv
  have : M = S := eq_of_subset_of_card_le hM (by rw [← hw M₀ M h₀ hMin]; exact hc)
  exact this ▸ hMin

/-- Private-edge criterion, direction used to prove minimality. -/
theorem minIVD_of_private {S : Finset V} (hi : Indep G S) (hv : VeDom G S)
    (hp : ∀ s ∈ S, ∃ u v, G.Adj u v ∧ ∀ t ∈ S, Dom G t u v → t = s) : MinIVD G S := by
  refine ⟨hi, hv, fun T hTS hT => Subset.antisymm hTS fun s hs => ?_⟩
  obtain ⟨u, v, huv, hpriv⟩ := hp s hs
  obtain ⟨t, ht, htd⟩ := hT u v huv
  exact hpriv t (hTS ht) htd ▸ ht

/-- Private-edge criterion, converse direction. -/
theorem MinIVD.private {S : Finset V} (h : MinIVD G S) {s : V} (hs : s ∈ S) :
    ∃ u v, G.Adj u v ∧ ∀ t ∈ S, Dom G t u v → t = s := by
  by_contra hcon
  push_neg at hcon
  have hv : VeDom G (S.erase s) := by
    intro u v huv
    obtain ⟨t, ht, htd, hts⟩ := hcon u v huv
    exact ⟨t, mem_erase.mpr ⟨hts, ht⟩, htd⟩
  have := h.2.2 _ (erase_subset s S) hv
  exact (this ▸ not_mem_erase s S) hs

end WVC
