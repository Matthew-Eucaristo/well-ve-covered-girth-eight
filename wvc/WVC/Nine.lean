import WVC.Exch

/-! # Nine-cycles through three centers; three low centers -/

namespace WVC
open Finset Classical

variable {V : Type*} {G : SimpleGraph V} {D : Finset V}

/-- The nine-cycle `d a x e p q f y b d` with `d, e, f` centers. -/
structure Nine (G : SimpleGraph V) (D : Finset V) (d a x e p q f y b : V) : Prop where
  hd : d ∈ D
  he : e ∈ D
  hf : f ∈ D
  da : G.Adj d a
  db : G.Adj d b
  ex : G.Adj e x
  ep : G.Adj e p
  fq : G.Adj f q
  fy : G.Adj f y
  ax : G.Adj a x
  pq : G.Adj p q
  yb : G.Adj b y
  de : d ≠ e
  ef : e ≠ f
  df : d ≠ f
  ab : a ≠ b
  xp : x ≠ p
  qy : q ≠ y

namespace Nine
variable {d a x e p q f y b : V}

theorem rot (N : Nine G D d a x e p q f y b) : Nine G D e p q f y b d a x :=
  ⟨N.he, N.hf, N.hd, N.ep, N.ex, N.fq, N.fy, N.db, N.da, N.pq, N.yb.symm, N.ax.symm,
    N.ef, N.df.symm, N.de.symm, N.xp.symm, N.qy, N.ab.symm⟩

theorem refl (N : Nine G D d a x e p q f y b) : Nine G D d b y f q p e x a :=
  ⟨N.hd, N.hf, N.he, N.db, N.da, N.fy, N.fq, N.ep, N.ex, N.yb, N.pq.symm, N.ax,
    N.df, N.ef.symm, N.de, N.ab.symm, N.qy.symm, N.xp.symm⟩

variable (E : EDS G D) (hg : GirthGE8 G) (N : Nine G D d a x e p q f y b)
include E hg N

theorem nap : ¬ G.Adj a p := fun h =>
  N.xp (E.block_edge hg N.hd N.he N.de N.da N.da N.ex N.ep N.ax h).2

/-- No vertex of `C_f` is adjacent to `a`. -/
theorem naf {t : V} (ht : G.Adj f t) : ¬ G.Adj a t := fun h =>
  N.ab (E.block_edge hg N.hd N.hf N.df N.da N.db ht N.fy h N.yb).1

/-- The only vertex of `C_f` adjacent to `p` is `q`. -/
theorem pf {t : V} (ht : G.Adj f t) (h : G.Adj p t) : t = q :=
  (E.block_edge hg N.he N.hf N.ef N.ep N.ep ht N.fq h N.pq).2

/-- The only vertex of `C_f` adjacent to `b` is `y`. -/
theorem bf {t : V} (ht : G.Adj f t) (h : G.Adj b t) : t = y :=
  (E.block_edge hg N.hd N.hf N.df N.db N.db ht N.fy h N.yb).2

theorem nbx : ¬ G.Adj b x := fun h =>
  N.ab (E.block_edge hg N.hd N.he N.de N.da N.db N.ex N.ex N.ax h).1

theorem na : a ∉ D := E.notin N.hd N.da
theorem nb : b ∉ D := E.notin N.hd N.db
theorem nx : x ∉ D := E.notin N.he N.ex
theorem np : p ∉ D := E.notin N.he N.ep
theorem nq : q ∉ D := E.notin N.hf N.fq
theorem ny : y ∉ D := E.notin N.hf N.fy

end Nine
end WVC
