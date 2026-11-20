import R3CB4Moves

noncomputable section
set_option autoImplicit false
open scoped ContinuousMap
namespace Poincare4D.Row34R3
open FiniteBranchingPlumbingTower (LevelTree)
open Thm51Rows34.R2 (BasedSurface intersectionLabel intersectionSign)

private theorem cancel_right {X : Type*} [TopologicalSpace X] {o x y : X}
    (p : Path o x) (q : Path y x) :
    ((p.trans q.symm).trans q).Homotopic p :=
  (Path.Homotopic.trans_assoc p q.symm q).trans
    (((Path.Homotopic.refl p).hcomp (Path.Homotopic.symm_trans q)).trans (Path.Homotopic.trans_refl p))

private theorem cancel_left {X : Type*} [TopologicalSpace X] {o x y : X}
    (p : Path o x) (q : Path x y) :
    (p.symm.trans (p.trans q)).Homotopic q :=
  (Path.Homotopic.trans_assoc p.symm p q).symm.trans
    (((Path.Homotopic.symm_trans p).hcomp (Path.Homotopic.refl q)).trans
      (Path.Homotopic.refl_trans q))

private theorem joins_homotopic_of_loop_homotopic {X : Type*} [TopologicalSpace X]
    {o x y : X} (p q : Path o x) (r s : Path o y)
    (h : (p.trans q.symm).Homotopic (r.trans s.symm)) :
    (p.symm.trans r).Homotopic (q.symm.trans s) := by
  have hright : r.Homotopic (p.trans (q.symm.trans s)) :=
    (cancel_right r s).symm.trans
      ((h.symm.hcomp (Path.Homotopic.refl s)).trans (Path.Homotopic.trans_assoc p q.symm s))
  exact ((Path.Homotopic.refl p.symm).hcomp hright).trans (cancel_left p (q.symm.trans s))

private theorem strip_whisker {X : Type*} [TopologicalSpace X] {o z x y : X}
    (w : Path o z) (p : Path z x) (q : Path z y) :
    ((w.trans p).symm.trans (w.trans q)).Homotopic (p.symm.trans q) := by
  rw [Path.trans_symm]
  exact (Path.Homotopic.trans_assoc p.symm w.symm (w.trans q)).trans
    ((Path.Homotopic.refl p.symm).hcomp (cancel_left w q))

private theorem cast_join {X : Type*} [TopologicalSpace X] {o x y x' y' : X}
    (p : Path o x) (q : Path o y) (hx : x' = x) (hy : y' = y) :
    ((p.cast rfl hx).symm.trans (q.cast rfl hy)) = (p.symm.trans q).cast hx hy := by
  subst x'
  subst y'
  rfl

private theorem cast_homotopic {X : Type*} [TopologicalSpace X] {x y x' y' : X} {p q : Path x y}
    (h : p.Homotopic q) (hx : x' = x) (hy : y' = y) :
    (p.cast hx hy).Homotopic (q.cast hx hy) := by
  subst x'
  subst y'
  exact h

/-- The actual join runs along the original source surface. Its parametrized
access paths are the ones fixed before either intersection label is read. -/
def sourceJoin {X A : Type*} [TopologicalSpace X] [TopologicalSpace A] {o : X} {f : C(A,X)}
    (W : BasedSurface f o) (a a' : A) : Path (f a) (f a') :=
  ((W.access a).symm.trans (W.access a')).map f.continuous

private theorem sourceJoin_homotopic {X A : Type*} [TopologicalSpace X] [TopologicalSpace A]
    {o : X} {f : C(A,X)} (W : BasedSurface f o) (a a' : A) :
    ((W.toPoint a).symm.trans (W.toPoint a')).Homotopic (sourceJoin W a a') := by
  unfold BasedSurface.toPoint sourceJoin
  rw [Path.map_trans, ← Path.map_symm]
  exact strip_whisker W.whisker _ _

/-- The based Whitney loop on the two sheets. It may retrace portions of
the source arcs. A later geometric leaf must select embedded arcs and an
immersed disk with controlled collar. -/
def basedWhitneyLoop {X A B : Type*} [TopologicalSpace X] [TopologicalSpace A]
    [TopologicalSpace B] {o : X} {f : C(A,X)} {g : C(B,X)}
    (W : BasedSurface f o) (V : BasedSurface g o) (a a' : A) (b b' : B)
    (h : f a = g b) (h' : f a' = g b') : Path (f a) (f a) :=
  (sourceJoin W a a').trans ((sourceJoin V b b').cast h h').symm

/-- Matching group labels give a null homotopy of the literal loop formed
from the two surface joins, with both whiskers cancelled. -/
theorem basedWhitneyLoop_null {X A B : Type*} [TopologicalSpace X] [TopologicalSpace A]
    [TopologicalSpace B] {o : X} {f : C(A,X)} {g : C(B,X)}
    (W : BasedSurface f o) (V : BasedSurface g o) (a a' : A) (b b' : B)
    (h : f a = g b) (h' : f a' = g b')
    (hl : intersectionLabel W V a b h = intersectionLabel W V a' b' h') :
    (basedWhitneyLoop W V a a' b b' h h').Homotopic (Path.refl (f a)) := by
  let p := W.toPoint a
  let q := (V.toPoint b).cast rfl h
  let r := W.toPoint a'
  let s := (V.toPoint b').cast rfl h'
  have hh : (p.trans q.symm).Homotopic (r.trans s.symm) := by
    apply Path.Homotopic.Quotient.eq.mp
    exact congrArg FundamentalGroup.toPath hl
  have hj := joins_homotopic_of_loop_homotopic p q r s hh
  have hv : (q.symm.trans s).Homotopic ((sourceJoin V b b').cast h h') := by
    dsimp only [q,s]
    rw [cast_join]
    exact cast_homotopic (sourceJoin_homotopic V b b') h h'
  let γ := (sourceJoin V b b').cast h h'
  have hjoin : (sourceJoin W a a').Homotopic γ :=
    (sourceJoin_homotopic W a a').symm.trans (hj.trans hv)
  exact (hjoin.hcomp (Path.Homotopic.refl γ.symm)).trans (Path.Homotopic.trans_symm γ)

end Poincare4D.Row34R3
