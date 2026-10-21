import WhiskeredLabelTarget

noncomputable section
set_option autoImplicit false
open Set Function Topology

namespace Poincare4D.WhiskeredWhitney
universe w
open Path.Homotopic

/-- Cancellation in the ACTUAL path-homotopy groupoid, without any ambient
simple connectivity. The two approach equalities will come from source paths. -/
theorem quotient_labels_force_equal {V : Type w} [TopologicalSpace V] {b x y : V}
    (p q : Path.Homotopic.Quotient b x) (p' q' : Path.Homotopic.Quotient b y)
    (l r : Path.Homotopic.Quotient x y)
    (hp : p.trans l = p') (hq : q.trans r = q')
    (he : p.trans q.symm = p'.trans q'.symm) : l = r := by
  have he' := congrArg (fun z : Path.Homotopic.Quotient b b => z.trans q') he
  have hpr : p.trans r = p' := by
    calc
      p.trans r = (p.trans q.symm).trans q' := by
        rw [← hq]
        rw [Quotient.trans_assoc,← Quotient.trans_assoc q.symm q r,
          Quotient.symm_trans,Quotient.refl_trans]
      _ = (p'.trans q'.symm).trans q' := he'
      _ = p' := by simp [Quotient.trans_assoc]
  have hc := congrArg (fun z : Path.Homotopic.Quotient b y => p.symm.trans z)
    (hp.trans hpr.symm)
  simpa only [← Quotient.trans_assoc,Quotient.symm_trans,Quotient.refl_trans] using hc

theorem homotopic_paths_loop_null {V : Type w} [TopologicalSpace V] {x y : V}
    (p q : Path x y) (h : p.Homotopic q) :
    (p.trans q.symm).Homotopic (Path.refl x) :=
  (h.hcomp (Path.Homotopic.refl q.symm)).trans (Path.Homotopic.trans_symm q)

theorem conjugate_null {V : Type w} [TopologicalSpace V] {b x : V}
    (r : Path b x) (p : Path x x) (h : p.Homotopic (Path.refl x)) :
    (conjugateLoop r p).Homotopic (Path.refl b) := by
  have hc := ((Path.Homotopic.refl r).hcomp h).hcomp (Path.Homotopic.refl r.symm)
  exact hc.trans (((Path.Homotopic.trans_refl r).hcomp
    (Path.Homotopic.refl r.symm)).trans (Path.Homotopic.trans_symm r))

/-- Conversely, the nullhomotopy of the literal two-arc loop compares the
two arcs relative to endpoints. Used by the original circle-map adapter. -/
theorem homotopic_of_loop_null {V : Type w} [TopologicalSpace V] {x y : V}
    (p q : Path x y) (h : (p.trans q.symm).Homotopic (Path.refl x)) : p.Homotopic q := by
  have he := congrArg (fun z : Path.Homotopic.Quotient x x =>
    z.trans (Path.Homotopic.Quotient.mk q)) (Path.Homotopic.Quotient.eq.mpr h)
  apply Path.Homotopic.Quotient.eq.mp
  simpa only [Quotient.mk_trans,Quotient.mk_symm,Quotient.mk_refl,
    Quotient.trans_assoc,Quotient.symm_trans,Quotient.trans_refl,Quotient.refl_trans] using he

end Poincare4D.WhiskeredWhitney
