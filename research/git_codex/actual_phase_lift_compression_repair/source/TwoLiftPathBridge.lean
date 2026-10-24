import TwoLiftWhitneyLoopTarget

noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualPhaseLiftCompression
open Set Metric Function Topology

/-- A simply connected lift domain controls two paths whose endpoint bridges
have null images. The two image paths may have different literal endpoints,
but every cast is induced by a supplied equality of actual image points. -/
theorem paired_lift_paths_homotopic
    {Z X : Type} [TopologicalSpace Z] [TopologicalSpace X] [SimplyConnectedSpace Z]
    (F : C(Z,X)) {a0 a1 b0 b1 : Z}
    (p : Path a0 a1) (q : Path b0 b1) (c0 : Path a0 b0) (c1 : Path a1 b1)
    (h0 : F a0=F b0) (h1 : F a1=F b1)
    (hc0 : Path.Homotopic ((c0.map F.continuous).cast rfl h0) (Path.refl (F a0)))
    (hc1 : Path.Homotopic ((c1.map F.continuous).cast rfl h1) (Path.refl (F a1))) :
    Path.Homotopic (p.map F.continuous) ((q.map F.continuous).cast h0 h1) := by
  have h := ((SimplyConnectedSpace.paths_homotopic (c0.trans q) (p.trans c1)).map F).pathCast rfl h1
  simp only [Path.map_trans] at h
  change Path.Homotopic
    (((c0.map F.continuous).cast rfl h0).trans ((q.map F.continuous).cast h0 h1))
    ((p.map F.continuous).trans ((c1.map F.continuous).cast rfl h1)) at h
  have hl := (hc0.hcomp (Path.Homotopic.refl ((q.map F.continuous).cast h0 h1))).trans (Path.Homotopic.refl_trans _)
  have hr := ((Path.Homotopic.refl (p.map F.continuous)).hcomp hc1).trans (Path.Homotopic.trans_refl _)
  exact (hl.symm.trans (h.trans hr)).symm

/-- The actual two-sheet loop is null after the two lift bridges are killed. -/
theorem paired_lift_loop_null
    {Z X : Type} [TopologicalSpace Z] [TopologicalSpace X] [SimplyConnectedSpace Z]
    (F : C(Z,X)) {a0 a1 b0 b1 : Z}
    (p : Path a0 a1) (q : Path b0 b1) (c0 : Path a0 b0) (c1 : Path a1 b1)
    (h0 : F a0=F b0) (h1 : F a1=F b1)
    (hc0 : Path.Homotopic ((c0.map F.continuous).cast rfl h0) (Path.refl (F a0)))
    (hc1 : Path.Homotopic ((c1.map F.continuous).cast rfl h1) (Path.refl (F a1))) :
    Path.Homotopic ((p.map F.continuous).trans (((q.map F.continuous).cast h0 h1).symm))
      (Path.refl (F a0)) := by
  exact ((paired_lift_paths_homotopic F p q c0 c1 h0 h1 hc0 hc1).hcomp
    (Path.Homotopic.refl _)).trans (Path.Homotopic.trans_symm _)
end Poincare4D.ActualPhaseLiftCompression
