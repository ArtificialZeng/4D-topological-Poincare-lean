import TrackedWhiskerLiteral
import SimplyConnectedSourceComparison
import DifferentialGeometry.Topology.Homotopy.SquareBoundary

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Topology
open scoped unitInterval

namespace Poincare4D.ActualOriginalResidualGroupLabels
open WhiskeredWhitney
open DifferentialGeometry.Topology (square_boundary_homotopic)
universe u v w

private theorem cast_refl_trans_homotopic {V : Type w} [TopologicalSpace V]
    {x y base : V} (h : x=base) (p : Path x y) :
    (((Path.refl base).cast rfl h).trans p).Homotopic (p.cast h.symm rfl) := by
  subst base
  simpa only [Path.cast_rfl_rfl] using Path.Homotopic.refl_trans p

private theorem common_track_cancels {V : Type w} [TopologicalSpace V]
    {base x y : V} (L Q : Path base x) (R : Path x y) :
    ((L.trans R).trans (Q.trans R).symm).Homotopic (L.trans Q.symm) := by
  rw [Path.trans_symm]
  have hCancel : (R.trans (R.symm.trans Q.symm)).Homotopic Q.symm :=
    (Path.Homotopic.trans_assoc R R.symm Q.symm).symm.trans
      (((Path.Homotopic.trans_symm R).hcomp (Path.Homotopic.refl Q.symm)).trans
        (Path.Homotopic.refl_trans Q.symm))
  exact (Path.Homotopic.trans_assoc L R (R.symm.trans Q.symm)).trans
    ((Path.Homotopic.refl L).hcomp hCancel)

/-- Two actual squares compare the endpoint approaches along the physical
track. Source simple connectivity then makes the conclusion independent of
the caller's endpoint approaches. -/
theorem actual_tracked_whisker : trackedWhiskerTarget.{u,v,w} := by
  intro X Y V _ _ _ _ _ F g xBase yBase hBase a b hHit p0 p1 q0 q1
  let f0 := trackedWhiskerSlice F 0
  let f1 := trackedWhiskerSlice F 1
  let base := g yBase
  let z0 := f0 (a 0)
  let z1 := f1 (a 1)
  let A : Path (a 0) (a 1) := ⟨a,rfl,rfl⟩
  let B : Path (b 0) (b 1) := ⟨b,rfl,rfl⟩
  let A1 : Path (f1 (a 0)) z1 := A.map f1.continuous
  let R : Path z0 z1 := (B.map g.continuous).cast (hHit 0) (hHit 1)
  let D : Path z0 (f1 (a 0)) :=
    { toFun := fun s => F (s,a 0)
      continuous_toFun := F.continuous.comp (continuous_id.prodMk continuous_const)
      source' := rfl
      target' := rfl }
  let L0 : Path base z0 := (p0.map f0.continuous).cast (hBase 0).symm rfl
  let L1fixed : Path base (f1 (a 0)) := (p0.map f1.continuous).cast (hBase 1).symm rfl
  let L1 : Path base z1 := ((p0.trans A).map f1.continuous).cast (hBase 1).symm rfl
  let Q0 : Path base z0 := (q0.map g.continuous).cast rfl (hHit 0)
  let Q1 : Path base z1 := ((q0.trans B).map g.continuous).cast rfl (hHit 1)

  let H0 : C(I × I,V) :=
    ⟨fun z => F (z.1,p0 z.2),
      F.continuous.comp (continuous_fst.prodMk (p0.continuous.comp continuous_snd))⟩
  have hFixed : (L0.trans D).Homotopic L1fixed := by
    have hSquare := square_boundary_homotopic L0 L1fixed (Path.refl base) D H0
      (fun _ => rfl) (fun _ => rfl)
      (fun t => by
        change F (t,p0 0)=g yBase
        rw [p0.source]
        exact hBase t)
      (fun t => by
        change F (t,p0 1)=F (t,a 0)
        rw [p0.target])
    exact hSquare.trans (Path.Homotopic.refl_trans L1fixed)

  let mulI : I × I → I := fun z =>
    ⟨(z.1:ℝ)*(z.2:ℝ),unitInterval.mul_mem z.1.property z.2.property⟩
  have hMulCont : Continuous mulI :=
    ((continuous_subtype_val.comp continuous_fst).mul
      (continuous_subtype_val.comp continuous_snd)).subtype_mk
        (fun z => unitInterval.mul_mem z.1.property z.2.property)
  have hm0 (t : I) : mulI (0,t)=0 := Subtype.ext (by simp [mulI])
  have hm1 (t : I) : mulI (1,t)=t := Subtype.ext (by simp [mulI])
  have hmRight0 (s : I) : mulI (s,0)=0 := Subtype.ext (by simp [mulI])
  have hmRight1 (s : I) : mulI (s,1)=s := Subtype.ext (by simp [mulI])
  let H1 : C(I × I,V) :=
    ⟨fun z => F (z.2,a (mulI z)),
      F.continuous.comp (continuous_snd.prodMk (a.continuous.comp hMulCont))⟩
  have hTrack : (D.trans A1).Homotopic R := by
    have hSquare := square_boundary_homotopic D R (Path.refl z0) A1 H1
      (fun t => by
        change F (t,a (mulI (0,t)))=F (t,a 0)
        rw [hm0 t])
      (fun t => by
        change F (t,a (mulI (1,t)))=g (b t)
        rw [hm1 t]
        exact hHit t)
      (fun s => by
        change F (0,a (mulI (s,0)))=F (0,a 0)
        rw [hmRight0 s])
      (fun s => by
        change F (1,a (mulI (s,1)))=F (1,a s)
        rw [hmRight1 s])
    exact hSquare.trans (Path.Homotopic.refl_trans R)

  have hLConcat : L1fixed.trans A1=L1 := by
    change ((p0.map f1.continuous).cast (hBase 1).symm rfl).trans (A.map f1.continuous) =
      ((p0.trans A).map f1.continuous).cast (hBase 1).symm rfl
    rw [Path.map_trans,Path.cast_trans _ _ (hBase 1).symm rfl rfl,Path.cast_rfl_rfl]
  have hQConcat : Q0.trans R=Q1 := by
    change ((q0.map g.continuous).cast rfl (hHit 0)).trans
      ((B.map g.continuous).cast (hHit 0) (hHit 1)) =
      ((q0.trans B).map g.continuous).cast rfl (hHit 1)
    rw [Path.map_trans,Path.cast_trans _ _ rfl (hHit 0) (hHit 1)]
  have hLTrack : (L0.trans R).Homotopic L1 := by
    rw [←hLConcat]
    exact ((Path.Homotopic.refl L0).hcomp hTrack.symm).trans
      ((Path.Homotopic.trans_assoc L0 D A1).symm.trans
        (hFixed.hcomp (Path.Homotopic.refl A1)))
  have hLoops : (L0.trans Q0.symm).Homotopic (L1.trans Q1.symm) := by
    rw [←hQConcat]
    exact (common_track_cancels L0 Q0 R).symm.trans
      (hLTrack.hcomp (Path.Homotopic.refl (Q0.trans R).symm))

  let W0 := retainedUnitWhiskers f0 g xBase yBase (hBase 0)
  let W1 := retainedUnitWhiskers f1 g xBase yBase (hBase 1)
  have hL0 : (leftApproach W0 p0).Homotopic L0 :=
    cast_refl_trans_homotopic (hBase 0) (p0.map f0.continuous)
  have hQ0 : (rightApproach W0 (hHit 0) q0).Homotopic Q0 :=
    (Path.Homotopic.refl_trans (q0.map g.continuous)).pathCast rfl (hHit 0)
  have hL1 : (leftApproach W1 (p0.trans A)).Homotopic L1 :=
    cast_refl_trans_homotopic (hBase 1) ((p0.trans A).map f1.continuous)
  have hQ1 : (rightApproach W1 (hHit 1) (q0.trans B)).Homotopic Q1 :=
    (Path.Homotopic.refl_trans ((q0.trans B).map g.continuous)).pathCast rfl (hHit 1)
  have hRepresentative : whiskeredIntersectionLabel W0 (hHit 0) p0 q0 =
      whiskeredIntersectionLabel W1 (hHit 1) (p0.trans A) (q0.trans B) := by
    unfold whiskeredIntersectionLabel
    exact congrArg FundamentalGroup.fromPath (Path.Homotopic.Quotient.eq.mpr
      ((hL0.hcomp hQ0.symm₂).trans (hLoops.trans (hL1.hcomp hQ1.symm₂).symm)))
  exact hRepresentative.trans (whiskered_label_source_choice W1 (hHit 1)
    (p0.trans A) p1 (q0.trans B) q1)

theorem actual_tracked_whisker_literal :
∀ (X : Type u) (Y : Type v) (V : Type w)
    [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace V]
    [SimplyConnectedSpace X] [SimplyConnectedSpace Y]
    (F : C(unitInterval × X,V)) (g : C(Y,V)) (xBase : X) (yBase : Y)
    (hBase : ∀ t : unitInterval, F (t,xBase)=g yBase)
    (a : C(unitInterval,X)) (b : C(unitInterval,Y))
    (hHit : ∀ t : unitInterval, F (t,a t)=g (b t))
    (p0 : Path xBase (a 0)) (p1 : Path xBase (a 1))
    (q0 : Path yBase (b 0)) (q1 : Path yBase (b 1)),
    let W0 := retainedUnitWhiskers (trackedWhiskerSlice F 0) g xBase yBase (hBase 0)
    let W1 := retainedUnitWhiskers (trackedWhiskerSlice F 1) g xBase yBase (hBase 1)
    whiskeredIntersectionLabel W0 (hHit 0) p0 q0 =
      whiskeredIntersectionLabel W1 (hHit 1) p1 q1 :=
  trackedWhiskerTarget_iff_literal.mp actual_tracked_whisker

#print axioms actual_tracked_whisker
#print axioms actual_tracked_whisker_literal
end Poincare4D.ActualOriginalResidualGroupLabels
