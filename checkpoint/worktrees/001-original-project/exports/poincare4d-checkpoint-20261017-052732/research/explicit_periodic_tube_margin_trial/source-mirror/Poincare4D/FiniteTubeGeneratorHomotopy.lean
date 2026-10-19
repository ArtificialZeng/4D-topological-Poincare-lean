import Poincare4D.FiniteOutsideArcProjection

/-! The actual projected tube center is freely homotopic inside the actual
core to the specified canonical kink circle in the positive direction.
This is obtained from explicit paths and endpoint-preserving reparametrization. -/
noncomputable section
set_option autoImplicit false
namespace Poincare4D.FiniteKinkTubeGenerators
open Set Metric Topology ContinuousMap unitInterval
open DifferentialGeometry.Topology GlobalSelfPlumbing
open FiniteKinkGeneratorTubes FiniteKinkCore
variable {n:ℕ}

def connectorLoop (sign : Fin n→Bool) (k:Fin n) :
    Path (FiniteKinkCoreGraph.coreImageMap sign (sourceCenter (k,true)))
      (FiniteKinkCoreGraph.coreImageMap sign (sourceCenter (k,true))) where
  toFun t:=FiniteKinkCoreGraph.coreImageMap sign (FiniteKinkCoreCircles.connector k t)
  continuous_toFun:=(FiniteKinkCoreGraph.coreImageMap sign).continuous.comp (FiniteKinkCoreCircles.connector k).continuous
  source':=congrArg (FiniteKinkCoreGraph.coreImageMap sign) (FiniteKinkCoreCircles.connector k).source
  target':=by
    apply Subtype.ext
    change coreDisk sign (FiniteKinkCoreCircles.connector k 1)=_
    rw [(FiniteKinkCoreCircles.connector k).target]
    exact core_centers_eq sign k

def connectorCircle (sign : Fin n→Bool) (k:Fin n) : C(loopCircle,CoreImage sign) :=
  pathToCircle (connectorLoop sign k)

theorem connectorCircle_coe (sign : Fin n→Bool) (k:Fin n) (z : loopCircle) :
    (connectorCircle sign k z:FiniteKinkPlumbing.Space sign)=FiniteKinkCoreCircles.circleMap sign k z := by
  obtain ⟨t,rfl⟩ := unitInterval_to_loopCircle_surjective z
  change (pathToCircle (connectorLoop sign k) ((t:ℝ):loopCircle):FiniteKinkPlumbing.Space sign)=_
  rw [pathToCircle_coe,FiniteKinkCoreCircles.circleMap_interval]
  rfl

def reparamConnector (sign : Fin n→Bool) (k:Fin n) :=
  (connectorLoop sign k).reparam outsideParameter outsideParameter.continuous outsideParameter_zero outsideParameter_one

/-- The complete collapsed center circle is a stationary first half followed
by the actual positive endpoint-preserving source reparametrization. -/
theorem graphCollapse_projected_eq (sign : Fin n→Bool) (k:Fin n) :
    (graphCollapse sign).comp (projectedCoreCircle sign k)=
      pathToCircle ((Path.refl (FiniteKinkCoreGraph.coreImageMap sign (sourceCenter (k,true)))).trans
        (reparamConnector sign k)) := by
  ext z
  obtain ⟨s,rfl⟩ := unitInterval_to_loopCircle_surjective z
  rw [pathToCircle_coe,Path.trans_apply]
  split_ifs with hs
  · let t : I:=⟨2*(s:ℝ),by constructor <;> linarith [s.2.1]⟩
    have ht : (((t:ℝ)/2:ℝ):loopCircle)=((s:ℝ):loopCircle) := by
      apply congrArg (fun a : ℝ=>(a:loopCircle))
      dsimp [t]
      ring
    have h:=graphCollapse_projected_first_half sign k t
    rw [ht] at h
    exact congrArg Subtype.val h
  · let t : I:=⟨2*(s:ℝ)-1,by constructor <;> linarith [s.2.2]⟩
    have ht : (((1+(t:ℝ))/2:ℝ):loopCircle)=((s:ℝ):loopCircle) := by
      apply congrArg (fun a : ℝ=>(a:loopCircle))
      dsimp [t]
      ring
    have h:=graphCollapse_projected_second_half sign k t
    rw [ht] at h
    exact congrArg Subtype.val h

/-- A homotopy in the actual core; orientation is the computed positive
one. There is no degree, generation, or homotopy premise. -/
theorem projectedCoreCircle_homotopic_connectorCircle (sign : Fin n→Bool) (k:Fin n) :
    (projectedCoreCircle sign k).Homotopic (connectorCircle sign k) := by
  have hcollapse : (projectedCoreCircle sign k).Homotopic
      ((graphCollapse sign).comp (projectedCoreCircle sign k)) :=
    ⟨(graphCollapseHomotopy sign).compContinuousMap (projectedCoreCircle sign k)⟩
  rw [graphCollapse_projected_eq] at hcollapse
  have hstationary:=pathToCircle_homotopic (Path.Homotopic.refl_trans (reparamConnector sign k))
  have hparam : (pathToCircle (reparamConnector sign k)).Homotopic
      (connectorCircle sign k) :=
    pathToCircle_homotopic ⟨(Path.Homotopy.reparam (connectorLoop sign k) outsideParameter
      outsideParameter.continuous outsideParameter_zero outsideParameter_one).symm⟩
  exact hcollapse.trans (hstationary.trans hparam)

def coreInclusion (sign : Fin n→Bool) : C(CoreImage sign,FiniteKinkPlumbing.Space sign) :=
  ⟨Subtype.val,continuous_subtype_val⟩

/-- The original actual tube center and its actual whole-space core
projection are joined by the proved whole-space homotopy itself. -/
def centerCoreHomotopy (sign : Fin n→Bool) (k:Fin n) :
    (coreCircle sign k).Homotopy ((coreInclusion sign).comp (projectedCoreCircle sign k)) where
  toFun p:=FiniteKinkRetraction.homotopyFun sign (p.1,coreCircle sign k p.2)
  continuous_toFun:=(FiniteKinkRetraction.continuous_homotopyFun sign).comp
    (continuous_fst.prodMk ((coreCircle sign k).continuous.comp continuous_snd))
  map_zero_left:=fun _=>FiniteKinkRetraction.homotopyFun_zero sign _
  map_one_left:=fun _=>rfl

/-- Final whole-space free homotopy to the specified increasing-real-axis
kink circle, for arbitrary finite families of independent plumbing signs. -/
theorem centerCircle_homotopic_canonicalCircle (sign : Fin n→Bool) (k:Fin n) :
    (coreCircle sign k).Homotopic (FiniteKinkCoreCircles.circleMap sign k) := by
  have h:=((ContinuousMap.Homotopic.refl (coreInclusion sign)).comp
    (projectedCoreCircle_homotopic_connectorCircle sign k))
  have he : (coreInclusion sign).comp (connectorCircle sign k)=FiniteKinkCoreCircles.circleMap sign k := by
    ext z
    exact connectorCircle_coe sign k z
  rw [he] at h
  have hcore : (coreCircle sign k).Homotopic
      ((coreInclusion sign).comp (projectedCoreCircle sign k)) := ⟨centerCoreHomotopy sign k⟩
  exact hcore.trans h

end Poincare4D.FiniteKinkTubeGenerators
