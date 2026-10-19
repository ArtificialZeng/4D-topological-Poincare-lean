import Poincare4D.PinchedIntervalCircleSides
import DifferentialGeometry.Topology.Homotopy.FreeLoopNullhomotopy

/-! Nullity for the actual two-pair interval quotient, proved by contracting
its two circle paths with fixed endpoints while keeping its bridge fixed. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace Poincare4D.PinchedIntervalNullity
open Set Topology ContinuousMap Function unitInterval
open DifferentialGeometry.Topology TwoKinkCoreGraph TwoKinkFundamentalGroup

variable {Y : Type*} [TopologicalSpace Y]

private def loopParameter (k : Bool) (s : AxisInterval) : I :=
  ⟨sideEndpoint k s-circleOffset k,coordinate_parameter_mem k s⟩

private theorem continuous_loopParameter (k : Bool) : Continuous (loopParameter k) :=
  (((continuous_sideEndpoint k).comp continuous_subtype_val).sub continuous_const).subtype_mk _

private theorem loopParameter_parameterPoint (k : Bool) (t : I) :
    loopParameter k (parameterPoint k t)=t := by
  apply Subtype.ext
  have h:=congrArg (fun s : AxisInterval=>(s:ℝ)) (endpointPoint_parameterPoint k t)
  change sideEndpoint k (circleOffset k+(t:ℝ))=circleOffset k+(t:ℝ) at h
  change sideEndpoint k (circleOffset k+(t:ℝ))-circleOffset k=(t:ℝ)
  rw [h]
  ring

private theorem parameterPoint_loopParameter_left (s : AxisInterval) (hs : (s:ℝ)≤ -(1/2)) :
    parameterPoint false (loopParameter false s)=s := by
  apply Subtype.ext
  change circleOffset false+(min (-(1/2)) (s:ℝ)-circleOffset false)=(s:ℝ)
  rw [min_eq_right hs]
  ring

private theorem parameterPoint_loopParameter_right (s : AxisInterval) (hs : (1/2:ℝ)≤s) :
    parameterPoint true (loopParameter true s)=s := by
  apply Subtype.ext
  change circleOffset true+(max (1/2) (s:ℝ)-circleOffset true)=(s:ℝ)
  rw [max_eq_right hs]
  ring

private theorem loopParameter_centers (k b : Bool) :
    loopParameter k (centerParameter (k,b))=if b then 1 else 0 := by
  cases b
  · rw [←parameterPoint_zero]
    exact loopParameter_parameterPoint k 0
  · rw [←parameterPoint_one]
    exact loopParameter_parameterPoint k 1

private def loopContraction (f : C(PinchedInterval,Y))
    (hnull : ∀ k : Bool,(f.comp (pinchedCircle k)).Nullhomotopic) (k : Bool) :
    ((circlePath k).map f.continuous).Homotopy
      (Path.refl (f (quotientMap (centerParameter (k,false))))) := by
  apply Classical.choice
  apply (pathToCircle_nullhomotopic_iff _).mp
  rw [pathToCircle_natural]
  exact hnull k

private def rawMotion (f : C(PinchedInterval,Y))
    (hnull : ∀ k : Bool,(f.comp (pinchedCircle k)).Nullhomotopic)
    (p : I×AxisInterval) : Y :=
  if (p.2:ℝ)≤ -(1/2) then loopContraction f hnull false (p.1,loopParameter false p.2)
  else if (1/2:ℝ)≤p.2 then loopContraction f hnull true (p.1,loopParameter true p.2)
  else f (quotientMap p.2)

private theorem rawMotion_centers (f : C(PinchedInterval,Y))
    (hnull : ∀ k : Bool,(f.comp (pinchedCircle k)).Nullhomotopic) (t : I) (k b : Bool) :
    rawMotion f hnull (t,centerParameter (k,b))=f (quotientMap (centerParameter (k,false))) := by
  have hv:=centerParameter_value (k,b)
  cases k <;> cases b <;>
    simp only [rawMotion, hv, TwoKinkPorts.center, Complex.ofReal_re] <;> norm_num only at *
  all_goals simp only [loopParameter_centers, Bool.false_eq_true, ite_false, ite_true,
    Path.Homotopy.source, Path.Homotopy.target]
  all_goals norm_num

private theorem continuous_rawMotion (f : C(PinchedInterval,Y))
    (hnull : ∀ k : Bool,(f.comp (pinchedCircle k)).Nullhomotopic) :
    Continuous (rawMotion f hnull) := by
  have hc (k : Bool) : Continuous (fun p : I×AxisInterval=>
      loopContraction f hnull k (p.1,loopParameter k p.2)) :=
    (loopContraction f hnull k).continuous.comp
      (continuous_fst.prodMk ((continuous_loopParameter k).comp continuous_snd))
  have hm : Continuous (fun p : I×AxisInterval=>f (quotientMap p.2)) :=
    f.continuous.comp (quotientMap.continuous.comp continuous_snd)
  have hr : Continuous (fun p : I×AxisInterval=>if (1/2:ℝ)≤p.2 then
      loopContraction f hnull true (p.1,loopParameter true p.2) else f (quotientMap p.2)) := by
    apply Continuous.if_le (hc true) hm continuous_const (continuous_subtype_val.comp continuous_snd)
    intro p hp
    have hs : p.2=centerParameter (true,false) := by
      apply Subtype.ext
      rw [centerParameter_value]
      norm_num [TwoKinkPorts.center]
      exact hp.symm
    rw [hs,loopParameter_centers]
    exact Path.Homotopy.source _ _
  apply Continuous.if_le (hc false) hr (continuous_subtype_val.comp continuous_snd) continuous_const
  intro p hp
  have hs : p.2=centerParameter (false,true) := by
    apply Subtype.ext
    rw [centerParameter_value]
    norm_num [TwoKinkPorts.center]
    exact hp
  rw [hs,loopParameter_centers]
  simp only [ite_true,Path.Homotopy.target]
  have hq : quotientMap (centerParameter (false,false))=quotientMap (centerParameter (false,true)) :=
    Quotient.sound (Or.inr ⟨false,false,rfl,rfl⟩)
  have hv:=centerParameter_value (false,true)
  simp only [hv,TwoKinkPorts.center]
  norm_num
  exact congrArg f hq

private theorem rawMotion_rel (f : C(PinchedInterval,Y))
    (hnull : ∀ k : Bool,(f.comp (pinchedCircle k)).Nullhomotopic) (t : I)
    {s u : AxisInterval} (h : intervalRelation s u) : rawMotion f hnull (t,s)=rawMotion f hnull (t,u) := by
  rcases h with rfl|⟨k,b,rfl,rfl⟩
  · rfl
  · rw [rawMotion_centers,rawMotion_centers]

private def motion (f : C(PinchedInterval,Y))
    (hnull : ∀ k : Bool,(f.comp (pinchedCircle k)).Nullhomotopic) (p : I×PinchedInterval) : Y :=
  Quotient.lift (fun s=>rawMotion f hnull (p.1,s))
    (fun _ _ h=>rawMotion_rel f hnull p.1 h) p.2

private theorem continuous_motion (f : C(PinchedInterval,Y))
    (hnull : ∀ k : Bool,(f.comp (pinchedCircle k)).Nullhomotopic) : Continuous (motion f hnull) :=
  isQuotientMap_quotient_mk'.continuous_lift_prod_right (continuous_rawMotion f hnull)

private theorem motion_zero (f : C(PinchedInterval,Y))
    (hnull : ∀ k : Bool,(f.comp (pinchedCircle k)).Nullhomotopic) (q : PinchedInterval) :
    motion f hnull (0,q)=f q := by
  induction q using Quotient.inductionOn with
  | _ s=>
    change rawMotion f hnull (0,s)=f (quotientMap s)
    unfold rawMotion
    split_ifs with hs hs
    · rw [(loopContraction f hnull false).apply_zero]
      change f (quotientMap (parameterPoint false (loopParameter false s)))=_
      rw [parameterPoint_loopParameter_left s hs]
    · rw [(loopContraction f hnull true).apply_zero]
      change f (quotientMap (parameterPoint true (loopParameter true s)))=_
      rw [parameterPoint_loopParameter_right s hs]
    · rfl

private abbrev ClosedBridge := Icc (-(1/2):ℝ) (1/2)

private def bridgePointClosed (s : ClosedBridge) : AxisInterval :=
  ⟨s,by constructor <;> linarith [s.2.1,s.2.2]⟩

private theorem bridgeClamp_mem (s : ℝ) : bridgeClamp s∈ClosedBridge :=
  ⟨le_max_left _ _,max_le (by norm_num) (min_le_left _ _)⟩

private theorem bridgeCoordinate_mem (q : PinchedInterval) : bridgeCoordinate q∈ClosedBridge := by
  induction q using Quotient.inductionOn with
  | _ s=> exact bridgeClamp_mem s

private def bridgeRetraction : C(PinchedInterval,ClosedBridge) :=
  ⟨fun q=>⟨bridgeCoordinate q,bridgeCoordinate_mem q⟩,
   bridgeCoordinate.continuous.subtype_mk _⟩

private theorem bridgeRetraction_mk (s : AxisInterval) :
    bridgeRetraction (quotientMap s)=⟨bridgeClamp s,bridgeClamp_mem s⟩ := rfl

private def bridgeMap (f : C(PinchedInterval,Y)) : C(ClosedBridge,Y) :=
  f.comp (quotientMap.comp ⟨bridgePointClosed,continuous_subtype_val.subtype_mk _⟩)

private theorem motion_one (f : C(PinchedInterval,Y))
    (hnull : ∀ k : Bool,(f.comp (pinchedCircle k)).Nullhomotopic) (q : PinchedInterval) :
    motion f hnull (1,q)=bridgeMap f (bridgeRetraction q) := by
  induction q using Quotient.inductionOn with
  | _ s=>
    change rawMotion f hnull (1,s)=bridgeMap f (bridgeRetraction (quotientMap s))
    rw [bridgeRetraction_mk]
    change rawMotion f hnull (1,s)=f (quotientMap (bridgePointClosed ⟨bridgeClamp s,bridgeClamp_mem s⟩))
    unfold rawMotion
    split_ifs with hleft hright
    · rw [(loopContraction f hnull false).apply_one]
      change f (quotientMap (centerParameter (false,false)))=_
      have he : bridgePointClosed ⟨bridgeClamp (s:ℝ),bridgeClamp_mem s⟩=centerParameter (false,true) := by
        apply Subtype.ext
        change bridgeClamp (s:ℝ)=(centerParameter (false,true):ℝ)
        rw [centerParameter_value]
        simp only [bridgeClamp,min_eq_right (by linarith : (s:ℝ)≤1/2),max_eq_left hleft]
        norm_num [TwoKinkPorts.center]
      rw [he]
      exact congrArg f (Quotient.sound (Or.inr ⟨false,false,rfl,rfl⟩))
    · rw [(loopContraction f hnull true).apply_one]
      change f (quotientMap (centerParameter (true,false)))=_
      congr 2
      apply Subtype.ext
      change (centerParameter (true,false):ℝ)=bridgeClamp (s:ℝ)
      rw [centerParameter_value]
      simp only [bridgeClamp,min_eq_left hright,max_eq_right (by norm_num : -(1/2:ℝ)≤1/2)]
      norm_num [TwoKinkPorts.center]
    · congr 2
      apply Subtype.ext
      change (s:ℝ)=bridgeClamp (s:ℝ)
      exact (bridgeClamp_of_mem ⟨le_of_lt (lt_of_not_ge hleft),le_of_lt (lt_of_not_ge hright)⟩).symm

/-- Both actual circle maps suffice because the remaining bridge is contractible.
The proof constructs the whole quotient homotopy, not just its fundamental-group map. -/
theorem nullhomotopic_of_two_circle_nullhomotopic (f : C(PinchedInterval,Y))
    (hnull : ∀ k : Bool,(f.comp (pinchedCircle k)).Nullhomotopic) : f.Nullhomotopic := by
  let H : f.Homotopy ((bridgeMap f).comp bridgeRetraction) :=
    ⟨⟨motion f hnull,continuous_motion f hnull⟩,motion_zero f hnull,motion_one f hnull⟩
  let : ContractibleSpace ClosedBridge :=
    (convex_Icc (𝕜:=ℝ) (-(1/2):ℝ) (1/2)).contractibleSpace ⟨0,by norm_num,by norm_num⟩
  obtain ⟨y,hy⟩:=((id_nullhomotopic ClosedBridge).comp_right (bridgeMap f)).comp_left bridgeRetraction
  exact ⟨y,(show f.Homotopic ((bridgeMap f).comp bridgeRetraction) from ⟨H⟩).trans hy⟩
end Poincare4D.PinchedIntervalNullity
