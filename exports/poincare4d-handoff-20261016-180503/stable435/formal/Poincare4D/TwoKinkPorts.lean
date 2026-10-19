import Poincare4D.GlobalSelfPlumbing

/-! Four distinct actual solid ports inside one outer disk. These are the
geometric entry data for two local plumbings, rather than parallel copies
of one already existing generator tube. No manifold or core is assumed. -/
noncomputable section
set_option autoImplicit false
namespace Poincare4D.TwoKinkPorts
open Set Metric Topology Function GlobalSelfPlumbing

abbrev Label := Bool×Bool

def center (a : Label) : Plane :=
  (((if a.1 then 1 else -1)+(if a.2 then 1/2 else -1/2):ℝ):Plane)

theorem norm_center_le (a : Label) : ‖center a‖≤3/2 := by
  rcases a with ⟨a,b⟩
  cases a <;> cases b <;> norm_num [center,Complex.norm_real]

theorem center_separation (a b : Label) (hab : a≠b) : 1≤dist (center a) (center b) := by
  rcases a with ⟨a,a'⟩
  rcases b with ⟨b,b'⟩
  cases a <;> cases a' <;> cases b <;> cases b'
  all_goals first
    | exact (hab rfl).elim
    | norm_num [center,dist_eq_norm,←Complex.ofReal_sub,Complex.norm_real]

def outsideBase : Set Plane := closedBall 0 3 \ ⋃a : Label,ball (center a) portRadius
abbrev Base := outsideBase
abbrev Outside := Base×closedBall (0:Plane) normalRadius
abbrev Trace := Σ _ : Label,Torus

theorem isCompact_outsideBase : IsCompact outsideBase :=
  (isCompact_closedBall (0:Plane) 3).inter_right (isOpen_iUnion (fun _=>isOpen_ball)).isClosed_compl

instance instCompactSpaceBase : CompactSpace Base := isCompact_iff_compactSpace.mp isCompact_outsideBase

/-- Any point at base norm at least two misses all four inner holes. -/
theorem outer_band_mem_base {z : Plane} (hz : ‖z‖≤3) (hz₂ : 2≤‖z‖) : z∈outsideBase := by
  refine ⟨mem_closedBall_zero_iff.mpr hz,?_⟩
  intro h
  obtain ⟨a,ha⟩ := mem_iUnion.mp h
  have ht := dist_triangle z (center a) 0
  rw [dist_zero_right,dist_zero_right] at ht
  have hn := norm_center_le a
  have hdist := mem_ball.mp ha
  norm_num [portRadius] at hdist
  linarith

theorem port_base_norm_le (a : Label) (z : sphere (0:Plane) portRadius) :
    ‖center a+(z:Plane)‖≤7/4 := by
  have ht := norm_add_le (center a) (z:Plane)
  have hn := norm_center_le a
  rw [mem_sphere_zero_iff_norm.mp z.2] at ht
  norm_num [portRadius] at ht
  linarith

theorem port_base_dist_ge (a b : Label) (z : sphere (0:Plane) portRadius) :
    portRadius≤dist (center a+(z:Plane)) (center b) := by
  by_cases hab : a=b
  · subst b
    rw [dist_eq_norm,add_sub_cancel_left,mem_sphere_zero_iff_norm.mp z.2]
  · have ht := dist_triangle (center a) (center a+(z:Plane)) (center b)
    have hz : dist (center a) (center a+(z:Plane))=portRadius := by
      rw [dist_comm,dist_eq_norm,add_sub_cancel_left,mem_sphere_zero_iff_norm.mp z.2]
    rw [hz] at ht
    have hd := center_separation a b hab
    norm_num [portRadius] at ht ⊢
    linarith

def outsidePort (q : Trace) : Outside :=
  (⟨center q.1+(q.2.1:Plane),by
    refine ⟨mem_closedBall_zero_iff.mpr ((port_base_norm_le q.1 q.2.1).trans (by norm_num)),?_⟩
    intro h
    obtain ⟨b,hb⟩ := mem_iUnion.mp h
    exact (not_lt_of_ge (port_base_dist_ge q.1 b q.2.1)) (mem_ball.mp hb)⟩,q.2.2)

theorem continuous_outsidePort : Continuous outsidePort := by
  apply continuous_sigma
  intro a
  have hb : Continuous (fun x : Torus=>center a+(x.1:Plane)) :=
    continuous_const.add (continuous_subtype_val.comp continuous_fst)
  exact (hb.subtype_mk _).prodMk continuous_snd

theorem injective_outsidePort : Injective outsidePort := by
  rintro ⟨a,x⟩ ⟨b,y⟩ h
  have hp : center a+(x.1:Plane)=center b+(y.1:Plane) :=
    congrArg (fun q : Outside=>(q.1:Plane)) h
  have hab : a=b := by
    by_contra hab
    have ht := dist_triangle (center a) (center a+(x.1:Plane)) (center b)
    have hxa : dist (center a) (center a+(x.1:Plane))=portRadius := by
      rw [dist_comm,dist_eq_norm,add_sub_cancel_left,mem_sphere_zero_iff_norm.mp x.1.2]
    have hyb : dist (center a+(x.1:Plane)) (center b)=portRadius := by
      rw [hp,dist_eq_norm,add_sub_cancel_left,mem_sphere_zero_iff_norm.mp y.1.2]
    rw [hxa,hyb] at ht
    have hd := center_separation a b hab
    norm_num [portRadius] at ht
    linarith
  subst b
  have hxy : x=y := Prod.ext (Subtype.ext (add_left_cancel hp)) (congrArg (fun q : Outside=>q.2) h)
  exact congrArg (Sigma.mk a) hxy

theorem isClosedEmbedding_outsidePort : IsClosedEmbedding outsidePort :=
  continuous_outsidePort.isClosedEmbedding injective_outsidePort

def port (a : Label) : Torus→Outside := fun x=>outsidePort ⟨a,x⟩

theorem isClosedEmbedding_port (a : Label) : IsClosedEmbedding (port a) :=
  isClosedEmbedding_outsidePort.comp IsClosedEmbedding.sigmaMk

theorem disjoint_ports : Pairwise (fun a b=>Disjoint (range (port a)) (range (port b))) := by
  intro a b hab
  rw [disjoint_left]
  rintro _ ⟨x,rfl⟩ ⟨y,h⟩
  exact hab (congrArg Sigma.fst (injective_outsidePort h)).symm

def retainedBand : Set Outside := {q | 2≤‖(q.1:Plane)‖}

theorem disjoint_ports_retainedBand : Disjoint (range outsidePort) retainedBand := by
  rw [disjoint_left]
  rintro _ ⟨q,rfl⟩ h
  have hn := port_base_norm_le q.1 q.2.1
  change 2≤‖center q.1+(q.2.1:Plane)‖ at h
  linarith

def outerMark (a : OuterTorus) : Outside :=
  (⟨a.1,outer_band_mem_base (mem_sphere_zero_iff_norm.mp a.1.2).le
    (by rw [mem_sphere_zero_iff_norm.mp a.1.2]; norm_num)⟩,a.2)

theorem continuous_outerMark : Continuous outerMark :=
  ((continuous_subtype_val.comp continuous_fst).subtype_mk _).prodMk continuous_snd

theorem isClosedEmbedding_outerMark : IsClosedEmbedding outerMark := by
  apply continuous_outerMark.isClosedEmbedding
  intro a b h
  exact Prod.ext (Subtype.ext (congrArg (fun q : Outside=>(q.1:Plane)) h)) (congrArg (fun q : Outside=>q.2) h)

theorem outerMark_mem_retainedBand (a : OuterTorus) : outerMark a∈retainedBand := by
  change 2≤‖(a.1:Plane)‖
  rw [mem_sphere_zero_iff_norm.mp a.1.2]
  norm_num

theorem disjoint_outerMark_ports : Disjoint (range outerMark) (range outsidePort) := by
  rw [disjoint_left]
  rintro _ ⟨a,rfl⟩ h
  exact disjoint_left.mp disjoint_ports_retainedBand h (outerMark_mem_retainedBand a)
end Poincare4D.TwoKinkPorts
