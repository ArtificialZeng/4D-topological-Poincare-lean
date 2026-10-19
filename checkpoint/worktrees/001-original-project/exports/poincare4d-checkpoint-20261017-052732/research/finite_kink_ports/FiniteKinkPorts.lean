import Poincare4D.GlobalSelfPlumbing
import Lean.Elab.Tactic.Omega

/-! Arbitrarily many pairs of actual signed-plumbing ports in one outside
disk bundle. All separation bounds are derived from their explicit centres. -/
noncomputable section
set_option autoImplicit false
namespace Poincare4D.FiniteKinkPorts
open Set Metric Topology Function GlobalSelfPlumbing

abbrev Label (n:ℕ):=Fin n × Bool

def centerReal {n:ℕ} (a:Label n):ℝ:=4*(a.1:ℝ)+(if a.2 then -1 else 1)
def center {n:ℕ} (a:Label n):Plane:=(centerReal a:ℂ)
def outerRadius (n:ℕ):ℝ:=4*((n:ℝ)+1)
def bandRadius (n:ℕ):ℝ:=outerRadius n-1

theorem outerRadius_pos (n:ℕ):0<outerRadius n:=by
  have hn:0≤(n:ℝ):=Nat.cast_nonneg n
  dsimp [outerRadius]
  linarith

theorem norm_center_le {n:ℕ} (a:Label n):‖center a‖≤4*(n:ℝ)+1:=by
  have hk:0≤(a.1:ℝ):=Nat.cast_nonneg a.1.val
  have hkn:(a.1:ℝ)≤(n:ℝ):=by exact_mod_cast a.1.isLt.le
  rw [center,Complex.norm_real]
  apply abs_le.mpr
  cases hb:a.2 <;> simp only [centerReal,hb,Bool.false_eq_true,↓reduceIte] <;> constructor <;> linarith

theorem center_separation {n:ℕ} (a b:Label n) (hab:a≠b):2≤dist (center a) (center b):=by
  rw [center,center,dist_eq_norm,←Complex.ofReal_sub,Complex.norm_real]
  by_cases hk:a.1=b.1
  · have hb:a.2≠b.2:=by intro h; exact hab (Prod.ext hk h)
    rcases a with ⟨k,c⟩
    rcases b with ⟨j,d⟩
    dsimp at hk
    subst j
    cases c <;> cases d
    all_goals first
      | exact (hb rfl).elim
      | norm_num [centerReal]
  · have hv:a.1.val≠b.1.val:=fun h=>hk (Fin.ext h)
    rcases lt_or_gt_of_ne hv with hlt|hgt
    · have hg:(a.1:ℝ)+1≤(b.1:ℝ):=by exact_mod_cast (show a.1.val+1≤b.1.val by omega)
      have hd:2≤-(centerReal a-centerReal b):=by
        cases ha:a.2 <;> cases hb:b.2 <;>
          simp only [centerReal,ha,hb,Bool.false_eq_true,↓reduceIte] <;> linarith
      exact hd.trans (neg_le_abs _)
    · have hg:(b.1:ℝ)+1≤(a.1:ℝ):=by exact_mod_cast (show b.1.val+1≤a.1.val by omega)
      have hd:2≤centerReal a-centerReal b:=by
        cases ha:a.2 <;> cases hb:b.2 <;>
          simp only [centerReal,ha,hb,Bool.false_eq_true,↓reduceIte] <;> linarith
      exact hd.trans (le_abs_self _)

def outsideBase (n:ℕ):Set Plane:=closedBall 0 (outerRadius n) \ ⋃a:Label n,ball (center a) portRadius
abbrev Base (n:ℕ):=outsideBase n
abbrev Outside (n:ℕ):=Base n × closedBall (0:Plane) normalRadius
abbrev Trace (n:ℕ):=Σ _ :Label n,Torus
abbrev OuterTorus (n:ℕ):=sphere (0:Plane) (outerRadius n) × closedBall (0:Plane) normalRadius

theorem isCompact_outsideBase (n:ℕ):IsCompact (outsideBase n):=
  (isCompact_closedBall (0:Plane) (outerRadius n)).inter_right
    (isOpen_iUnion (fun _=>isOpen_ball)).isClosed_compl

instance instCompactSpaceBase (n:ℕ):CompactSpace (Base n):=
  isCompact_iff_compactSpace.mp (isCompact_outsideBase n)

theorem outer_band_mem_base {n:ℕ} {z:Plane} (hz:‖z‖≤outerRadius n)
    (hband:bandRadius n≤‖z‖):z∈outsideBase n:=by
  refine ⟨mem_closedBall_zero_iff.mpr hz,?_⟩
  intro h
  obtain ⟨a,ha⟩:=mem_iUnion.mp h
  have ht:=dist_triangle z (center a) 0
  rw [dist_zero_right,dist_zero_right] at ht
  have hc:=norm_center_le a
  have hd:=mem_ball.mp ha
  norm_num [portRadius,bandRadius,outerRadius] at hd hband
  linarith

theorem port_base_norm_le {n:ℕ} (a:Label n) (z:sphere (0:Plane) portRadius):
    ‖center a+(z:Plane)‖≤4*(n:ℝ)+5/4:=by
  have ht:=norm_add_le (center a) (z:Plane)
  have hc:=norm_center_le a
  rw [mem_sphere_zero_iff_norm.mp z.2] at ht
  norm_num [portRadius] at ht
  linarith

theorem port_base_dist_ge {n:ℕ} (a b:Label n) (z:sphere (0:Plane) portRadius):
    portRadius≤dist (center a+(z:Plane)) (center b):=by
  by_cases hab:a=b
  · subst b
    rw [dist_eq_norm,add_sub_cancel_left,mem_sphere_zero_iff_norm.mp z.2]
  · have ht:=dist_triangle (center a) (center a+(z:Plane)) (center b)
    have hz:dist (center a) (center a+(z:Plane))=portRadius:=by
      rw [dist_comm,dist_eq_norm,add_sub_cancel_left,mem_sphere_zero_iff_norm.mp z.2]
    rw [hz] at ht
    have hc:=center_separation a b hab
    norm_num [portRadius] at ht ⊢
    linarith

def outsidePort {n:ℕ} (a:Trace n):Outside n:=
  (⟨center a.1+(a.2.1:Plane),by
    refine ⟨mem_closedBall_zero_iff.mpr ?_,?_⟩
    · have hn:=port_base_norm_le a.1 a.2.1
      dsimp [outerRadius]
      linarith
    · intro h
      obtain ⟨b,hb⟩:=mem_iUnion.mp h
      exact not_lt_of_ge (port_base_dist_ge a.1 b a.2.1) (mem_ball.mp hb)⟩,a.2.2)

theorem continuous_outsidePort (n:ℕ):Continuous (outsidePort (n:=n)):=by
  apply continuous_sigma
  intro a
  have hb:Continuous (fun x:Torus=>center a+(x.1:Plane)):=
    continuous_const.add (continuous_subtype_val.comp continuous_fst)
  exact (hb.subtype_mk _).prodMk continuous_snd

theorem injective_outsidePort (n:ℕ):Injective (outsidePort (n:=n)):=by
  rintro ⟨a,x⟩ ⟨b,y⟩ h
  have he:center a+(x.1:Plane)=center b+(y.1:Plane):=
    congrArg (fun q:Outside n=>(q.1:Plane)) h
  have hab:a=b:=by
    by_contra hab
    have ht:=dist_triangle (center a) (center a+(x.1:Plane)) (center b)
    have hx:dist (center a) (center a+(x.1:Plane))=portRadius:=by
      rw [dist_comm,dist_eq_norm,add_sub_cancel_left,mem_sphere_zero_iff_norm.mp x.1.2]
    have hy:dist (center a+(x.1:Plane)) (center b)=portRadius:=by
      rw [he,dist_eq_norm,add_sub_cancel_left,mem_sphere_zero_iff_norm.mp y.1.2]
    rw [hx,hy] at ht
    have hc:=center_separation a b hab
    norm_num [portRadius] at ht
    linarith
  subst b
  exact congrArg (Sigma.mk a) (Prod.ext (Subtype.ext (add_left_cancel he)) (congrArg (fun q:Outside n=>q.2) h))

theorem isClosedEmbedding_outsidePort (n:ℕ):IsClosedEmbedding (outsidePort (n:=n)):=
  (continuous_outsidePort n).isClosedEmbedding (injective_outsidePort n)

def port {n:ℕ} (a:Label n):Torus→Outside n:=fun p=>outsidePort ⟨a,p⟩

theorem isClosedEmbedding_port {n:ℕ} (a:Label n):IsClosedEmbedding (port a):=
  (isClosedEmbedding_outsidePort n).comp IsClosedEmbedding.sigmaMk

theorem disjoint_ports (n:ℕ):Pairwise (fun a b:Label n=>Disjoint (range (port a)) (range (port b))):=by
  intro a b hab
  rw [disjoint_left]
  rintro _ ⟨x,rfl⟩ ⟨y,h⟩
  exact hab (congrArg Sigma.fst (injective_outsidePort n h)).symm

def retainedBand (n:ℕ):Set (Outside n):={q | bandRadius n≤‖(q.1:Plane)‖}

theorem disjoint_ports_retainedBand (n:ℕ):Disjoint (range (outsidePort (n:=n))) (retainedBand n):=by
  rw [disjoint_left]
  rintro _ ⟨a,rfl⟩ h
  have hn:=port_base_norm_le a.1 a.2.1
  change bandRadius n≤‖center a.1+(a.2.1:Plane)‖ at h
  dsimp [bandRadius,outerRadius] at h
  linarith

def outerMark {n:ℕ} (a:OuterTorus n):Outside n:=
  (⟨a.1,outer_band_mem_base (mem_sphere_zero_iff_norm.mp a.1.2).le (by
    rw [mem_sphere_zero_iff_norm.mp a.1.2]
    dsimp [bandRadius]
    linarith)⟩,a.2)

theorem continuous_outerMark (n:ℕ):Continuous (outerMark (n:=n)):=
  ((continuous_subtype_val.comp continuous_fst).subtype_mk _).prodMk continuous_snd

theorem isClosedEmbedding_outerMark (n:ℕ):IsClosedEmbedding (outerMark (n:=n)):=by
  apply (continuous_outerMark n).isClosedEmbedding
  intro a b h
  exact Prod.ext (Subtype.ext (congrArg (fun p:Outside n=>(p.1:Plane)) h)) (congrArg (fun q:Outside n=>q.2) h)

theorem outerMark_mem_retainedBand {n:ℕ} (a:OuterTorus n):outerMark a∈retainedBand n:=by
  change bandRadius n≤‖(a.1:Plane)‖
  rw [mem_sphere_zero_iff_norm.mp a.1.2]
  dsimp [bandRadius]
  linarith

theorem disjoint_outerMark_ports (n:ℕ):Disjoint (range (outerMark (n:=n))) (range (outsidePort (n:=n))):=by
  rw [disjoint_left]
  rintro _ ⟨a,rfl⟩ h
  exact disjoint_left.mp (disjoint_ports_retainedBand n) h (outerMark_mem_retainedBand a)
end Poincare4D.FiniteKinkPorts
