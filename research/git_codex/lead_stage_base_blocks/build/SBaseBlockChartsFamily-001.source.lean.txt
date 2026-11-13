import SBaseBlockChartsPortPlumbing
import SBaseBlockChartsRimFaces

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
open Set Metric Topology
open scoped Manifold ContDiff
namespace Poincare4D.SBase
open GlobalSelfPlumbing (Ambient normalRadius portRadius)
open SmoothStageLead (H4 Compat)
open FiniteKinkPorts (Label center outerRadius)
variable {n : ℕ}

inductive BaseIndex (sign : Fin n → Bool) : Type where
  | normal (c : ℂ) (θ η : ℝ) (hc : c∈FiniteKinkAtlas.freeBase n) (hp : 0<η) (hl : η<normalRadius)
  | plumbing (k : Fin n) (σ η α β : ℝ) (hσ : |σ|<portRadius-normalRadius) (hp : 0<η)
  | outer (η α : ℝ) (hp : 0<η) (hl : η<1/16)
  | rim (η α β : ℝ) (hp : 0<η) (hl : η<1/16)
  | port (a : Label n) (c : ℂ) (θ η : ℝ) (hc : dist c (center a)=portRadius) (hp : 0<η) (hl : η<normalRadius)

def baseChart (sign : Fin n → Bool) : BaseIndex sign → Chart sign
  | .normal c θ η hc hp hl => normalChart sign c θ η hc hp hl
  | .plumbing k σ η α β hσ hp => plumbingChart sign k σ η α β hσ hp
  | .outer η α hp hl => rootOuterChart sign η α hp hl
  | .rim η α β hp hl => rootRimChart sign η α β hp hl
  | .port a c θ η hc hp hl => portChart sign a c θ η hc hp hl

theorem baseChart_good (sign : Fin n → Bool) (i : BaseIndex sign) : GoodChart sign (baseChart sign i) := by
  cases i with
  | normal c θ η hc hp hl => exact normalChart_good sign c θ η hc hp hl
  | plumbing k σ η α β hσ hp => exact plumbingChart_good sign k σ η α β hσ hp
  | outer η α hp hl => exact rootOuterChart_good sign η α hp hl
  | rim η α β hp hl => exact rootRimChart_good sign η α β hp hl
  | port a c θ η hc hp hl => exact portChart_good sign a c θ η hc hp hl

theorem baseChart_covers_outside (sign : Fin n → Bool) (o : FiniteKinkPorts.Outside n)
    (hx : FiniteKinkPlumbing.outsideInclusion sign o∈FiniteKinkBoundary.boundarySet sign) :
    ∃ i : BaseIndex sign, FiniteKinkPlumbing.outsideInclusion sign o∈(baseChart sign i).source := by
  classical
  have hbd := (FiniteKinkBoundary.outsideBoundary_iff o).mp ((FiniteKinkBoundary.outsideInclusion_mem_iff sign o).mp hx)
  by_cases hb : ‖(o.1:ℂ)‖=outerRadius n
  · by_cases hn : ‖(o.2:ℂ)‖<normalRadius
    · obtain ⟨α,η,hp,hl,hi⟩ := root_outer_coverage sign o hb hn
      exact ⟨.outer η α hp hl,hi⟩
    · have hn' : ‖(o.2:ℂ)‖=normalRadius := le_antisymm (mem_closedBall_zero_iff.mp o.2.property) (le_of_not_gt hn)
      obtain ⟨α,β,η,hp,hl,hi⟩ := root_rim_coverage sign o hb hn'
      exact ⟨.rim η α β hp hl,hi⟩
  · have hn : ‖(o.2:ℂ)‖=normalRadius := hbd.resolve_left hb
    have hR : ‖(o.1:ℂ)‖<outerRadius n := lt_of_le_of_ne (mem_closedBall_zero_iff.mp o.1.property.1) hb
    by_cases hports : ∀ a : Label n,portRadius<dist (o.1:ℂ) (center a)
    · have hf : (o.1:ℂ)∈FiniteKinkAtlas.freeBase n := ⟨hR,hports⟩
      obtain ⟨θ,η,hp,hl,hi⟩ := normal_sheet_coverage sign o hf hn
      exact ⟨.normal o.1 θ η hf hp hl,hi⟩
    · push Not at hports
      obtain ⟨a,ha⟩ := hports
      have hge : portRadius≤dist (o.1:ℂ) (center a) := by
        by_contra h
        exact o.1.property.2 (mem_iUnion.mpr ⟨a,mem_ball.mpr (lt_of_not_ge h)⟩)
      have he : dist (o.1:ℂ) (center a)=portRadius := le_antisymm ha hge
      obtain ⟨θ,η,hp,hl,hi⟩ := port_boundary_coverage sign a o he hn
      exact ⟨.port a o.1 θ η he hp hl,hi⟩

theorem local_face_as_port (sign : Fin n → Bool) (k : Fin n) (q : GlobalSelfPlumbing.LocalPatch (sign k))
    (hface : ‖(KinkyPlumbing.closedRealization (sign k) (by norm_num : normalRadius≤portRadius) q).1‖=portRadius ∨
      ‖(KinkyPlumbing.closedRealization (sign k) (by norm_num : normalRadius≤portRadius) q).2‖=portRadius) :
    ∃ a : FiniteKinkPorts.Trace n, FiniteKinkPlumbing.localInclusion sign k q=
      FiniteKinkPlumbing.outsideInclusion sign (FiniteKinkPorts.outsidePort a) := by
  let z := ThreeStageSmoothAtlas.homeo sign k q
  have hnr : normalRadius<portRadius := by norm_num [normalRadius,portRadius]
  rcases hface with hf|hf
  · have hn : ‖z.val.2‖≤normalRadius := by
      rcases z.property with h|h
      · exact h.2
      · exact False.elim ((not_le_of_gt hnr) (hf.symm ▸ h.1))
    let t : GlobalSelfPlumbing.Torus := (⟨z.val.1,mem_sphere_zero_iff_norm.mpr hf⟩,⟨z.val.2,mem_closedBall_zero_iff.mpr hn⟩)
    have hq : q=GlobalSelfPlumbing.localPorts (sign k) (false,t) := by
      apply (ThreeStageSmoothAtlas.homeo sign k).injective
      apply Subtype.ext
      change z.val=KinkyPlumbing.closedRealization (sign k) _ (GlobalSelfPlumbing.localPorts (sign k) (false,t))
      rw [ThreeStageSmoothAtlas.realization_localPorts]
      rfl
    refine ⟨⟨(k,false),t⟩,?_⟩
    exact (congrArg (FiniteKinkPlumbing.localInclusion sign k) hq).trans (FiniteKinkPlumbing.port_coherence sign ⟨(k,false),t⟩)
  · have hn : ‖z.val.1‖≤normalRadius := by
      rcases z.property with h|h
      · exact False.elim ((not_le_of_gt hnr) (hf.symm ▸ h.2))
      · exact h.1
    let t : GlobalSelfPlumbing.Torus :=
      (⟨KinkyPlumbing.planeTwist (sign k) z.val.2,mem_sphere_zero_iff_norm.mpr (by rw [ThreeStageSmoothAtlas.norm_planeTwist];exact hf)⟩,
       ⟨KinkyPlumbing.planeTwist (sign k) z.val.1,mem_closedBall_zero_iff.mpr (by rw [ThreeStageSmoothAtlas.norm_planeTwist];exact hn)⟩)
    have hq : q=GlobalSelfPlumbing.localPorts (sign k) (true,t) := by
      apply (ThreeStageSmoothAtlas.homeo sign k).injective
      apply Subtype.ext
      change z.val=KinkyPlumbing.closedRealization (sign k) _ (GlobalSelfPlumbing.localPorts (sign k) (true,t))
      rw [ThreeStageSmoothAtlas.realization_localPorts]
      change z.val=KinkyPlumbing.signedSwap (sign k) (KinkyPlumbing.planeTwist (sign k) z.val.2,KinkyPlumbing.planeTwist (sign k) z.val.1)
      rw [KinkyPlumbing.signedSwap_apply,ThreeStageSmoothAtlas.planeTwist_twist,ThreeStageSmoothAtlas.planeTwist_twist]
    refine ⟨⟨(k,true),t⟩,?_⟩
    exact (congrArg (FiniteKinkPlumbing.localInclusion sign k) hq).trans (FiniteKinkPlumbing.port_coherence sign ⟨(k,true),t⟩)

theorem baseChart_covers_local (sign : Fin n → Bool) (k : Fin n) (q : GlobalSelfPlumbing.LocalPatch (sign k))
    (hx : FiniteKinkPlumbing.localInclusion sign k q∈FiniteKinkBoundary.boundarySet sign) :
    ∃ i : BaseIndex sign, FiniteKinkPlumbing.localInclusion sign k q∈(baseChart sign i).source := by
  have hR := ThreeStageSmoothAtlas.cross_bound (ThreeStageSmoothAtlas.homeo sign k q).property
  by_cases h1 : ‖(KinkyPlumbing.closedRealization (sign k) (by norm_num : normalRadius≤portRadius) q).1‖<portRadius
  · by_cases h2 : ‖(KinkyPlumbing.closedRealization (sign k) (by norm_num : normalRadius≤portRadius) q).2‖<portRadius
    · obtain ⟨σ,η,α,β,hσ,hη,hi⟩ := plumbing_boundary_coverage sign k q hx h1 h2
      exact ⟨.plumbing k σ η α β hσ hη,hi⟩
    · have he : ‖(KinkyPlumbing.closedRealization (sign k) (by norm_num : normalRadius≤portRadius) q).2‖=portRadius :=
        le_antisymm hR.2 (le_of_not_gt h2)
      obtain ⟨a,ha⟩ := local_face_as_port sign k q (Or.inr he)
      obtain ⟨i,hi⟩ := baseChart_covers_outside sign (FiniteKinkPorts.outsidePort a) (by rw [← ha];exact hx)
      exact ⟨i,by rwa [ha]⟩
  · have he : ‖(KinkyPlumbing.closedRealization (sign k) (by norm_num : normalRadius≤portRadius) q).1‖=portRadius :=
      le_antisymm hR.1 (le_of_not_gt h1)
    obtain ⟨a,ha⟩ := local_face_as_port sign k q (Or.inl he)
    obtain ⟨i,hi⟩ := baseChart_covers_outside sign (FiniteKinkPorts.outsidePort a) (by rw [← ha];exact hx)
    exact ⟨i,by rwa [ha]⟩

theorem baseChart_covers (sign : Fin n → Bool) (x : Block sign) (hx : x∈FiniteKinkBoundary.boundarySet sign) :
    ∃ i : BaseIndex sign,x∈(baseChart sign i).source := by
  induction x using Quot.ind with
  | mk x =>
    cases x with
    | inl q =>
      rcases q with ⟨k,q⟩
      exact baseChart_covers_local sign k q hx
    | inr o => exact baseChart_covers_outside sign o hx

/-- Plumbing windows lie away from the outside representative. -/
theorem plumbingChart_outside_compat (sign : Fin n → Bool) (k : Fin n) (σ η α β : ℝ)
    (hσ : |σ|<portRadius-normalRadius) (hp : 0<η) (e : Chart sign)
    (he : ∀ u∈e.target,∃ o : FiniteKinkPorts.Outside n,e.symm u=FiniteKinkPlumbing.outsideInclusion sign o) :
    Compat (plumbingChart sign k σ η α β hσ hp) e :=
  SmoothStageLead.compat_of_disjoint (plumbing_outside_disjoint sign k σ η α β hσ hp e he)

theorem normalChart_outside (sign : Fin n → Bool) (c : ℂ) (θ η : ℝ)
    (hc : c∈FiniteKinkAtlas.freeBase n) (hp : 0<η) (hl : η<normalRadius) :
    ∀ u∈(normalChart sign c θ η hc hp hl).target,∃ o : FiniteKinkPorts.Outside n,
      (normalChart sign c θ η hc hp hl).symm u=FiniteKinkPlumbing.outsideInclusion sign o := by
  intro u hu
  have ht := normalChart_topology sign c θ η hc hp hl
  rw [ht.1] at hu
  obtain ⟨o,_,ho⟩ := ht.2 u hu
  exact ⟨o,ho⟩

theorem rootOuterChart_outside (sign : Fin n → Bool) (η α : ℝ) (hp : 0<η) (hl : η<1/16) :
    ∀ u∈(rootOuterChart sign η α hp hl).target,∃ o : FiniteKinkPorts.Outside n,
      (rootOuterChart sign η α hp hl).symm u=FiniteKinkPlumbing.outsideInclusion sign o := by
  intro u hu
  have ht := rootOuterChart_topology sign η α hp hl
  rw [ht.1] at hu
  obtain ⟨o,_,ho⟩ := ht.2 u hu
  exact ⟨o,ho⟩

theorem rootRimChart_outside (sign : Fin n → Bool) (η α β : ℝ) (hp : 0<η) (hl : η<1/16) :
    ∀ u∈(rootRimChart sign η α β hp hl).target,∃ o : FiniteKinkPorts.Outside n,
      (rootRimChart sign η α β hp hl).symm u=FiniteKinkPlumbing.outsideInclusion sign o := by
  intro u hu
  have ht := rootRimChart_topology sign η α β hp hl
  rw [ht.1] at hu
  obtain ⟨o,_,ho⟩ := ht.2 u hu
  exact ⟨o,ho⟩

theorem baseChart_compat (sign : Fin n → Bool) (i j : BaseIndex sign) :
    Compat (baseChart sign i) (baseChart sign j) := by
  cases i with
  | normal c θ η hc hp hl =>
    cases j with
    | normal d φ κ hd hq hm =>
      exact normalChart_compat sign c d θ φ η κ hc hd hp hq hl hm
    | plumbing l τ κ γ δ ht hq =>
      exact (plumbingChart_outside_compat sign l τ κ γ δ ht hq _ (normalChart_outside sign c θ η hc hp hl)).symm
    | outer κ γ hq hm =>
      exact (rootOuterChart_normal_compat sign κ γ hq hm c θ η hc hp hl).symm
    | rim κ γ δ hq hm =>
      exact (rootRimChart_normal_compat sign κ γ δ hq hm c θ η hl _ (normalChart_normal sign c θ η hc hp hl)).symm
    | port b d φ κ hd hq hm =>
      exact (portChart_normal_compat sign b d φ κ hd hq hm c θ η hl _ (normalChart_normal sign c θ η hc hp hl)).symm
  | plumbing k σ η α β hs hp =>
    cases j with
    | normal d φ κ hd hq hm =>
      exact plumbingChart_outside_compat sign k σ η α β hs hp _ (normalChart_outside sign d φ κ hd hq hm)
    | plumbing l τ κ γ δ ht hq =>
      exact plumbingChart_compat sign k l σ τ η κ α β γ δ hs ht hp hq
    | outer κ γ hq hm =>
      exact plumbingChart_outside_compat sign k σ η α β hs hp _ (rootOuterChart_outside sign κ γ hq hm)
    | rim κ γ δ hq hm =>
      exact plumbingChart_outside_compat sign k σ η α β hs hp _ (rootRimChart_outside sign κ γ δ hq hm)
    | port b d φ κ hd hq hm =>
      exact plumbingChart_port_compat sign k b σ η α β hs hp d φ κ hd hq hm
  | outer η α hp hl =>
    cases j with
    | normal d φ κ hd hq hm =>
      exact rootOuterChart_normal_compat sign η α hp hl d φ κ hd hq hm
    | plumbing l τ κ γ δ ht hq =>
      exact (plumbingChart_outside_compat sign l τ κ γ δ ht hq _ (rootOuterChart_outside sign η α hp hl)).symm
    | outer κ γ hq hm =>
      exact rootOuterChart_compat sign η κ α γ hp hq hl hm
    | rim κ γ δ hq hm =>
      exact (rootRimChart_outer_compat sign κ η γ δ α hq hp hm hl).symm
    | port b d φ κ hd hq hm =>
      exact (portChart_outer_compat sign b d φ κ hd hq hm η α hp hl).symm
  | rim η α β hp hl =>
    cases j with
    | normal d φ κ hd hq hm =>
      exact rootRimChart_normal_compat sign η α β hp hl d φ κ hm _ (normalChart_normal sign d φ κ hd hq hm)
    | plumbing l τ κ γ δ ht hq =>
      exact (plumbingChart_outside_compat sign l τ κ γ δ ht hq _ (rootRimChart_outside sign η α β hp hl)).symm
    | outer κ γ hq hm =>
      exact rootRimChart_outer_compat sign η κ α β γ hp hq hl hm
    | rim κ γ δ hq hm =>
      exact rootRimChart_compat sign η κ α β γ δ hp hq hl hm
    | port b d φ κ hd hq hm =>
      exact (portChart_rim_compat sign b d φ κ hd hq hm η α β hp hl).symm
  | port a c θ η hc hp hl =>
    cases j with
    | normal d φ κ hd hq hm =>
      exact portChart_normal_compat sign a c θ η hc hp hl d φ κ hm _ (normalChart_normal sign d φ κ hd hq hm)
    | plumbing l τ κ γ δ ht hq =>
      exact (plumbingChart_port_compat sign l a τ κ γ δ ht hq c θ η hc hp hl).symm
    | outer κ γ hq hm =>
      exact portChart_outer_compat sign a c θ η hc hp hl κ γ hq hm
    | rim κ γ δ hq hm =>
      exact portChart_rim_compat sign a c θ η hc hp hl κ γ δ hq hm
    | port b d φ κ hd hq hm =>
      exact portChart_all_compat sign a b c d θ φ η κ hc hd hp hq hl hm

theorem a1_block_family : A1BlockFamily := by
  intro n sign
  refine ⟨BaseIndex sign,baseChart sign,baseChart_good sign,baseChart_compat sign,baseChart_covers sign,?_⟩
  intro i
  cases i with
  | normal c θ η hc hp hl =>
    exact Or.inl ⟨c,θ,η,hp,hl,normalChart_normal sign c θ η hc hp hl⟩
  | plumbing k σ η α β hσ hp =>
    exact Or.inr (Or.inl ⟨k,σ,α,β,η,hp,plumbingChart_topology sign k σ η α β hσ hp |>.1,
      plumbingChart_topology sign k σ η α β hσ hp |>.2,plumbingChart_good sign k σ η α β hσ hp⟩)
  | outer η α hp hl =>
    exact Or.inr (Or.inr (Or.inl ⟨α,η,hp,hl,rootOuterChart_topology sign η α hp hl |>.1,
      rootOuterChart_topology sign η α hp hl |>.2,rootOuterChart_good sign η α hp hl⟩))
  | rim η α β hp hl =>
    have hr : η<normalRadius := lt_trans hl (by norm_num [normalRadius])
    exact Or.inr (Or.inr (Or.inr (Or.inl ⟨α,β,η,hp,hr,rootRimChart_topology sign η α β hp hl |>.1,
      rootRimChart_topology sign η α β hp hl |>.2,rootRimChart_good sign η α β hp hl⟩)))
  | port a c θ η hc hp hl =>
    exact Or.inr (Or.inr (Or.inr (Or.inr ⟨a,c,θ,η,hp,hl,portChart_topology sign a c θ η hc hp hl |>.1,
      portChart_topology sign a c θ η hc hp hl |>.2,portChart_good sign a c θ η hc hp hl⟩)))

/-- Frozen raw-block boundary-chart obligation; Stage assembly is separate. -/
theorem a1_holds : A1 :=
  ⟨a1_outside_normal,a1_plumbing,a1_root_outer,a1_root_rim,a1_port,a1_block_family⟩

end Poincare4D.SBase
