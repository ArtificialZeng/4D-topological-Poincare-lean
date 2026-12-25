import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR17_18SingleCrossingPushDown4D
import Submission.P4D.Poincare4DModern.Core.BKKPR17_18PushOff4D

set_option maxSynthPendingDepth 3

noncomputable section


/-! From a smooth immersed cap, finite bad points and actual open room,
construct the chart for a single-crossing push-down. The chart follows
the cap's zero sheet and excludes every other branch of that cap,
including along the short extension past its attaching circle. -/

set_option autoImplicit false
noncomputable section
namespace Poincare4DModern.Core
open Set Metric Topology Function
open scoped Manifold ContDiff
open Poincare4DModern.DiffTop

def zeroLocPush (u : Euc2) : Euc4 := euc2ProdToEuc4 (u,0)

private lemma continuous_zeroLocPush : Continuous zeroLocPush :=
  euc2ProdToEuc4CLM.continuous.comp (continuous_id.prodMk continuous_const)

/-- Globally smooth extension of the zero-normal sheet of a smooth cap. -/
def SmoothCap4D.zeroSheetPush
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ,Euc4)) ∞ M]
    {K : Set M} {b : FramedDiskBoundary M K} (D : SmoothCap4D b) (u : Euc2) : M :=
  D.disc.extMap (zeroLocPush u)

lemma SmoothCap4D.zeroSheetPush_eq_core
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ,Euc4)) ∞ M]
    {K : Set M} {b : FramedDiskBoundary M K} (D : SmoothCap4D b) (u : ClosedD2) :
    D.zeroSheetPush u.1 = D.disc.core u :=
  D.disc.extMap_eq (u,⟨0,mem_closedBall_self zero_le_one⟩)

private lemma SmoothCap4D.continuous_zeroSheetPush
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ,Euc4)) ∞ M]
    {K : Set M} {b : FramedDiskBoundary M K} (D : SmoothCap4D b) :
    Continuous D.zeroSheetPush := D.disc.contMDiff_extMap.continuous.comp continuous_zeroLocPush

/-- Boundary points of a smooth cap have no second zero-sheet preimage:
interior fibers avoid the attaching range and the boundary is embedded. -/
lemma SmoothCap4D.zeroSheetPush_boundary_unique
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ,Euc4)) ∞ M]
    {K : Set M} {b : FramedDiskBoundary M K} (D : SmoothCap4D b)
    {u v : Euc2} (hu : ‖u‖ = 1) (hv : v ∈ ClosedD2)
    (heq : D.zeroSheetPush u = D.zeroSheetPush v) : v = u := by
  let u' : ClosedD2 := ⟨u,mem_closedBall_zero_iff.mpr hu.le⟩
  let v' : ClosedD2 := ⟨v,hv⟩
  let w₀ : ClosedD2 := ⟨0,mem_closedBall_self zero_le_one⟩
  let pu : attachingRegion := ⟨(u',w₀),mem_sphere_zero_iff_norm.mpr hu⟩
  have hbu : D.zeroSheetPush u = b.map pu := by
    rw [D.zeroSheetPush_eq_core u']
    exact D.disc.agrees_boundary pu
  by_cases hvopen : v ∈ OpenD2
  · have hIn : D.zeroSheetPush v ∈ D.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2} :=
      ⟨(v',w₀),hvopen,(D.zeroSheetPush_eq_core v').symm⟩
    exact False.elim (Set.disjoint_left.mp D.open_disj_bdy hIn ⟨pu,hbu.symm.trans heq⟩)
  · have hvnorm : ‖v‖ = 1 := le_antisymm (mem_closedBall_zero_iff.mp hv)
      (le_of_not_gt fun h => hvopen (mem_ball_zero_iff.mpr h))
    let pv : attachingRegion := ⟨(v',w₀),mem_sphere_zero_iff_norm.mpr hvnorm⟩
    have hbv : D.zeroSheetPush v = b.map pv := by
      rw [D.zeroSheetPush_eq_core v']
      exact D.disc.agrees_boundary pv
    exact congrArg (fun p : attachingRegion => (p.1.1 : Euc2))
      (b.isEmbedding.injective (hbv.symm.trans (heq.symm.trans hbu)))

/-- Isolate any compact subset of regular zero-sheet parameters on which
there are no self-double points with the entire target cap. The chart is
an actual smooth open embedding, and the target core inside its entire
image is on the zero axis, even for parameters outside the closed disk. -/
theorem SmoothCap4D.exists_zeroSheet_openChart
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ,Euc4)) ∞ M]
    {K : Set M} {b : FramedDiskBoundary M K} (D : SmoothCap4D b)
    (L : Set Euc2) (hLc : IsCompact L) (hLD : L ⊆ ClosedD2)
    (hNoSelf : ∀ u ∈ L, ∀ v ∈ ClosedD2, D.zeroSheetPush u = D.zeroSheetPush v → v = u)
    (V : Set M) (hVo : IsOpen V) (hLV : MapsTo D.zeroSheetPush L V) :
    ∃ (W : Set Euc4) (inv : M → Euc4),
      IsOpen W ∧ IsOpen (D.disc.extMap '' W) ∧
      ContMDiffOn (𝓘(ℝ,Euc4)) (𝓘(ℝ,Euc4)) ∞ inv (D.disc.extMap '' W) ∧
      (∀ z ∈ W, inv (D.disc.extMap z) = z) ∧
      (∀ y ∈ D.disc.extMap '' W, D.disc.extMap (inv y) = y) ∧
      (∀ u ∈ L, zeroLocPush u ∈ W) ∧
      D.disc.extMap '' W ⊆ V ∧
      (∀ u : ClosedD2, D.disc.core u ∈ D.disc.extMap '' W → zeroLocPush u.1 ∈ W) ∧
      range D.disc.core ∩ (D.disc.extMap '' W) ⊆
        D.disc.extMap '' {z : Euc4 | z ∈ W ∧ (euc4ToEuc2Prod z).2 = 0} := by
  classical
  let F := D.disc.extMap
  let Q := zeroLocPush '' L
  have hQc : IsCompact Q := hLc.image continuous_zeroLocPush
  have hQhandle : Q ⊆ handleToEuc4 '' univ := by
    rintro _ ⟨u,hu,rfl⟩
    exact ⟨(⟨u,hLD hu⟩,⟨0,mem_closedBall_self zero_le_one⟩),trivial,rfl⟩
  have hQinj : InjOn F Q := by
    rintro _ ⟨u,hu,rfl⟩ _ ⟨v,hv,rfl⟩ heq
    exact congrArg zeroLocPush (hNoSelf u hu v (hLD hv) heq).symm
  obtain ⟨U,hUo,hUhandle,hUbij⟩ := D.exists_open_bij_nhds
  obtain ⟨W₀,inv,hW₀o,hQW₀,_,hW₀inj,hFW₀o,hinv,hleft,hright⟩ :=
    exists_open_diffeo_of_compact_injOn hUo hQc (hQhandle.trans hUhandle)
      D.disc.contMDiff_extMap.contMDiffOn hUbij hQinj
  let : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  let Bad : Set ClosedD2 := {u | zeroLocPush u.1 ∉ W₀}
  have hBadc : IsCompact Bad :=
    (hW₀o.isClosed_compl.preimage (continuous_zeroLocPush.comp continuous_subtype_val)).isCompact
  let B := D.disc.core '' Bad
  have hBc : IsClosed B := (hBadc.image D.disc.core.continuous).isClosed
  let W := W₀ ∩ F ⁻¹' (V \ B)
  have hWo : IsOpen W := hW₀o.inter ((hVo.sdiff hBc).preimage D.disc.contMDiff_extMap.continuous)
  have hWsub : W ⊆ W₀ := inter_subset_left
  have hFW_eq : F '' W = (F '' W₀) ∩ (V \ B) := by
    ext y
    constructor
    · rintro ⟨z,⟨hz,hzV⟩,rfl⟩
      exact ⟨⟨z,hz,rfl⟩,hzV⟩
    · rintro ⟨⟨z,hz,rfl⟩,hzV⟩
      exact ⟨z,⟨hz,hzV⟩,rfl⟩
  have hFVo : IsOpen (F '' W) := by
    rw [hFW_eq]
    exact hFW₀o.inter (hVo.sdiff hBc)
  have hLW : ∀ u ∈ L, zeroLocPush u ∈ W := by
    intro u hu
    refine ⟨hQW₀ ⟨u,hu,rfl⟩,⟨hLV hu,?_⟩⟩
    rintro ⟨v,hv,heq⟩
    have huv : (v : Euc2) = u := hNoSelf u hu v.1 v.2
      (heq.symm.trans (D.zeroSheetPush_eq_core v).symm)
    exact hv (by rw [huv]; exact hQW₀ ⟨u,hu,rfl⟩)
  have hFWV : F '' W ⊆ V := by
    rw [hFW_eq]
    exact inter_subset_right.trans sdiff_subset
  have hPre : ∀ u : ClosedD2, D.disc.core u ∈ F '' W → zeroLocPush u.1 ∈ W := by
    intro u hu
    obtain ⟨z,hz,heq⟩ := hu
    have huW₀ : zeroLocPush u.1 ∈ W₀ := by
      by_contra h
      exact hz.2.2 ⟨u,h,heq.symm⟩
    have hzu : z = zeroLocPush u.1 := hW₀inj hz.1 huW₀ (heq.trans (D.zeroSheetPush_eq_core u).symm)
    rw [← hzu]
    exact hz
  refine ⟨W,inv,hWo,hFVo,hinv.mono (image_mono hWsub),
    fun z hz => hleft z (hWsub hz),fun y hy => hright y (image_mono hWsub hy),
    hLW,hFWV,hPre,?_⟩
  rintro _ ⟨⟨u,rfl⟩,hu⟩
  exact ⟨zeroLocPush u.1,⟨hPre u hu,by rw [zeroLocPush,euc4ToEuc2Prod_euc2ProdToEuc4]⟩,
    D.zeroSheetPush_eq_core u⟩

/-- A single regular crossing with a target cap's core can be pushed
along a path avoiding the finite bad parameters, to just beyond an
arbitrary boundary point where the moving closed set does not meet it.
The proof constructs the actual local chart and support. This is a
core-intersection move, not yet a full cap-cap framing separation. -/
theorem SmoothCap4D.exists_pushDown_coreCrossing
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ,Euc4)) ∞ M]
    {K : Set M} {b : FramedDiskBoundary M K} (D : SmoothCap4D b)
    (A V Z N : Set M) (hAclosed : IsClosed A) (hVo : IsOpen V)
    (hVN : V ⊆ N) (hVZ : Disjoint V Z) (hD_V : range D.disc.core ⊆ V)
    (u₀ u_end : Euc2) (hu₀ : ‖u₀‖ < 1) (hu_end : ‖u_end‖ = 1)
    (hHit : D.zeroSheetPush u₀ ∈ A) (hEnd : D.zeroSheetPush u_end ∉ A)
    (hSingle₀ : ∀ v ∈ ClosedD2, D.zeroSheetPush u₀ = D.zeroSheetPush v → v = u₀)
    (hSelfFin : {u : Euc2 | u ∈ ClosedD2 ∧ ∃ v ∈ ClosedD2, v ≠ u ∧
      D.zeroSheetPush u = D.zeroSheetPush v}.Finite)
    (hCrossFin : {u : Euc2 | u ∈ ClosedD2 ∧ D.zeroSheetPush u ∈ A}.Finite) :
    ∃ (Φ : SmoothDiffeo4D M) (u_exit : Euc2),
      1 < ‖u_exit‖ ∧ D.zeroSheetPush u_exit ∈ V ∧ D.zeroSheetPush u_exit ∉ range D.disc.core ∧
      (∀ x ∉ V, Φ x = x) ∧ (∀ x ∈ Z, Φ x = x) ∧ MapsTo Φ N N ∧
      Φ (D.zeroSheetPush u₀) = D.zeroSheetPush u_exit ∧
      (Φ '' A) ∩ range D.disc.core = (A ∩ range D.disc.core) \ {D.zeroSheetPush u₀} := by
  classical
  let Self : Set Euc2 := {u | u ∈ ClosedD2 ∧ ∃ v ∈ ClosedD2, v ≠ u ∧
    D.zeroSheetPush u = D.zeroSheetPush v}
  let Cross : Set Euc2 := {u | u ∈ ClosedD2 ∧ D.zeroSheetPush u ∈ A}
  let Bad := Self ∪ (Cross \ {u₀})
  have hBadfin : Bad.Finite := hSelfFin.union (hCrossFin.subset sdiff_subset)
  have hu₀bad : u₀ ∉ Bad := by
    rintro (⟨_,v,hv,hne,heq⟩|⟨_,hn⟩)
    · exact hne (hSingle₀ v hv heq)
    · exact hn (mem_singleton _)
  have hu_end_bad : u_end ∉ Bad := by
    rintro (⟨_,v,hv,hne,heq⟩|⟨⟨_,hend⟩,_⟩)
    · exact hne (D.zeroSheetPush_boundary_unique hu_end hv heq)
    · exact hEnd hend
  obtain ⟨γ,δ_ex,hδ_ex,hγcd,hγ₀,hγ₁,hγinj,hγimm,hγopen,hγoutside,hγbad⟩ :=
    exists_2d_quad_arc_avoiding_fin hu₀ hu_end hBadfin hu₀bad hu_end_bad
  let L : Set Euc2 := γ '' Icc (0 : ℝ) 1
  have hLc : IsCompact L := isCompact_Icc.image hγcd.continuous
  have hLD : L ⊆ ClosedD2 := by
    rintro _ ⟨t,ht,rfl⟩
    rcases lt_or_eq_of_le ht.2 with hlt | heq
    · exact mem_closedBall_zero_iff.mpr (hγopen t ⟨ht.1,hlt⟩).le
    · rw [heq,hγ₁]
      exact mem_closedBall_zero_iff.mpr hu_end.le
  have hNoSelf : ∀ u ∈ L, ∀ v ∈ ClosedD2, D.zeroSheetPush u = D.zeroSheetPush v → v = u := by
    intro u hu v hv heq
    by_contra hne
    exact Set.disjoint_left.mp hγbad hu (Or.inl ⟨hLD hu,v,hv,hne,heq⟩)
  have hLV : MapsTo D.zeroSheetPush L V := fun u hu =>
    hD_V ⟨⟨u,hLD hu⟩,(D.zeroSheetPush_eq_core ⟨u,hLD hu⟩).symm⟩
  obtain ⟨W,inv,hWo,hFWo,hinv,hleft,hright,hLW,hFWV,hTargetPreimage,hTarget⟩ :=
    D.exists_zeroSheet_openChart L hLc hLD hNoSelf V hVo hLV
  -- Other zero-sheet intersections form a closed set, because u₀ is
  -- isolated on the interior of the cap by the finite crossing set.
  let E : Set Euc2 := D.zeroSheetPush ⁻¹' A
  have hEc : IsClosed E := hAclosed.preimage D.continuous_zeroSheetPush
  let O : Set Euc2 := OpenD2 \ (Cross \ {u₀})
  have hOo : IsOpen O := isOpen_ball.sdiff (hCrossFin.subset sdiff_subset).isClosed
  have hu₀O : u₀ ∈ O := ⟨mem_ball_zero_iff.mpr hu₀,fun h => h.2 (mem_singleton _)⟩
  have hOE : O ∩ E ⊆ {u₀} := by
    rintro u ⟨hu,he⟩
    by_contra hne
    exact hu.2 ⟨⟨ball_subset_closedBall hu.1,he⟩,hne⟩
  have hEdel : E \ {u₀} = E ∩ Oᶜ := by
    ext u
    constructor
    · rintro ⟨he,hne⟩
      exact ⟨he,fun ho => hne (hOE ⟨ho,he⟩)⟩
    · rintro ⟨he,ho⟩
      refine ⟨he,?_⟩
      intro h
      exact ho ((mem_singleton_iff.mp h).symm ▸ hu₀O)
  let Uarc := (E \ {u₀})ᶜ
  have hUarco : IsOpen Uarc := by
    have hc : IsClosed (E \ {u₀}) := by rw [hEdel]; exact hEc.inter hOo.isClosed_compl
    exact hc.isOpen_compl
  have hLU : L ⊆ Uarc := by
    intro u hu h
    exact Set.disjoint_left.mp hγbad hu (Or.inr ⟨⟨hLD hu,h.1⟩,h.2⟩)
  -- Extend the chosen regular arc a little beyond the boundary while
  -- staying in the genuine chart and avoiding all other axis crossings.
  let J : Set ℝ := {t | zeroLocPush (γ t) ∈ W ∧ γ t ∈ Uarc}
  have hJo : IsOpen J := (hWo.preimage (continuous_zeroLocPush.comp hγcd.continuous)).inter
    (hUarco.preimage hγcd.continuous)
  have hγ1L : γ 1 ∈ L := ⟨1,by simp,rfl⟩
  have hJ1 : (1 : ℝ) ∈ J := ⟨hLW _ hγ1L,hLU hγ1L⟩
  obtain ⟨e,he,heJ⟩ := Metric.isOpen_iff.mp hJo 1 hJ1
  let δ := min (e / 2) (δ_ex / 2)
  have hδ0 : 0 < δ := lt_min (by positivity) (by positivity)
  have hδe : δ < e := (min_le_left _ _).trans_lt (by linarith)
  have hδex : δ ≤ δ_ex := (min_le_right _ _).trans (by linarith)
  let τ := 1 + δ
  have hτ0 : 0 < τ := by dsimp [τ]; linarith
  have hτ1 : 1 < τ := by dsimp [τ]; linarith
  have hJlong : ∀ t ∈ Icc (0 : ℝ) τ, t ∈ J := by
    intro t ht
    by_cases ht1 : t ≤ 1
    · have htL : γ t ∈ L := ⟨t,⟨ht.1,ht1⟩,rfl⟩
      exact ⟨hLW _ htL,hLU htL⟩
    · apply heJ
      rw [Metric.mem_ball,Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr (le_of_lt (lt_of_not_ge ht1)))]
      dsimp [τ] at ht
      linarith [ht.2]
  let γ' : ℝ → Euc2 := fun t => γ (τ * t)
  have hγ'cd : ContDiff ℝ ∞ γ' := hγcd.comp (contDiff_const.mul contDiff_id)
  have hγ'inj : Function.Injective γ' := fun x y h => mul_left_cancel₀ hτ0.ne' (hγinj h)
  have hγ'imm : ∀ t : ℝ, deriv γ' t ≠ 0 := by
    intro t
    have hlin : HasDerivAt (fun t : ℝ => τ * t) τ t := by simpa using (hasDerivAt_id t).const_mul τ
    have h := ((hγcd.differentiable (by simp) (τ * t)).hasDerivAt).scomp t hlin
    have hd : deriv γ' t = τ • deriv γ (τ * t) := by simpa [γ',Function.comp_def] using h.deriv
    rw [hd]
    exact smul_ne_zero hτ0.ne' (hγimm _)
  have hγ'₀ : γ' 0 = u₀ := by simpa [γ'] using hγ₀
  have hγ'₁ : γ' 1 = γ τ := by simp [γ']
  have hγ'J : ∀ t ∈ Icc (0 : ℝ) 1, τ * t ∈ J := fun t ht =>
    hJlong _ ⟨mul_nonneg hτ0.le ht.1, by nlinarith [mul_le_mul_of_nonneg_left ht.2 hτ0.le]⟩
  let Qa := zeroLocPush '' (γ' '' Icc (0 : ℝ) 1)
  have hQac : IsCompact Qa := (isCompact_Icc.image hγ'cd.continuous).image continuous_zeroLocPush
  have hQaW : Qa ⊆ W := by
    rintro _ ⟨_,⟨t,ht,rfl⟩,rfl⟩
    exact (hγ'J t ht).1
  obtain ⟨s,hs0,hsW⟩ := hQac.exists_thickening_subset_open hWo hQaW
  let r_out := s / 2
  let r_in := s / 4
  have hrin : 0 < r_in := by dsimp [r_in]; positivity
  have hrio : r_in < r_out := by dsimp [r_in,r_out]; linarith
  have hγ'W : ∀ t ∈ Icc (0 : ℝ) 1, ∀ w : Euc2, ‖w‖ ≤ r_out →
      euc2ProdToEuc4 (γ' t,w) ∈ W := by
    intro t ht w hw
    refine hsW (Metric.mem_thickening_iff.mpr ⟨zeroLocPush (γ' t),⟨γ' t,⟨t,ht,rfl⟩,rfl⟩,?_⟩)
    rw [dist_eq_norm,zeroLocPush]
    have h := norm_euc2ProdToEuc4_sub_le (γ' t) w (γ' t) 0
    simp only [sub_self,norm_zero,sub_zero,zero_add] at h
    dsimp [r_out] at hw
    linarith
  have hγ'U : γ' '' Icc (0 : ℝ) 1 ⊆ Uarc := by
    rintro _ ⟨t,ht,rfl⟩
    exact (hγ'J t ht).2
  let F := D.disc.extMap
  let T := range D.disc.core
  let Lsup := F '' {z : Euc4 | z ∈ W ∧ (euc4ToEuc2Prod z).1 ∈ Uarc ∧ ‖(euc4ToEuc2Prod z).2‖ < r_out}
  let Qaxis := F '' {z : Euc4 | z ∈ W ∧ (euc4ToEuc2Prod z).2 = 0}
  have hLsupV : Lsup ⊆ V := (image_mono (by exact fun _ hz => (by exact hz.1))).trans hFWV
  have hTQ : T ∩ Lsup ⊆ Qaxis := fun x hx =>
    hTarget ⟨hx.1,(image_mono (by exact fun _ hz => (by exact hz.1))) hx.2⟩
  have hAone : A ∩ Lsup ∩ Qaxis ⊆ {D.zeroSheetPush (γ' 0)} := by
    rintro y ⟨⟨hyA,⟨z,hz,rfl⟩⟩,⟨w,hw,heq⟩⟩
    have hwz : w = z := by
      calc
        w = inv (D.disc.extMap w) := (hleft w hw.1).symm
        _ = inv (D.disc.extMap z) := congrArg inv heq
        _ = z := hleft z hz.1
    have hz0 : (euc4ToEuc2Prod z).2 = 0 := hwz ▸ hw.2
    let u := (euc4ToEuc2Prod z).1
    have hzu : zeroLocPush u = z := by
      unfold zeroLocPush u
      rw [← hz0,euc2ProdToEuc4_euc4ToEuc2Prod]
    have huE : u ∈ E := by change D.zeroSheetPush u ∈ A; unfold SmoothCap4D.zeroSheetPush; rw [hzu]; exact hyA
    have hueq : u = u₀ := by
      by_contra hne
      exact hz.2.1 ⟨huE,hne⟩
    rw [mem_singleton_iff,← hzu,hueq,hγ'₀]
    rfl
  have hExitNorm : 1 < ‖γ' 1‖ := by
    rw [hγ'₁]
    exact hγoutside τ ⟨hτ1,by dsimp [τ]; linarith⟩
  have hExitW : zeroLocPush (γ' 1) ∈ W := (hγ'J 1 (by simp)).1
  have hExitT : D.zeroSheetPush (γ' 1) ∉ T := by
    intro h
    have hFmem : D.zeroSheetPush (γ' 1) ∈ F '' W := ⟨_,hExitW,rfl⟩
    exact (not_le_of_gt hExitNorm) (by
      obtain ⟨u,hu⟩ := h
      have huW : zeroLocPush u.1 ∈ W := hTargetPreimage u (hu.symm ▸ hFmem)
      have hEq : zeroLocPush u.1 = zeroLocPush (γ' 1) := by
        rw [← hleft _ huW,← hleft _ hExitW]
        exact congrArg inv ((D.zeroSheetPush_eq_core u).trans hu)
      have hbase := congrArg (fun z => (euc4ToEuc2Prod z).1) hEq
      simp only [zeroLocPush,euc4ToEuc2Prod_euc2ProdToEuc4] at hbase
      rw [← hbase]
      exact mem_closedBall_zero_iff.mp u.2)
  have hpT : D.zeroSheetPush (γ' 0) ∈ T := by
    rw [hγ'₀]
    exact ⟨⟨u₀,mem_closedBall_zero_iff.mpr hu₀.le⟩,
      (D.zeroSheetPush_eq_core ⟨u₀,mem_closedBall_zero_iff.mpr hu₀.le⟩).symm⟩
  obtain ⟨Φ,hΦout,hΦZ,hΦN,hΦp,_,hΦint⟩ := exists_singleCrossing_pushDown_of_flatArc
    hWo hFWo D.disc.contMDiff_extMap.contMDiffOn hinv hleft hright hγ'cd hγ'inj hγ'imm
    hrin hrio hγ'W hUarco hγ'U A T Z N
    ⟨by rw [hγ'₀]; exact hHit,hpT⟩ hTQ hAone hExitT (hVZ.mono_left hLsupV) (hLsupV.trans hVN)
  refine ⟨Φ,γ' 1,hExitNorm,hFWV ⟨_,hExitW,rfl⟩,hExitT,
    fun x hx => hΦout x (fun h => hx (hLsupV h)),hΦZ,hΦN,?_,?_⟩
  · simpa only [hγ'₀,SmoothCap4D.zeroSheetPush,zeroLocPush] using hΦp
  · simpa only [hγ'₀,SmoothCap4D.zeroSheetPush,zeroLocPush] using hΦint

/-- Apply the constructed push-down to an actual regular framed cap,
with its own complete attaching region held fixed, all protected points
fixed, and the full framing staying in the control set. Only the
specified crossing of the two zero sections is removed. -/
theorem SmoothCap4D.exists_pushDown_smoothCap_coreCrossing
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ,Euc4)) ∞ M]
    {K_D K_C : Set M} {b_D : FramedDiskBoundary M K_D} {b_C : FramedDiskBoundary M K_C}
    (D : SmoothCap4D b_D) (C : SmoothCap4D b_C)
    (V Z N : Set M) (hVo : IsOpen V) (hVN : V ⊆ N) (hVZ : Disjoint V Z)
    (hD_V : range D.disc.core ⊆ V) (hCN : range C.disc.framing ⊆ N)
    (hNK : Disjoint N K_C) (hBZ : range b_C.map ⊆ Z)
    (u₀ u_end : Euc2) (hu₀ : ‖u₀‖ < 1) (hu_end : ‖u_end‖ = 1)
    (hHit : D.zeroSheetPush u₀ ∈ range C.disc.core) (hEnd : D.zeroSheetPush u_end ∉ range C.disc.core)
    (hSingle₀ : ∀ v ∈ ClosedD2, D.zeroSheetPush u₀ = D.zeroSheetPush v → v = u₀)
    (hSelfFin : {u : Euc2 | u ∈ ClosedD2 ∧ ∃ v ∈ ClosedD2, v ≠ u ∧
      D.zeroSheetPush u = D.zeroSheetPush v}.Finite)
    (hCrossFin : {u : Euc2 | u ∈ ClosedD2 ∧ D.zeroSheetPush u ∈ range C.disc.core}.Finite) :
    ∃ (C' : SmoothCap4D b_C) (Φ : SmoothDiffeo4D M) (u_exit : Euc2),
      1 < ‖u_exit‖ ∧ D.zeroSheetPush u_exit ∈ V ∧ D.zeroSheetPush u_exit ∉ range D.disc.core ∧
      (∀ x ∉ V, Φ x = x) ∧ (∀ x ∈ Z, Φ x = x) ∧ MapsTo Φ N N ∧
      (∀ p : attachingRegion, C'.disc.framing p.1 = C.disc.framing p.1) ∧
      range C'.disc.framing = Φ '' range C.disc.framing ∧ range C'.disc.framing ⊆ N ∧
      range C'.disc.core = Φ '' range C.disc.core ∧
      Φ (D.zeroSheetPush u₀) = D.zeroSheetPush u_exit ∧
      range C'.disc.core ∩ range D.disc.core =
        (range C.disc.core ∩ range D.disc.core) \ {D.zeroSheetPush u₀} := by
  let : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  have hCclosed : IsClosed (range C.disc.core) := (isCompact_range C.disc.core.continuous).isClosed
  obtain ⟨Φ,u_exit,houtside,hExitV,hExitT,hΦout,hΦZ,hΦN,hΦmove,hΦint⟩ :=
    D.exists_pushDown_coreCrossing (range C.disc.core) V Z N hCclosed hVo hVN hVZ hD_V
      u₀ u_end hu₀ hu_end hHit hEnd hSingle₀ hSelfFin hCrossFin
  have hImgN : Φ '' range C.disc.framing ⊆ N := by
    rintro _ ⟨x,hx,rfl⟩
    exact hΦN (hCN hx)
  have hImgK : Disjoint (Φ '' range C.disc.framing) K_C := hNK.mono_left hImgN
  have hfix : ∀ p : attachingRegion, Φ (b_C.map p) = b_C.map p := fun p => hΦZ _ (hBZ ⟨p,rfl⟩)
  let C' := C.mapDiffeoRel Φ hImgK hfix
  have hImgs := C.mapDiffeoRel_image_eq Φ hImgK hfix
  have hFr : range C'.disc.framing = Φ '' range C.disc.framing := hImgs.1
  have hCo : range C'.disc.core = Φ '' range C.disc.core := hImgs.2
  refine ⟨C',Φ,u_exit,houtside,hExitV,hExitT,hΦout,hΦZ,hΦN,
    fun p => (C'.disc.agrees_boundary p).trans (C.disc.agrees_boundary p).symm,
    hFr,?_,hCo,hΦmove,?_⟩
  · rw [hFr]; exact hImgN
  · rw [hCo]; exact hΦint

end Poincare4DModern.Core

#print axioms Poincare4DModern.Core.SmoothCap4D.exists_zeroSheet_openChart
#print axioms Poincare4DModern.Core.SmoothCap4D.exists_pushDown_coreCrossing
#print axioms Poincare4DModern.Core.SmoothCap4D.exists_pushDown_smoothCap_coreCrossing
