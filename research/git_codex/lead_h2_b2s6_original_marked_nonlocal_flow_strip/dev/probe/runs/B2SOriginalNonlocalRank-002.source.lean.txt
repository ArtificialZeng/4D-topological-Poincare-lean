import B2SOriginalMarkedNonlocal

noncomputable section
set_option autoImplicit false

open Set Metric Filter Function Topology TopologicalSpace Manifold
open scoped Manifold ContDiff
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Morse

namespace Poincare4D.B2S
open ProperCobordism Section10Skeleton NativeComparisonTransport ProperMorseHandleCharts
open NativeRelativeCriticalSwap

attribute [local instance] finrank_real_complex_fact'
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

local notation "IR" => 𝓘(ℝ,ℝ)
local notation "IS" => (𝓡 1)
local notation "IC" => (ModelWithCorners.prod IR IS)
local notation "IW" => (ModelWithCorners.prod IR nativeModel)

variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P] {U : Opens P}
variable {Z : RelTriad U} {D : BoundaryData Z} {S : MorseState D} {p : W U}
  {Q : OriginalOldFlowbox S p} {R a b ε lo hi : ℝ}
  {B : NativeBirthHeight S Q.chart a (S.f p) b}
  {F : NativeBirthField B (Q.chart '' ball (0:E5) (R/4))}
  (G : BornDeeperIncomingFlow (ε := ε) F) {C : OriginalOldStrip F lo hi}
  (N : NativeBornTubeFlow F C.K)

local notation "hStart" => S.f p+(-R/2)
local notation "L" => bornOldExitTime B ε (-R/2)

omit [T2Space P] in
theorem NativeBornTubeFlow.old_level_uIcc {K : Set (W U)} (V : NativeBornTubeFlow F K)
    {x : W U} {s : ℝ}
    (hs : ∀ u ∈ uIcc 0 s, V.flow x u ∈ V.region ∩ nonlocalOldRegion F) :
    S.f (V.flow x s) = S.f x-s := by
  have positive (y : W U) (t : ℝ) (ht : 0 ≤ t)
      (h : ∀ u ∈ Icc 0 t, V.flow y u ∈ V.region ∩ nonlocalOldRegion F) :
      S.f (V.flow y t) = S.f y-t := by
    have hy := (h 0 ⟨le_rfl,ht⟩).2
    rw [V.zero] at hy
    have hh := V.level_of_stays ht (fun u hu => (h u hu).1)
    rw [nonlocalOldRegion_height (h t ⟨ht,le_rfl⟩).2,nonlocalOldRegion_height hy] at hh
    exact hh
  by_cases ht : 0 ≤ s
  · rw [uIcc_of_le ht] at hs
    exact positive x s ht hs
  · have hn : s ≤ 0 := (lt_of_not_ge ht).le
    rw [uIcc_comm,uIcc_of_le hn] at hs
    have hst (u : ℝ) (hu : u ∈ Icc 0 (-s)) : V.flow (V.flow x s) u ∈
        V.region ∩ nonlocalOldRegion F := by
      rw [← V.add]
      exact hs _ ⟨by linarith [hu.1],by linarith [hu.2]⟩
    have h := positive (V.flow x s) (-s) (neg_nonneg.mpr hn) hst
    rw [← V.add,neg_add_cancel,V.zero] at h
    linarith

theorem originalNonlocalCylinder_height_open (A : OriginalMarkedStripAdmission G C)
    (H : BornDeeperOutlet G) (hR : B.δ = R)
    (hε : 0 < ε) (hr : √(2*ε) < F.low.r₀) :
    ∃ η : ℝ, 0 < η ∧ ∀ s ∈ Ioo (-η) (hStart-lo+η), ∀ z : Circle,
      S.f (originalNonlocalCylinder G N (s,z)) = hStart-s := by
  let : CompactSpace Circle := isCompact_iff_compactSpace.mp (isCompact_sphere (0:ℂ) 1)
  let V := originalNonlocalCylinder G N ⁻¹' (N.region ∩ nonlocalOldRegion F)
  have hV : IsOpen V := (N.open_region.inter (isOpen_nonlocalOldRegion F)).preimage
    (originalNonlocalCylinder_smooth G N hε hr).continuous
  have htrace := originalNonlocalCylinder_confine G N A H hR
  have hsub : Icc 0 (hStart-lo) ×ˢ (univ : Set Circle) ⊆ V := by
    rintro ⟨s,z⟩ ⟨hs,_⟩
    exact ⟨N.tube_in (htrace s hs z).1,C.clear (htrace s hs z).1⟩
  obtain ⟨I,W,hI,_,hIT,hWU,hIW⟩ := generalized_tube_lemma isCompact_Icc isCompact_univ hV hsub
  have hpos : 0 < R := hR ▸ B.δ_pos
  have hT : 0 ≤ hStart-lo := by linarith [A.lower]
  obtain ⟨η,hη,hηI⟩ := originalOld_interval_thicken hT hI hIT
  have h0 : (0:ℝ) ∈ Ioo (-η) (hStart-lo+η) := ⟨by linarith,by linarith⟩
  refine ⟨η,hη,fun s hs z => ?_⟩
  have h := N.old_level_uIcc (x := bornDeeperExit G z) (s := s) (fun u hu =>
    hIW (show (u,z) ∈ I ×ˢ W from
      ⟨hηI (ordConnected_Ioo.uIcc_subset h0 hs hu),hWU (mem_univ _)⟩))
  have hmark := (htrace 0 ⟨le_rfl,hT⟩ z).2
  rw [originalNonlocalCylinder_zero G N,sub_zero] at hmark
  rw [hmark] at h
  exact h

omit [T2Space P] in
theorem originalNonlocalMark_rank (hε : 0 < ε) (hr : √(2*ε) < F.low.r₀)
    (s : ℝ) (z : Circle) :
    Injective (mfderiv IS nativeModel (fun w : Circle => originalNonlocalCylinder G N (s,w)) z) := by
  let k : Circle → W U := fun w => originalNonlocalCylinder G N (s,w)
  let back : W U → W U := fun x => G.flow (N.flow x (-s)) (-L)
  have hk : ContMDiff IS nativeModel ∞ k :=
    (originalNonlocalCylinder_smooth G N hε hr).comp (contMDiff_const.prodMk contMDiff_id)
  have hb : ContMDiff nativeModel nativeModel ∞ back :=
    G.smooth.comp (contMDiff_const.prodMk (N.smooth.comp (contMDiff_const.prodMk contMDiff_id)))
  have he : back ∘ k = bornAttachingCircle F ε := by
    funext w
    change G.flow (N.flow (N.flow (G.flow (bornAttachingCircle F ε w) L) s) (-s)) (-L) = _
    rw [← N.add,neg_add_cancel,N.zero,← G.add,neg_add_cancel,G.zero]
  have hd := mfderiv_comp z ((hb (k z)).mdifferentiableAt (by simp))
    ((hk z).mdifferentiableAt (by simp))
  rw [he] at hd
  intro u v huv
  apply bornAttachingCircle_rank F hε hr z
  exact (DFunLike.congr_fun hd u).trans ((congrArg _ huv).trans (DFunLike.congr_fun hd v).symm)

theorem originalNonlocalCylinder_rank (A : OriginalMarkedStripAdmission G C)
    (H : BornDeeperOutlet G) (hR : B.δ = R)
    (hε : 0 < ε) (hr : √(2*ε) < F.low.r₀)
    {q : ℝ × Circle} (hq : q.1 ∈ Icc 0 (hStart-lo)) :
    Injective (mfderiv IC nativeModel (originalNonlocalCylinder G N) q) := by
  obtain ⟨η,hη,hheight⟩ := originalNonlocalCylinder_height_open G N A H hR hε hr
  let read : W U → ℝ × W U := fun x => (hStart-S.f x,N.flow x (S.f x-hStart))
  have hread : ContMDiff nativeModel IW ∞ read :=
    (contMDiff_const.sub S.smooth).prodMk
      (N.smooth.comp ((S.smooth.sub contMDiff_const).prodMk contMDiff_id))
  let V := Ioo (-η) (hStart-lo+η) ×ˢ (univ : Set Circle)
  have hV : IsOpen V := isOpen_Ioo.prod isOpen_univ
  have hqV : q ∈ V := ⟨⟨by linarith [hq.1],by linarith [hq.2]⟩,mem_univ _⟩
  have he : read ∘ originalNonlocalCylinder G N =ᶠ[𝓝 q] Prod.map id (bornDeeperExit G) := by
    filter_upwards [hV.mem_nhds hqV] with v hv
    rcases v with ⟨s,z⟩
    have hh := hheight s hv.1 z
    change (hStart-S.f (originalNonlocalCylinder G N (s,z)),
      N.flow (originalNonlocalCylinder G N (s,z))
        (S.f (originalNonlocalCylinder G N (s,z))-hStart)) = (s,bornDeeperExit G z)
    rw [hh,show hStart-(hStart-s)=s by ring,show hStart-s-hStart = -s by ring]
    change (s,N.flow (N.flow (bornDeeperExit G z) s) (-s)) = (s,bornDeeperExit G z)
    rw [← N.add,neg_add_cancel,N.zero]
  have hc := ((originalNonlocalCylinder_smooth G N hε hr) q).mdifferentiableAt (by simp)
  have hd := mfderiv_comp q ((hread (originalNonlocalCylinder G N q)).mdifferentiableAt (by simp)) hc
  have hh := he.mfderiv_eq (I := IC) (I' := IW)
  have hm : ContMDiff IS nativeModel ∞ (bornDeeperExit G) :=
    (bornFlowCylinder_smooth G hε hr).comp (contMDiff_const.prodMk contMDiff_id)
  have hmk : Injective (mfderiv IS nativeModel (bornDeeperExit G) q.2) := by
    have h := originalNonlocalMark_rank G N hε hr 0 q.2
    have he : (fun w : Circle => originalNonlocalCylinder G N (0,w)) = bornDeeperExit G :=
      funext (originalNonlocalCylinder_zero G N)
    rw [he] at h
    exact h
  have hi : Injective (mfderiv IC IW (Prod.map id (bornDeeperExit G)) q) := by
    rw [mfderiv_prodMap mdifferentiableAt_id ((hm q.2).mdifferentiableAt (by simp)),mfderiv_id]
    intro u v huv
    have ht := congrArg (fun y : TangentSpace IW (q.1,bornDeeperExit G q.2) => y.1) huv
    change u.1 = v.1 at ht
    have hspace := congrArg (fun y : TangentSpace IW (q.1,bornDeeperExit G q.2) => y.2) huv
    exact Prod.ext ht (hmk hspace)
  intro u v huv
  apply hi
  exact (DFunLike.congr_fun hh u).symm.trans
    ((DFunLike.congr_fun hd u).trans ((congrArg _ huv).trans
      ((DFunLike.congr_fun hd v).symm.trans (DFunLike.congr_fun hh v))))

theorem originalNonlocalMark_injective (hε : 0 < ε) (hr : √(2*ε) < F.low.r₀)
    (s : ℝ) : Injective (fun z : Circle => originalNonlocalCylinder G N (s,z)) := by
  intro z w h
  have hh := congrArg (fun x => N.flow x (-s)) h
  change N.flow (N.flow (bornDeeperExit G z) s) (-s) =
    N.flow (N.flow (bornDeeperExit G w) s) (-s) at hh
  rw [← N.add,← N.add,neg_add_cancel,N.zero,N.zero] at hh
  exact bornDeeperFlow_time_injective G hε hr L hh

theorem originalNonlocalCylinder_closedEmbedding (A : OriginalMarkedStripAdmission G C)
    (H : BornDeeperOutlet G) (hR : B.δ = R)
    (hε : 0 < ε) (hr : √(2*ε) < F.low.r₀) :
    IsClosedEmbedding (fun q : (Icc 0 (hStart-lo) ×ˢ (univ : Set Circle)) =>
      originalNonlocalCylinder G N q.val) := by
  let : CompactSpace Circle := isCompact_iff_compactSpace.mp (isCompact_sphere (0:ℂ) 1)
  let T := Icc 0 (hStart-lo) ×ˢ (univ : Set Circle)
  let : CompactSpace T := isCompact_iff_compactSpace.mp (isCompact_Icc.prod isCompact_univ)
  have hs := (originalNonlocalCylinder_smooth G N hε hr).continuous.continuousOn (s := T)
  have hc := originalNonlocalCylinder_confine G N A H hR
  apply hs.domRestrict.isClosedEmbedding
  intro u v he
  have hh := congrArg S.f he
  change S.f (originalNonlocalCylinder G N (u.val.1,u.val.2)) =
    S.f (originalNonlocalCylinder G N (v.val.1,v.val.2)) at hh
  rw [(hc _ u.property.1 _).2,(hc _ v.property.1 _).2] at hh
  have ht : u.val.1 = v.val.1 := by linarith
  refine Subtype.ext (Prod.ext ht ?_)
  change originalNonlocalCylinder G N (u.val.1,u.val.2) =
    originalNonlocalCylinder G N (v.val.1,v.val.2) at he
  rw [← ht] at he
  exact originalNonlocalMark_injective G N hε hr _ he

end Poincare4D.B2S
