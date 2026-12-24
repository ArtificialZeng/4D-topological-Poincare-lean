import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxAstraV3B_02E_DisjointSelectedCrossingRooms4D

set_option maxSynthPendingDepth 3

noncomputable section


/-! Exact two-plane charts for the source of every selected finger. A single
construction treats real self intersections and intersections of distinct caps.
All sheets outside the two indicated parameter neighbourhoods are removed
from the chart by compactness and local finiteness. -/
set_option autoImplicit false
set_option maxHeartbeats 600000
noncomputable section
namespace Poincare4DModern.Core
open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical

private theorem isClosed_guard {X : Type} [TopologicalSpace X] (e : Prop) {s : Set X} (hs : IsClosed s) :
    IsClosed {x | e → x ∈ s} := by
  by_cases he : e
  · simpa [he] using hs
  · simp [he]

variable {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ,Euc4)) ∞ M]
  {Idx : Type} {Kobs : Set M} {b : Idx → FramedDiskBoundary M Kobs}
  {C₀ : ∀ x, SmoothCap4D (b x)} {orient : SmoothOrientation4D M}
  {Zo : Set M} {Zc : Idx → Set M}
  {G : Extra05EGenericCapFamily b C₀ orient Zo Zc}

/-- The actual selected crossing has a controlled chart inside any prescribed
open room containing it. In its closed ball of radius four, the complete union
of cap cores is exactly the two modeled planes. Plane patches can be
prescribed to lie in arbitrary small parameter balls around the two preimages. -/
theorem cdxAstraV3B_actual_selected_clean_chart (Sel : Extra05EPunctureSelection G)
    (x : Idx) (u : Sel.P x) {r : M → HalfLine} (hr : Continuous r) (δ : ControlRadius)
    {K : Set M} (hK : IsClosed K) (hpK : (G.C x).disc.core u.1 ∉ K)
    (a₀ a₁ : ℝ) (h₀ : 0 < a₀) (h₁ : 0 < a₁) :
    let y := (Sel.partner x u).1
    let v := (Sel.partner x u).2
    let A := discCoreMap4D (G.C x).disc '' (Metric.ball u.1.1 a₀ ∩ OpenD2)
    let B := discCoreMap4D (G.C y).disc '' (Metric.ball v.1 a₁ ∩ OpenD2)
    ∃ T : SmoothTransverseChart r δ K A B ((G.C x).disc.core u.1),
      (∀ z ∈ Metric.closedBall (0:Euc4) 4, T.chart.scaledEmbed z ∈
        (⋃ w : Idx, Set.range (G.C w).disc.core) ↔ z ∈ PlaneA ∪ PlaneB) ∧
      (∀ z ∈ Metric.closedBall (0:Euc4) 4, z ∈ PlaneA → T.chart.scaledEmbed z ∈ A) ∧
      (∀ z ∈ Metric.closedBall (0:Euc4) 4, z ∈ PlaneB → T.chart.scaledEmbed z ∈ B) := by
  classical
  intro y v A B
  let f (i : Idx) := discCoreMap4D (G.C i).disc
  let p := (G.C x).disc.core u.1
  let Obs := ⋃ w : Idx, Set.range (G.C w).disc.core
  have hFu : f x u.1.1 = p := discCoreMap4D_eq_core _ _
  have hFv : f y v.1 = p := (discCoreMap4D_eq_core _ _).trans (Sel.partner_hit x u).symm
  have hEq := hFu.trans hFv.symm
  have hTr := (manifoldTransverseSign4D_ne_zero_iff_transverse orient hEq).mp (Sel.partner_transv x u)
  have hInnerU : u.1.1 ∈ OpenD2 := mem_ball_zero_iff.mpr ((Sel.P_lt_rcol x u.1 u.2).trans (G.hr_col x).2)
  have hInnerV : v.1 ∈ OpenD2 := mem_ball_zero_iff.mpr ((Sel.partner_lt_rcol x u).trans (G.hr_col y).2)
  let _ : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall (0:Euc2) 1)
  have hObs (ρ : ℝ) (hρ : 0 < ρ) : ∃ Rest : Set M, IsClosed Rest ∧ p ∉ Rest ∧
      Obs ⊆ Rest ∪ f x '' Metric.ball u.1.1 ρ ∪ f y '' Metric.ball v.1 ρ := by
    let far (w : Idx) : Set ClosedD2 :=
      {q | (w = x → ρ ≤ dist q.1 u.1.1) ∧ (w = y → ρ ≤ dist q.1 v.1)}
    let R (w : Idx) := (G.C w).disc.core '' far w
    have hclosed (w : Idx) : IsClosed (far w) := by
      exact (isClosed_guard (w = x) (s := {q : ClosedD2 | ρ ≤ dist q.1 u.1.1})
        (isClosed_le continuous_const (continuous_subtype_val.dist continuous_const))).inter
        (isClosed_guard (w = y) (s := {q : ClosedD2 | ρ ≤ dist q.1 v.1})
          (isClosed_le continuous_const (continuous_subtype_val.dist continuous_const)))
    have hlf : LocallyFinite R := G.lf.subset fun w =>
      (image_subset_range _ _).trans (G.C w).disc.range_core_subset
    refine ⟨⋃ w, R w,hlf.isClosed_iUnion (fun w => ((hclosed w).isCompact.image (G.C w).disc.core.continuous).isClosed),?_,?_⟩
    · intro hp
      obtain ⟨w,q,hfar,hq⟩ := mem_iUnion.mp hp
      have h := Sel.partner_unique x u w q ((Sel.partner_hit x u).symm.trans hq.symm)
      rcases h with h | h
      · have hw : w = x := congrArg Prod.fst h
        have hq' : q = u.1 := congrArg Prod.snd h
        exact (not_le_of_gt hρ) (by simpa [hq'] using hfar.1 hw)
      · have hw : w = y := congrArg Prod.fst h
        have hq' : q = v := congrArg Prod.snd h
        exact (not_le_of_gt hρ) (by simpa [hq'] using hfar.2 hw)
    · intro z hz
      obtain ⟨w,q,rfl⟩ := mem_iUnion.mp hz
      by_cases hx : w = x ∧ dist q.1 u.1.1 < ρ
      · obtain ⟨rfl,hq⟩ := hx
        exact Or.inl (Or.inr ⟨q.1,hq,discCoreMap4D_eq_core _ _⟩)
      by_cases hy : w = y ∧ dist q.1 v.1 < ρ
      · obtain ⟨rfl,hq⟩ := hy
        exact Or.inr ⟨q.1,hq,discCoreMap4D_eq_core _ _⟩
      exact Or.inl (Or.inl (mem_iUnion.mpr ⟨w,q,⟨fun he => le_of_not_gt (fun h => hx ⟨he,h⟩),
        fun he => le_of_not_gt (fun h => hy ⟨he,h⟩)⟩,rfl⟩))
  obtain ⟨T,hAll,hA,hB⟩ := swarmW05_exists_cleanTransverseChart hr δ hK
    (swarmW03_contMDiff_discCoreMap4D (G.C x).disc) (swarmW03_contMDiff_discCoreMap4D (G.C y).disc)
    (isOpen_ball.inter isOpen_ball) (isOpen_ball.inter isOpen_ball)
    ⟨mem_ball_self h₀,hInnerU⟩ ⟨mem_ball_self h₁,hInnerV⟩ hEq hFu hpK hTr hObs
  have hsub (w : Idx) {V : Set Euc2} (hV : V ⊆ OpenD2) : f w '' V ⊆ Obs := by
    rintro _ ⟨z,hz,rfl⟩
    let q : ClosedD2 := ⟨z,Metric.ball_subset_closedBall (hV hz)⟩
    exact mem_iUnion.mpr ⟨w,q,(discCoreMap4D_eq_core _ q).symm⟩
  refine ⟨T,fun z hz => ⟨hAll z hz,?_⟩,hA,hB⟩
  rintro (ha | hb)
  · exact hsub x inter_subset_right (hA z hz ha)
  · exact hsub y inter_subset_right (hB z hz hb)

/-- Choose the charts simultaneously around all selected double points. Their
closed image balls form a locally finite, pairwise disjoint family, and the
only core parameters over each image ball lie on the two designated sheets. -/
theorem cdxAstraV3B_simultaneous_selected_clean_charts
    (Sel : Extra05EPunctureSelection G) {r : M → HalfLine} (hr : Continuous r)
    (δ : ControlRadius) (a b' : S2BPuncIdx Sel → ℝ)
    (ha : ∀ p, 0 < a p) (hb : ∀ p, 0 < b' p)
    (W : S2BPuncIdx Sel → Set M) (hW : ∀ p, IsOpen (W p))
    (hWmem : ∀ p, (G.C p.1).disc.core p.2.1 ∈ W p) :
    let A := fun p : S2BPuncIdx Sel =>
      discCoreMap4D (G.C p.1).disc '' (ball p.2.1.1 (a p) ∩ OpenD2)
    let B := fun p : S2BPuncIdx Sel =>
      discCoreMap4D (G.C (Sel.partner p.1 p.2).1).disc ''
        (ball (Sel.partner p.1 p.2).2.1 (b' p) ∩ OpenD2)
    ∃ T : ∀ p : S2BPuncIdx Sel, SmoothTransverseChart r δ (W p)ᶜ (A p) (B p)
          ((G.C p.1).disc.core p.2.1),
      LocallyFinite (fun p => (T p).chart.imgBall) ∧
      Pairwise (fun p q => Disjoint (T p).chart.imgBall (T q).chart.imgBall) ∧
      (∀ p i (q : ClosedD2), (G.C i).disc.core q ∈ (T p).chart.imgBall →
        (i = p.1 ∧ q.1 ∈ ball p.2.1.1 (a p)) ∨
        (i = (Sel.partner p.1 p.2).1 ∧ q.1 ∈ ball (Sel.partner p.1 p.2).2.1 (b' p))) ∧
      ∀ p z, z ∈ closedBall (0 : Euc4) 4 →
        ((T p).chart.scaledEmbed z ∈ (⋃ i, range (G.C i).disc.core) ↔ z ∈ PlaneA ∪ PlaneB) ∧
        (z ∈ PlaneA → (T p).chart.scaledEmbed z ∈ A p) ∧
        (z ∈ PlaneB → (T p).chart.scaledEmbed z ∈ B p) := by
  classical
  intro A B
  obtain ⟨V, hV, hcover, hlf⟩ := exists_locallyFinite_open_expansion _ G.lf
  obtain ⟨U, hU, hmem, hsub, hpair, hsheets⟩ :=
    cdxAstraV3B_disjoint_selected_crossing_rooms Sel a b' ha hb
      (fun p => W p ∩ V p.1) (fun p => (hW p).inter (hV p.1))
      (fun p => ⟨hWmem p, hcover p.1 ((G.C p.1).disc.range_core_subset ⟨_, rfl⟩)⟩)
  have hroom (p : S2BPuncIdx Sel) := cdxAstraV3B_actual_selected_clean_chart
    Sel p.1 p.2 hr δ (hU p).isClosed_compl (not_not.mpr (hmem p)) (a p) (b' p) (ha p) (hb p)
  choose T hplanes hA hB using hroom
  have hTU (p) : (T p).chart.imgBall ⊆ U p := fun z hz => by
    by_contra h
    exact Set.disjoint_left.mp (T p).chart.disjoint_K hz h
  let T' (p : S2BPuncIdx Sel) := (T p).monoSheets
    (compl_subset_compl.mpr ((hsub p).trans inter_subset_left)) (Subset.rfl) (Subset.rfl)
  refine ⟨T', ?_, fun p q hpq => (hpair hpq).mono (hTU p) (hTU q),
    fun p i q hq => hsheets p i q (hTU p hq),
    fun p z hz => ⟨hplanes p z hz, hA p z hz, hB p z hz⟩⟩
  intro z
  obtain ⟨N, hN, hfin⟩ := hlf z
  refine ⟨N, hN, (hfin.sigma (t := fun i => (univ : Set (Sel.P i)))
    (fun _ _ => Set.toFinite _)).subset ?_⟩
  rintro ⟨i, u⟩ ⟨w, hw, hwN⟩
  exact ⟨⟨w, ((hsub ⟨i, u⟩) (hTU ⟨i, u⟩ hw)).2, hwN⟩, mem_univ _⟩

#print axioms cdxAstraV3B_simultaneous_selected_clean_charts
#print axioms cdxAstraV3B_actual_selected_clean_chart
end Poincare4DModern.Core
