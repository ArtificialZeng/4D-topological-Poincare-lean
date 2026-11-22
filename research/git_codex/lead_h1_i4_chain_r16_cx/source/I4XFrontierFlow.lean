import I4XStatements
import HLFMain
import H1NeatLevel
import H1I2CompactFrontier

noncomputable section
set_option autoImplicit false
open Set Function Filter Topology TopologicalSpace Metric
open scoped Manifold ContDiff
namespace Poincare4D.H1.Handle.I4X
open Section10Skeleton OriginalCountableMorseDecomposition ProperCobordism
open DifferentialGeometry.Topology NativeComparisonTransport

variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] {U : Opens P}
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

/-- One compact inward buffer and an ambient deformation respecting both side strata. -/
def FrontierPush (X : Set (W U)) : Prop :=
  ∃ (D : Set (W U)) (H : C(unitInterval × W U, W U)),
    IsCompact D ∧ D ⊆ X ∧ frontier X ⊆ interior (compactSide X ∪ D) ∧
    (∀ x, H (0, x) = x) ∧
    (∀ t, MapsTo (fun x => H (t, x)) X X) ∧
    (∀ t, EqOn (fun x => H (t, x)) id (compactSide X)) ∧
    (∀ t s, MapsTo (fun x => H (t, x)) (sideSet U s) (sideSet U s)) ∧
    (∀ t, MapsTo (fun x => H (t, x)) D D) ∧
    MapsTo (fun x => H (1, x)) D (frontier X)

private def displacement (c δ a : ℝ) : ℝ := max 0 (min (a - c) (c + 2 * δ - a))

private theorem displacement_nonneg (c δ a : ℝ) : 0 ≤ displacement c δ a := le_max_left _ _

private theorem displacement_le_width {c δ a : ℝ} (hδ : 0 < δ) :
    displacement c δ a ≤ δ := by
  apply max_le hδ.le
  by_cases ha : a ≤ c + δ
  · exact (min_le_left _ _).trans (by linarith)
  · exact (min_le_right _ _).trans (by linarith)

private theorem displacement_zero_of_le {c δ a : ℝ} (h : a ≤ c) :
    displacement c δ a = 0 :=
  max_eq_left ((min_le_left _ _).trans (sub_nonpos.mpr h))

private theorem displacement_zero_of_ge {c δ a : ℝ} (h : c + 2 * δ ≤ a) :
    displacement c δ a = 0 :=
  max_eq_left ((min_le_right _ _).trans (sub_nonpos.mpr h))

private theorem displacement_eq_of_mem {c δ a : ℝ} (ha : a ∈ Icc c (c + δ)) :
    displacement c δ a = a - c := by
  unfold displacement
  rw [min_eq_left (by linarith [ha.2]), max_eq_right (sub_nonneg.mpr ha.1)]

private theorem displacement_le_height {c δ a : ℝ} (h : c ≤ a) :
    displacement c δ a ≤ a - c :=
  max_le (sub_nonneg.mpr h) (min_le_left _ _)

private theorem exists_level_gap {Z : Type} [TopologicalSpace Z] (ρ : Z → ℝ)
    (hρ : Continuous ρ) (c : ℝ) {K : Set Z} (hK : IsCompact K)
    (haway : ∀ x ∈ K, ρ x ≠ c) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ x ∈ K, ε ≤ |ρ x - c| := by
  let S := (fun x => |ρ x - c|) '' K
  have hS : IsClosed S := (hK.image ((hρ.sub continuous_const).abs)).isClosed
  have h0 : (0 : ℝ) ∈ Sᶜ := by
    rintro ⟨x, hx, hval⟩
    apply haway x hx
    exact sub_eq_zero.mp (abs_eq_zero.mp hval)
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp (hS.isOpen_compl.mem_nhds h0)
  refine ⟨ε, hε, fun x hx => le_of_not_gt (fun hl => ?_)⟩
  have hm : |ρ x - c| ∈ Metric.ball 0 ε := by
    rwa [Metric.mem_ball, Real.dist_eq, sub_zero, abs_abs]
  exact hball hm ⟨x, hx, rfl⟩

private theorem path_stays_in_open {Z : Type} [TopologicalSpace Z] {G : Set Z}
    (hG : IsOpen G) (p : unitInterval → Z) (hp : Continuous p) (hstart : p 0 ∈ G)
    (havoid : ∀ t, p t ∉ frontier G) : ∀ t, p t ∈ G := by
  have heq : p ⁻¹' G = p ⁻¹' closure G := by
    ext t
    exact ⟨fun ht => subset_closure ht, fun ht => by
      by_contra hn
      exact havoid t (hG.frontier_eq.symm ▸ ⟨ht, hn⟩)⟩
  have hc : IsClopen (p ⁻¹' G) := ⟨heq ▸ isClosed_closure.preimage hp, hG.preimage hp⟩
  have huniv := hc.eq_univ ⟨(0 : unitInterval), hstart⟩
  intro t
  change t ∈ p ⁻¹' G
  rw [huniv]
  exact mem_univ _

omit [T2Space P] [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] in
private theorem frontierPush_of_box {X : Set (W U)} (N : NeatFrontier U X)
    {G Q : Set (W U)} (hG : IsOpen G) (hGc : IsCompact (closure G))
    (hF : frontier X ⊆ G) (hGQ : closure G ⊆ Q) {η : ℝ} (hη : 0 < η)
    (flow : HCLevelCollars N Q η) : FrontierPush X := by
  classical
  have hlevel := neatLevelTarget_holds U X N
  have hρ : Continuous N.ρ := N.smooth.continuous
  have hfclosed : IsCompact (frontier G) :=
    hGc.of_isClosed_subset isClosed_frontier frontier_subset_closure
  have haway : ∀ x ∈ frontier G, N.ρ x ≠ N.c := by
    intro x hx he
    have hxF : x ∈ frontier X := by rw [hlevel]; exact he
    have hxG := hF hxF
    exact (hG.frontier_eq ▸ hx).2 hxG
  obtain ⟨ε, hε, hgap⟩ := exists_level_gap N.ρ hρ N.c hfclosed haway
  let δ := min η ε / 4
  have hδ : 0 < δ := div_pos (lt_min hη hε) (by norm_num)
  have hδη : δ < η := by
    have := min_le_left η ε
    dsimp [δ]
    linarith
  have hδε : 2 * δ < ε := by
    have := min_le_right η ε
    dsimp [δ]
    linarith
  let time (p : unitInterval × W U) : ℝ :=
    -((p.1 : ℝ) * displacement N.c δ (N.ρ p.2))
  have htime (p : unitInterval × W U) : time p ∈ Ioo (-η) η := by
    have hp := mul_nonneg p.1.property.1 (displacement_nonneg N.c δ (N.ρ p.2))
    have hm : (p.1 : ℝ) * displacement N.c δ (N.ρ p.2) ≤ δ := by
      calc
        _ ≤ 1 * displacement N.c δ (N.ρ p.2) :=
          mul_le_mul_of_nonneg_right p.1.property.2 (displacement_nonneg _ _ _)
        _ ≤ δ := by rw [one_mul]; exact displacement_le_width hδ
    exact ⟨by dsimp [time]; linarith, by dsimp [time]; linarith⟩
  let Hfun (p : unitInterval × W U) :=
    if p.2 ∈ closure G then flow.fflow (p.2, time p) else p.2
  have htimeZero (t : unitInterval) {x : W U} (hx : x ∈ frontier G) : time (t, x) = 0 := by
    have hg := hgap x hx
    by_cases hp : N.ρ x ≤ N.c
    · simp [time, displacement_zero_of_le hp]
    · rw [abs_of_nonneg (sub_nonneg.mpr (le_of_not_ge hp))] at hg
      have hright : N.c + 2 * δ ≤ N.ρ x := by linarith
      simp [time, displacement_zero_of_ge hright]
  have hcont : Continuous Hfun := by
    let K : Set (unitInterval × W U) := Prod.snd ⁻¹' closure G
    let L : Set (unitInterval × W U) := Prod.snd ⁻¹' Gᶜ
    have hK : IsClosed K := isClosed_closure.preimage continuous_snd
    have hL : IsClosed L := hG.isClosed_compl.preimage continuous_snd
    have hcover : K ∪ L = univ := by
      apply eq_univ_iff_forall.mpr
      intro p
      by_cases hp : p.2 ∈ G
      · exact Or.inl (subset_closure hp)
      · exact Or.inr hp
    apply continuousOn_univ.mp
    rw [← hcover]
    apply ContinuousOn.union_of_isClosed _ _ hK hL
    · have hparam : Continuous (fun p : unitInterval × W U => (p.2, time p)) := by
        dsimp [time, displacement]
        fun_prop
      apply (flow.fflow_smooth.continuousOn.comp hparam.continuousOn
        (fun p hp => show (p.2, time p) ∈ Q ×ˢ Ioo (-η) η from ⟨hGQ hp, htime p⟩)).congr
      intro p hp
      exact ite_eq_left hp
    · apply continuous_snd.continuousOn.congr
      intro p hp
      by_cases hpc : p.2 ∈ closure G
      · have hfr : p.2 ∈ frontier G := hG.frontier_eq.symm ▸ ⟨hpc, hp⟩
        unfold Hfun
        have ht : time p = 0 := htimeZero p.1 hfr
        rw [ite_eq_left hpc, ht]
        exact flow.fflow_zero p.2 (hGQ hpc)
      · exact ite_eq_right hpc
  let H : C(unitInterval × W U, W U) := ⟨Hfun, hcont⟩
  let D : Set (W U) := closure G ∩ {x | N.ρ x ∈ Icc N.c (N.c + δ)}
  have hD : D ⊆ X := by
    intro x hx
    rw [N.eq]
    exact hx.2.1
  have hH0 (x : W U) : H (0, x) = x := by
    by_cases hx : x ∈ closure G
    · change Hfun (0, x) = x
      dsimp only [Hfun]
      rw [ite_eq_left hx]
      have ht : time (0, x) = 0 := by simp [time]
      rw [ht]
      exact flow.fflow_zero x (hGQ hx)
    · exact ite_eq_right hx
  have hHlevel (p : unitInterval × W U) (hp : p.2 ∈ closure G) :
      N.ρ (H p) = N.ρ p.2 + time p := by
    change N.ρ (Hfun p) = _
    dsimp only [Hfun]
    rw [ite_eq_left hp]
    exact flow.fflow_level p.2 (hGQ hp) (time p) (htime p)
  have hHstrata (t : unitInterval) (s : Side) :
      MapsTo (fun x => H (t, x)) (sideSet U s) (sideSet U s) := by
    intro x hx
    by_cases hxc : x ∈ closure G
    · change Hfun (t, x) ∈ sideSet U s
      dsimp only [Hfun]
      rw [ite_eq_left hxc]
      exact (flow.fflow_strata x (hGQ hxc) (time (t, x)) (htime (t, x)) s).2 hx
    · simpa only [H, ContinuousMap.coe_mk, Hfun, ite_eq_right hxc] using hx
  have hHX (t : unitInterval) : MapsTo (fun x => H (t, x)) X X := by
    intro x hx
    by_cases hxc : x ∈ closure G
    · have hρx : N.c ≤ N.ρ x := by rw [N.eq] at hx; exact hx
      rw [N.eq]
      change N.c ≤ N.ρ (H (t, x))
      rw [hHlevel (t, x) hxc]
      have ht : (t : ℝ) * displacement N.c δ (N.ρ x) ≤ N.ρ x - N.c := by
        calc
          _ ≤ 1 * displacement N.c δ (N.ρ x) :=
            mul_le_mul_of_nonneg_right t.property.2 (displacement_nonneg _ _ _)
          _ = _ := one_mul _
          _ ≤ _ := displacement_le_height hρx
      dsimp [time]
      linarith
    · simpa only [H, ContinuousMap.coe_mk, Hfun, ite_eq_right hxc] using hx
  have hHK (t : unitInterval) : EqOn (fun x => H (t, x)) id (compactSide X) := by
    intro x hx
    by_cases hxc : x ∈ closure G
    · have hstrict : {z | N.c < N.ρ z} ⊆ X := by
        intro z hz
        rw [N.eq]
        exact (show N.c < N.ρ z from hz).le
      have hρx : N.ρ x ≤ N.c := le_of_not_gt fun hlt =>
        hx (interior_maximal hstrict (isOpen_lt continuous_const hρ) hlt)
      change Hfun (t, x) = x
      dsimp only [Hfun]
      rw [ite_eq_left hxc]
      have ht : time (t, x) = 0 := by simp [time, displacement_zero_of_le hρx]
      rw [ht]
      exact flow.fflow_zero x (hGQ hxc)
    · exact ite_eq_right hxc
  have hDlevel {x : W U} (hx : x ∈ D) (t : unitInterval) :
      N.ρ (H (t, x)) ∈ Icc N.c (N.c + δ) := by
    have hm : H (t, x) ∈ X := hHX t (hD hx)
    rw [N.eq] at hm
    have hlower : N.c ≤ N.ρ (H (t, x)) := hm
    have hu := mul_nonneg t.property.1 (displacement_nonneg N.c δ (N.ρ x))
    refine ⟨hlower, ?_⟩
    rw [hHlevel (t, x) hx.1]
    dsimp [time]
    linarith [hx.2.2]
  have hHD (t : unitInterval) : MapsTo (fun x => H (t, x)) D D := by
    intro x hx
    have havoid (u : unitInterval) : H (u, x) ∉ frontier G := by
      intro hfr
      have hg := hgap _ hfr
      have hv := hDlevel hx u
      rw [abs_of_nonneg (sub_nonneg.mpr hv.1)] at hg
      linarith [hv.2]
    have hx' : x ∈ G := by
      by_contra hn
      apply havoid 0
      rw [hH0, hG.frontier_eq]
      exact ⟨hx.1, hn⟩
    have hstay := path_stays_in_open hG (fun u => H (u, x))
      (H.continuous.comp (continuous_id.prodMk continuous_const)) (by rw [hH0]; exact hx') havoid
    exact ⟨subset_closure (hstay t), hDlevel hx t⟩
  have hH1 : MapsTo (fun x => H (1, x)) D (frontier X) := by
    intro x hx
    rw [hlevel]
    change N.ρ (H (1, x)) = N.c
    rw [hHlevel (1, x) hx.1]
    change N.ρ x + -(1 * displacement N.c δ (N.ρ x)) = N.c
    rw [displacement_eq_of_mem hx.2]
    ring
  have hroom : frontier X ⊆ interior (compactSide X ∪ D) := by
    have hs : G ∩ {x | N.ρ x < N.c + δ} ⊆ compactSide X ∪ D := by
      intro x hx
      by_cases hxc : N.c ≤ N.ρ x
      · exact Or.inr ⟨subset_closure hx.1, hxc, hx.2.le⟩
      · apply Or.inl
        intro hi
        have hmem : x ∈ X := interior_subset hi
        rw [N.eq] at hmem
        exact hxc hmem
    intro x hx
    apply interior_maximal hs (hG.inter (isOpen_lt hρ continuous_const))
    have hxc : N.ρ x = N.c := by rw [hlevel] at hx; exact hx
    refine ⟨hF hx, ?_⟩
    change N.ρ x < N.c + δ
    linarith
  exact ⟨D, H, hGc.inter_right (isClosed_Icc.preimage hρ), hD, hroom,
    hH0, hHX, hHK, hHstrata, hHD, hH1⟩

/-- The compatible compact-level flow supplies a buffer for the actual neat frontier. -/
theorem frontierPush_of_compact (X : Set (W U)) (N : NeatFrontier U X)
    (hcompact : IsCompact (frontier X)) : FrontierPush X := by
  obtain ⟨Q, hQ, hFQ, η, hη, ⟨flow⟩⟩ :=
    hcCompactLevelCollarsTarget_holds X N _ hcompact N.frontier_subset
  have := nativeModel.locallyCompactSpace
  have : LocallyCompactSpace (W U) :=
    ChartedSpace.locallyCompactSpace (ModelProd Euclidean4 (EuclideanHalfSpace 1)) (W U)
  obtain ⟨G, hG, hFG, hGQ, hGc⟩ := exists_open_between_and_isCompact_closure hcompact hQ hFQ
  exact frontierPush_of_box N hG hGc hFG hGQ hη flow

theorem frontierPush_of_tail (R : OriginalRealization U) (X : Set (W U))
    (N : NeatFrontier U X) (h : ℕ) (hdeep : originalTail R h ⊆ X) :
    FrontierPush X :=
  frontierPush_of_compact X N (H1I2.frontier_compact_of_upper_tail R h hdeep)

end Poincare4D.H1.Handle.I4X
