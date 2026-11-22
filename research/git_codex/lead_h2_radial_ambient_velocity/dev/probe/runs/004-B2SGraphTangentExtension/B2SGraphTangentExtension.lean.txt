import DifferentialGeometry.Topology.Embedding.Retraction
import DifferentialGeometry.Topology.Manifold.OpenSubtypeDiffeomorph
import Mathlib.Geometry.Manifold.PartitionOfUnity

noncomputable section
set_option autoImplicit false

open Set Function Filter Topology Manifold Bundle
open scoped ContDiff Manifold

namespace Poincare4D.B2S

variable {E F H G M N : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [TopologicalSpace H] [TopologicalSpace G]
  [TopologicalSpace M] [ChartedSpace H M]
  [TopologicalSpace N] [ChartedSpace G N]
  {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ F G}
  [I.Boundaryless] [J.Boundaryless] [IsManifold J ∞ N]

/-- Use the local smooth retraction and a common tangent trivialization
to match the prescribed fibre at every graph point in one open set. -/
private theorem exists_local_graph_tangent_extension
    {g : M → N} (hg : IsSmoothEmbedding I J ∞ g)
    (w : (p : M) → TangentSpace J (g p))
    (hw : ContMDiff I J.tangent ∞ (fun p => (⟨g p, w p⟩ : TangentBundle J N)))
    (p : M) :
    ∃ (W : Set N) (s : (q : N) → TangentSpace J q),
      IsOpen W ∧ g p ∈ W ∧
      ContMDiffOn J J.tangent ∞ (fun q => (⟨q, s q⟩ : TangentBundle J N)) W ∧
      ∀ y, g y ∈ W → s (g y) = w y := by
  obtain ⟨U, hpU, ρ, hρ, _, hρread⟩ := hg.exists_contMDiff_local_retraction p
  let hU : Nonempty U := ⟨⟨g p, hpU⟩⟩
  let a := DifferentialGeometry.Manifold.openSubtypePartialDiffeomorph J U hU
  let b : N → M := ρ ∘ a.symm
  have htarget : a.target = (U : Set N) :=
    DifferentialGeometry.Manifold.openSubtypePartialDiffeomorph_target J U hU
  have hb : ContMDiffOn J I ∞ b (U : Set N) := by
    rw [← htarget]
    exact hρ.comp_contMDiffOn a.symm.contMDiffOn
  have hread (y : M) (hy : g y ∈ U) : b (g y) = y := by
    change ρ (a.symm (g y)) = y
    rw [DifferentialGeometry.Manifold.openSubtypePartialDiffeomorph_symm_apply J U hU hy]
    exact hρread y hy
  let e := trivializationAt F (TangentSpace J) (g p)
  have hpB : g p ∈ e.baseSet := FiberBundle.mem_baseSet_trivializationAt' (g p)
  let U' : Set N := (U : Set N) ∩ e.baseSet
  let W : Set N := U' ∩ (g ∘ b) ⁻¹' e.baseSet
  have hU' : IsOpen U' := U.isOpen.inter e.open_baseSet
  have hgb : ContMDiffOn J J ∞ (g ∘ b) (U : Set N) := hg.contMDiff.comp_contMDiffOn hb
  have hW : IsOpen W :=
    (hgb.continuousOn.mono inter_subset_left).isOpen_inter_preimage hU' e.open_baseSet
  have hpW : g p ∈ W := by
    refine ⟨⟨hpU, hpB⟩, ?_⟩
    change g (b (g p)) ∈ e.baseSet
    rw [hread p hpU]
    exact hpB
  let w' : N → TangentBundle J N := fun q => ⟨g (b q), w (b q)⟩
  have hw' : ContMDiffOn J J.tangent ∞ w' W :=
    (hw.comp_contMDiffOn hb).mono (fun _ hq => hq.1.1)
  have hw'e : MapsTo w' W e.source := fun _ hq => e.mem_source.mpr hq.2
  let v : N → F := fun q => (e (w' q)).2
  have hv : ContMDiffOn J 𝓘(ℝ,F) ∞ v W := ((e.contMDiffOn_iff hw'e).mp hw').2
  let s : (q : N) → TangentSpace J q := fun q => e.symm q (v q)
  have hse : MapsTo (fun q => (⟨q, s q⟩ : TangentBundle J N)) W e.source :=
    fun _ hq => e.mem_source.mpr hq.1.2
  refine ⟨W, s, hW, hpW, ?_, ?_⟩
  · apply (e.contMDiffOn_iff hse).mpr
    refine ⟨contMDiffOn_id, hv.congr ?_⟩
    intro q hq
    have he := congrArg Prod.snd (e.apply_mk_symm hq.1.2 (v q))
    exact he
  · intro y hy
    have he : w' (g y) = (⟨g y, w y⟩ : TangentBundle J N) := by
      dsimp only [w']
      rw [hread y hy.1.1]
    change e.symm (g y) (e (w' (g y))).2 = w y
    rw [he, e.symm_apply_apply_mk hy.1.2]

/-- A smooth tangent field prescribed along an embedded compact trace extends
to a smooth ambient tangent field, vanishing outside a compact set in the
specified open region. -/
theorem exists_supported_graph_tangent_extension
    [FiniteDimensional ℝ F] [T2Space N] [SigmaCompactSpace N]
    {g : M → N} (hg : IsSmoothEmbedding I J ∞ g)
    (w : (p : M) → TangentSpace J (g p))
    (hw : ContMDiff I J.tangent ∞ (fun p => (⟨g p, w p⟩ : TangentBundle J N)))
    {S : Set M} (hS : IsCompact S) {O : Set N} (hO : IsOpen O) (hSO : g '' S ⊆ O) :
    ∃ (X : (q : N) → TangentSpace J q) (K : Set N),
      ContMDiff J J.tangent ∞ (fun q => (⟨q, X q⟩ : TangentBundle J N)) ∧
      IsCompact K ∧ K ⊆ O ∧
      (∀ q ∉ K, X q = 0) ∧ (∀ p ∈ S, X (g p) = w p) := by
  let C (q : N) : Set (TangentSpace J q) :=
    {v | ∀ p ∈ S, g p = q →
      (⟨q, v⟩ : TangentBundle J N) = (⟨g p, w p⟩ : TangentBundle J N)}
  have hC : ∀ q, Convex ℝ (C q) := by
    intro q v hv u hu a b _ _ hab p hp he
    subst q
    have hv' := TotalSpace.mk_injective (g p) (hv p hp rfl)
    have hu' := TotalSpace.mk_injective (g p) (hu p hp rfl)
    rw [hv', hu', ← add_smul, hab, one_smul]
  have hSg : IsCompact (g '' S) := hS.image hg.contMDiff.continuous
  have hloc (q : N) : ∃ U ∈ 𝓝 q, ∃ s : (y : N) → TangentSpace J y,
      ContMDiffOn J J.tangent ∞ (fun y => (⟨y, s y⟩ : TangentBundle J N)) U ∧
      ∀ y ∈ U, s y ∈ C y := by
    by_cases hq : q ∈ g '' S
    · obtain ⟨p, _, rfl⟩ := hq
      obtain ⟨W, s, hW, hpW, hs, hread⟩ := exists_local_graph_tangent_extension hg w hw p
      refine ⟨W, hW.mem_nhds hpW, s, hs, ?_⟩
      intro y hy z _ hz
      subst y
      rw [hread z hy]
    · refine ⟨(g '' S)ᶜ, hSg.isClosed.isOpen_compl.mem_nhds hq, fun _ => 0,
        (Bundle.contMDiff_zeroSection ℝ (TangentSpace J)).contMDiffOn, ?_⟩
      intro y hy p hp he
      exact (hy (he ▸ mem_image_of_mem g hp)).elim
  obtain ⟨Y, hY⟩ := exists_contMDiffSection_forall_mem_convex_of_local J
    (n := (⊤ : ℕ∞)) (F_fiber := F) (TangentSpace J) C hC hloc
  let : LocallyCompactSpace G := J.locallyCompactSpace
  let : LocallyCompactSpace N := ChartedSpace.locallyCompactSpace G N
  obtain ⟨K, hK, _, htrace, hKO⟩ := exists_compact_closed_between hSg hO hSO
  obtain ⟨χ, hχ0, hχ1, _⟩ := exists_contMDiffMap_zero_one_of_isClosed J
    (n := (⊤ : ℕ∞)) isOpen_interior.isClosed_compl hSg.isClosed
      (disjoint_left.mpr fun q hq hq' => hq (htrace hq'))
  refine ⟨fun q => χ q • Y q, K, χ.contMDiff.smul_section Y.contMDiff, hK, hKO, ?_, ?_⟩
  · intro q hq
    have hz : χ q = 0 := hχ0 (fun h => hq (interior_subset h))
    change χ q • Y q = 0
    rw [hz, zero_smul]
  · intro p hp
    have hy := TotalSpace.mk_injective (g p) (hY (g p) p hp rfl)
    have hχ : χ (g p) = 1 := hχ1 (mem_image_of_mem g hp)
    change χ (g p) • Y (g p) = w p
    rw [hχ, one_smul]
    exact hy

end Poincare4D.B2S
