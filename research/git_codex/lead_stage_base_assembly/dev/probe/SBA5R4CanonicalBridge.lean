import SBA5R4CanonicalParams
noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false
open Set
open scoped Manifold ContDiff
namespace Poincare4D.SBA5.R4
open ParentCollarLead SmoothStageLead
open GlobalSelfPlumbing (Ambient)
open InteriorHalfSpace (E4 modelChart)
open GlobalPlumbingInteriorAtlas (ambientEquiv)
open ThreeStageSmoothAtlas (expMap logMap modelChart_val contDiff_expMap contDiffOn_logMap)
variable {n : ℕ} {sign : Fin n → Bool} {k : Fin n} {N : ℕ}

theorem rawParentChart_canonical_compat (P : ParentCollarR2 sign k N) (τ : ℝ)
    (b : Option (FiniteKinkPorts.Label n)) : Compat (rawParentChart P τ) ((SBase.blockPatch sign b).half) := by
  let e := rawParentChart P τ
  let A := SBase.blockPatch sign b
  let c := fun q : negWindow (ExplicitFiniteGeneratorTubes.radius sign k) P.ε τ => P.G q
  obtain ⟨hf,hb⟩ := P.smooth_neg τ b
  apply compatOn_to_groupoid e A.half c A.map hf hb parentParamsE
    (fun y => ambientEquiv.symm (logMap y)) (fun q => expMap (ambientEquiv q)) parentCoords
  · intro y hy
    exact contDiff_parentParamsE.contDiffAt
  · intro y hy
    have hu := hy.1
    rw [OpenPartialHomeomorph.trans_source,OpenPartialHomeomorph.symm_source] at hu
    have hv : ((𝓡∂ 4).symm y).val = y := (𝓡∂ 4).right_inv hy.2
    have hpos : 0 < y 0 := by rw [← hv]; exact A.half_target_pos hu.1
    have hopen : IsOpen {y : E4 | 0 < y 0} := isOpen_lt continuous_const (by fun_prop)
    exact ambientEquiv.symm.contDiff.contDiffAt.comp y (contDiffOn_logMap.contDiffAt (hopen.mem_nhds hpos))
  · intro q
    exact (contDiff_expMap.comp ambientEquiv.contDiff).contDiffAt
  · intro p
    exact contDiff_parentCoords.contDiffAt
  · intro y hy
    have hu := hy.1
    rw [OpenPartialHomeomorph.trans_source,OpenPartialHomeomorph.symm_source] at hu
    obtain ⟨q,r,hq,hr,hcoords,hcan⟩ := raw_parent_canonical_overlap P τ b _ (e.map_target hu.1) hu.2
    have hv : ((𝓡∂ 4).symm y).val = y := (𝓡∂ 4).right_inv hy.2
    have hcy : y = parentCoords q.val := by
      rw [← hv,← e.right_inv hu.1]
      exact hcoords
    refine ⟨q,r,?_,hq.trans hr.symm,?_⟩
    · rw [hcy,parentParamsE_coords]
    · change (A.half (e.symm ((𝓡∂ 4).symm y))).val = _
      rw [hcan,modelChart_val]
  · intro y hy
    have hu := hy.1
    rw [OpenPartialHomeomorph.trans_source,OpenPartialHomeomorph.symm_source] at hu
    obtain ⟨q,r,hq,hr,hcoords,hcan⟩ := raw_parent_canonical_overlap P τ b _ hu.2 (A.half.map_target hu.1)
    have hv : ((𝓡∂ 4).symm y).val = y := (𝓡∂ 4).right_inv hy.2
    have hcy : y = expMap (ambientEquiv r.val) := by
      rw [← hv,← A.half.right_inv hu.1,hcan,modelChart_val]
    refine ⟨r,q,?_,hr.trans hq.symm,?_⟩
    · rw [hcy,AmbientPatch.logMap_expMap,ContinuousLinearEquiv.symm_apply_apply]
    · exact hcoords
open FiniteBranchingPlumbingTower (LevelTree Vertex)
open PlacementContractR3 (Stage blockIn)
open SSLeafCarrier
open CassonDesignRealization.ArbitraryTree.InfiniteCorrected (Index)
variable {T : LevelTree} {m : ℕ}

theorem liftedRawParent_canonical_compat (s : SeamIndex T m) (P : R2.Parent s) (τ : ℝ)
    (d : ℕ) (hd : d ≤ m) (v : Vertex T d) (b : Option (FiniteKinkPorts.Label (T.kinkCount d v))) :
    Compat (liftedRawParent s P τ) (canonChart T m d hd v b) := by
  by_cases hi : (⟨s.d,s.parent⟩ : Index T) = ⟨d,v⟩
  · cases hi
    have h := transport_compat (BaseR2.offBlock T m s.d (le_of_lt s.hd) s.parent)
      (offParent_nonempty s P) _ (isOpenEmbedding_offSeamMap T m s.d (le_of_lt s.hd) s.parent)
      (rawParentChart P τ) (SBase.blockPatch (T.sign s.d s.parent) b).half
      (rawParentChart_canonical_compat P τ b)
    exact (contDiffGroupoid ∞ (𝓡∂ 4)).mem_of_eqOnSource h
      (OpenPartialHomeomorph.EqOnSource.trans' (refl _)
        (BaseR2.canon_transport T m s.d (le_of_lt s.hd) s.parent b (offParent_nonempty s P)))
  · apply compat_of_disjoint
    apply disjoint_left.mpr
    rintro x hx hcan
    rw [liftedRawParent,transport_source] at hx
    obtain ⟨p,hp,rfl⟩ := hx
    rw [canonChart_source] at hcan
    obtain ⟨q,hq⟩ := hcan
    exact p.property (block_meet_seam T m (le_of_lt s.hd) hd s.parent v p.val _ hi hq.symm)

theorem parentChart_canonical_compat (s : SeamIndex T m) (P : R2.Parent s)
    (Q : R2.ParentCharts s (R3.concreteHalves s P)) (τ : ℝ)
    (d : ℕ) (hd : d ≤ m) (v : Vertex T d) (b : Option (FiniteKinkPorts.Label (T.kinkCount d v))) :
    Compat (Q.chart τ) (canonChart T m d hd v b) := by
  exact (contDiffGroupoid ∞ (𝓡∂ 4)).mem_of_eqOnSource
    (liftedRawParent_canonical_compat s P τ d hd v b)
    (OpenPartialHomeomorph.EqOnSource.trans' (parentChart_eq_transport s P Q τ).symm'
      (refl _))
end Poincare4D.SBA5.R4
