import ActualRetainedRootMark

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false

namespace Poincare4D.CorrectedPresentation
open Set Topology Metric
open FiniteBranchingPlumbingTower (LevelTree Vertex)
open PlacementContractR3 (SBDefiningData FullHandle)
open CassonDesignRealization.ArbitraryTree
open GlobalSelfPlumbing (normalRadius)

variable {T : LevelTree} (D : SBDefiningData T)

private def normalInterior (T : LevelTree) : Set (FullHandle T) :=
  {x | (x.2 : ℂ) ∈ ball 0 normalRadius}

private theorem dense_normalInterior (T : LevelTree) : Dense (normalInterior T) := by
  let B := closedBall (0 : ℂ) normalRadius
  let V := (Subtype.val : B → ℂ) ⁻¹' ball 0 normalRadius
  have hv : closure V = univ := by
    rw [IsEmbedding.subtypeVal.isInducing.closure_eq_preimage_closure_image]
    have he : (Subtype.val : B → ℂ) '' V = ball 0 normalRadius := by
      rw [image_preimage_eq_inter_range, Subtype.range_coe]
      exact inter_eq_left.mpr ball_subset_closedBall
    rw [he, closure_ball _ (by norm_num [normalRadius])]
    ext x
    exact ⟨fun _ => mem_univ _, fun _ => x.property⟩
  rw [dense_iff_closure_eq]
  have he : normalInterior T =
      (univ : Set (closedBall (0 : ℂ) (FiniteKinkPorts.outerRadius (CoreCassonTarget.rootKinks T)))) ×ˢ V := by
    ext x
    exact ⟨fun h => ⟨mem_univ _,h⟩,fun h => h.2⟩
  rw [he, closure_prod_eq, closure_univ, hv, univ_prod_univ]

private def blockSeed {n : ℕ} (sign : Fin n → Bool) : FiniteKinkPlumbing.Space sign :=
  let r := FiniteKinkPorts.outerRadius n
  let hr := FiniteKinkPorts.outerRadius_pos n
  FiniteCorrectedOuterMark.correctedMark sign
    (⟨(r : ℂ), mem_sphere_zero_iff_norm.mpr (by rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr])⟩,
      ⟨0, mem_closedBall_self (by norm_num [normalRadius])⟩)

private theorem isClosed_definingLimit : IsClosed D.limitSet :=
  isClosed_iInter fun n => (isClosed_iUnion_of_finite fun v => (D.compact n v).isClosed)

/-- Every actual quotient neighborhood contains a class off its end set,
using the literal finite-block inclusions at original end neighborhoods. -/
theorem exists_offLimit_in_quotientOpen (hregion : D.region = definingRegion T)
    {U : Set D.K} (hU : IsOpen U) (hU₀ : U.Nonempty) :
    ∃ x : FullHandle T, x ∉ D.limitSet ∧ D.q x ∈ U := by
  obtain ⟨y,hy⟩ := hU₀
  obtain ⟨x,hx⟩ := Quot.exists_rep y
  have hqx : D.q x = y := hx
  by_cases hlim : x ∈ D.limitSet
  · rw [definingData_limitSet_eq D hregion] at hlim
    let e := definingDataQuotientComparison D hregion
    have hxe : e y = quotientMap T x := by
      rw [← hqx]
      exact definingDataQuotientComparison_q D hregion x
    have he : quotientMap T x ∈ endSet T := (quotient_mem_end_iff T x).mpr hlim
    obtain ⟨b,hb⟩ := (endHomeomorph T).surjective ⟨quotientMap T x,he⟩
    have hby : ((endHomeomorph T) b).val = e y :=
      (congrArg Subtype.val hb).trans hxe.symm
    obtain ⟨n,hn⟩ := quotient_region_basis T b (e '' U)
      (e.isOpenMap _ hU) (hby.symm ▸ mem_image_of_mem e hy)
    let v := b.val (n+1)
    let p := blockSeed (T.sign (n+1) v)
    let z := nodeBlock T (n+1) v p
    have hz : z ∈ definingRegion T n v :=
      ⟨block (T.sign (n+1) v) p,rfl⟩
    obtain ⟨y',hy',heq⟩ := hn (mem_image_of_mem (quotientMap T) hz)
    have hey : y' = D.q z := e.injective
      (heq.trans (definingDataQuotientComparison_q D hregion z).symm)
    refine ⟨z, ?_, hey ▸ hy'⟩
    rw [definingData_limitSet_eq D hregion, limitSet_eq]
    intro hl
    exact InfiniteCorrected.block_not_mem_two_levels T (n+1) v p (mem_iInter.mp hl (n+1+2))
  · exact ⟨x,hlim,hqx.symm ▸ hy⟩

theorem actual_retained_dense (hregion : D.region = definingRegion T) :
    DenseRange (Subtype.val : D.Retained → D.K) := by
  apply dense_iff_inter_open.mpr
  intro U hU hUne
  obtain ⟨x,hxl,hxU⟩ := exists_offLimit_in_quotientOpen D hregion hU hUne
  let V := D.q ⁻¹' U ∩ D.limitSetᶜ
  have hv : IsOpen V := (hU.preimage D.q.continuous).inter (isClosed_definingLimit D).isOpen_compl
  obtain ⟨z,hz,hn⟩ := (dense_normalInterior T).inter_open_nonempty V hv ⟨x,hxU,hxl⟩
  have hzr : z ∈ rawRetained D := by
    have hnormal : ‖(z.2 : ℂ)‖ < normalRadius := mem_ball_zero_iff.mp hn
    rintro (he | he)
    · exact hnormal.ne he
    · exact hz.2 he
  exact ⟨D.q z,hz.1,⟨⟨D.q z,(mem_retained_iff_raw D hregion z).mpr hzr⟩,rfl⟩⟩

/-- The original infinite tree gives a genuine point of this defining limit. -/
def actualEndRepresentative (hregion : D.region = definingRegion T) : D.limitSet := by
  let b := CassonGeometricControl.firstEnd T D.infinite
  refine ⟨(actualRegions T).branchPoint b,?_⟩
  rw [definingData_limitSet_eq D hregion, limitSet_eq]
  apply mem_iInter.mpr
  intro n
  exact mem_iUnion.mpr ⟨b.val n, mem_iInter.mp ((actualRegions T).branchPoint_mem b) n⟩

end Poincare4D.CorrectedPresentation
