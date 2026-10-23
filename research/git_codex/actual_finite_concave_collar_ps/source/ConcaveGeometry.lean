import ConcaveParameters

noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualFiniteConcaveCollarPS
open Set Metric Topology GlobalSelfPlumbing PlumbingCorner BoundaryPhaseCoordinates
open LocalPlumbingInwardCollar

 theorem local_mem_window (negative : Bool) (c d : ℝ) (p : domain) :
    localCollar negative (parameters c d p) ∈ LocalPlumbingBoundary.localWindow negative := by
  change ‖(KinkyPlumbing.closedRealization negative _ _).1‖ < portRadius ∧
    ‖(KinkyPlumbing.closedRealization negative _ _).2‖ < portRadius
  rw [realization_localCollar,norm_collarMap_first,norm_collarMap_second]
  have hr : 0 < normalRadius := by norm_num
  have he : portRadius = 2*normalRadius := by norm_num
  change firstRadius normalRadius p.val.1.val.2 p.val.1.val.1 < portRadius ∧
    secondRadius normalRadius p.val.1.val.2 p.val.1.val.1 < portRadius
  rw [he,first_lt_upper hr p.val.1.property,second_lt_upper hr p.val.1.property]
  exact ⟨p.property.2.1.2,p.property.2.1.1⟩

theorem local_misses_ports {n : ℕ} (sign : Fin n → Bool) (k : Fin n) (c d : ℝ) (p : domain) :
    (⟨k,localCollar (sign k) (parameters c d p)⟩ : FiniteKinkPlumbing.LocalPatches sign) ∉
      range (FiniteKinkPlumbing.localPorts sign) := by
  rintro ⟨⟨⟨j,b⟩,q⟩,he⟩
  have hj : j=k := congrArg Sigma.fst he
  subst j
  have hq : GlobalSelfPlumbing.localPorts (sign k) (b,q) =
      localCollar (sign k) (parameters c d p) := eq_of_heq (Sigma.mk.inj he).2
  exact LocalPlumbingBoundary.localPorts_not_mem_localWindow (sign k) (b,q)
    (hq ▸ local_mem_window (sign k) c d p)

def chart {n : ℕ} (sign : Fin n → Bool) (k : Fin n) (c d : ℝ) : domain → FiniteKinkPlumbing.Space sign :=
  fun p => FiniteKinkPlumbing.localInclusion sign k (localCollar (sign k) (parameters c d p))

theorem isOpenEmbedding_chart {n : ℕ} (sign : Fin n → Bool) (k : Fin n) (c d : ℝ) :
    IsOpenEmbedding (chart sign k c d) := by
  let j : domain → AdjunctionOffTrace.CellAway (FiniteKinkPlumbing.localPorts sign) :=
    fun p => ⟨⟨k,localCollar (sign k) (parameters c d p)⟩,local_misses_ports sign k c d p⟩
  have hj : IsOpenEmbedding j := by
    apply IsOpenEmbedding.of_comp _
      (FiniteKinkPlumbing.isClosedEmbedding_localPorts sign).isClosed_range.isOpen_compl.isOpenEmbedding_subtypeVal
    exact IsOpenEmbedding.sigmaMk.comp ((isOpenEmbedding_localCollar (sign k)).comp
      (isOpenEmbedding_parameters c d))
  exact (AdjunctionOffTrace.isOpenEmbedding_cellAwayMap (FiniteKinkPlumbing.localPorts sign)
    FiniteKinkPorts.outsidePort (FiniteKinkPorts.injective_outsidePort n)
    (FiniteKinkPlumbing.isClosedEmbedding_localPorts sign).isClosed_range).comp hj

theorem realization_physical (negative : Bool) (c d : ℝ) (p : domain) :
    KinkyPlumbing.closedRealization negative (by norm_num : normalRadius ≤ portRadius)
      (localCollar negative (parameters c d p)) = physical c d (raw p.val) := by
  rw [realization_localCollar]
  rfl

theorem chart_boundary_iff {n : ℕ} (sign : Fin n → Bool) (k : Fin n) (c d : ℝ) (p : domain) :
    chart sign k c d p ∈ FiniteKinkBoundary.boundarySet sign ↔ p.val.1.val.2 = 0 := by
  rw [chart,FiniteKinkBoundary.localInclusion_mem_iff,LocalPlumbingBoundary.localBoundary_iff_norms_ge,
    realization_localCollar,norm_collarMap_first,norm_collarMap_second]
  constructor
  · intro h
    have hm := le_min h.1 h.2
    rw [min_radius (parameters c d p).1.property.1] at hm
    change normalRadius ≤ (1-p.val.1.val.2)*normalRadius at hm
    have ht := p.val.1.property
    norm_num [normalRadius] at hm
    linarith
  · intro ht
    change normalRadius ≤ firstRadius normalRadius p.val.1.val.2 p.val.1.val.1 ∧
      normalRadius ≤ secondRadius normalRadius p.val.1.val.2 p.val.1.val.1
    rw [ht]
    simp only [firstRadius,secondRadius,lowerRadius,sub_zero,one_mul,add_zero,le_add_iff_nonneg_right]
    exact ⟨le_max_right _ _,le_max_right _ _⟩

theorem chart_original_homotopy {n : ℕ} (sign : Fin n → Bool) (k : Fin n) (c d : ℝ) (p : domain) :
    chart sign k c d p = FiniteKinkPlumbing.localInclusion sign k
      (GlobalPlumbingRetraction.localHomotopy (sign k)
        (timeToInterval (parameters c d p).1,localCollar (sign k) (initialSource (parameters c d p)))) := by
  exact congrArg (FiniteKinkPlumbing.localInclusion sign k) (localCollar_eq_localHomotopy _ _)

theorem every_original_concave_corner (negative : Bool) (q : LocalPatch negative)
    (h1 : ‖(KinkyPlumbing.closedRealization negative (by norm_num : normalRadius ≤ portRadius) q).1‖ = normalRadius)
    (h2 : ‖(KinkyPlumbing.closedRealization negative (by norm_num : normalRadius ≤ portRadius) q).2‖ = normalRadius) :
    ∃ c d : ℝ, localCollar negative (parameters c d center) = q := by
  let z : sphere (0 : ℂ) normalRadius := ⟨_,mem_sphere_zero_iff_norm.mpr h1⟩
  let w : sphere (0 : ℂ) normalRadius := ⟨_,mem_sphere_zero_iff_norm.mpr h2⟩
  obtain ⟨c,hc⟩ := exists_radiusWindow_center normalRadius (by norm_num) z
  obtain ⟨d,hd⟩ := exists_radiusWindow_center normalRadius (by norm_num) w
  have hc' := congrArg (fun a : sphere (0 : ℂ) normalRadius => (a : ℂ)) hc
  have hd' := congrArg (fun a : sphere (0 : ℂ) normalRadius => (a : ℂ)) hd
  simp only [radiusWindow_zero] at hc' hd'
  refine ⟨c,d,?_⟩
  apply GlobalPlumbingCore.injective_closedRealization negative
  rw [realization_physical]
  simp only [physical,raw,center,firstRadius,secondRadius,lowerRadius,sub_zero,one_mul,
    add_zero,neg_zero,max_self,mul_zero]
  exact Prod.ext hc' hd'

end Poincare4D.ActualFiniteConcaveCollarPS
