import CornerEdgeNDRTarget

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false
namespace Poincare4D.ActualCornerEdgeNDR
open Set Metric Topology Function ContinuousMap unitInterval
open GlobalSelfPlumbing (Plane normalRadius)
open ActualReembeddingContract ActualKinkyBlockCorner FiniteChildOuterCollar
variable {n : ℕ}

abbrev Rim (n : ℕ) := FiniteCorrectedOuterMark.torusBoundary n

theorem isClosed_rim (n : ℕ) : IsClosed (FiniteCorrectedOuterMark.torusBoundary n) :=
  isClosed_eq ((continuous_subtype_val.comp continuous_snd).norm) continuous_const

theorem rim_collar_positive (sign : Fin n → Bool) (p : Rim n) (t : I) :
    collar sign (p.val,t) ∈ positiveBoundary sign := by
  by_cases ht : t=0
  · subst t
    rw [collar_zero]
    exact outer_rim_mem_positiveBoundary sign p.val p.property
  apply subset_closure
  refine ⟨?_,?_⟩
  · apply (FiniteKinkBoundary.outsideInclusion_mem_iff sign _).mpr
    apply (FiniteKinkBoundary.outsideBoundary_iff _).mpr
    exact Or.inr p.property
  · intro hneg
    have he := (outside_mem_negativeFace_iff sign (collarOutside n (p.val,t))).mp hneg
    change ‖collarBase p.val.1 t‖=FiniteKinkPorts.outerRadius n at he
    rw [norm_collarBase] at he
    apply ht
    exact Subtype.ext (by change (t:ℝ)=0; linarith)

def edgeCollar (sign : Fin n → Bool) : C(Rim n × I,PositiveBoundary sign) where
  toFun p := ⟨collar sign (p.1.val,p.2),rim_collar_positive sign p.1 p.2⟩
  continuous_toFun := ((isClosedEmbedding_collar sign).continuous.comp
    ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)).subtype_mk _

theorem isClosedEmbedding_edgeCollar (sign : Fin n → Bool) : IsClosedEmbedding (edgeCollar sign) := by
  let : CompactSpace (Rim n) := isCompact_iff_compactSpace.mp (isClosed_rim n).isCompact
  apply (edgeCollar sign).continuous.isClosedEmbedding
  intro p q hpq
  have he := (isClosedEmbedding_collar sign).injective (congrArg Subtype.val hpq)
  exact Prod.ext (Subtype.ext (congrArg Prod.fst he)) (show p.2 = q.2 from congrArg (fun a : FiniteKinkPorts.OuterTorus n × I => a.2) he)

/-- On the original open outer band, positivity forces the normal rim equation. -/
theorem positive_outer_normal_eq (sign : Fin n → Bool) (q : FiniteKinkPlumbing.outerOpen n)
    (hp : FiniteKinkPlumbing.outerOpenMap sign q ∈ positiveBoundary sign) :
    ‖(q.val.2 : Plane)‖=normalRadius := by
  let S := FiniteKinkBoundary.boundarySet sign \ negativeFace sign
  have hy : q∈closure (FiniteKinkPlumbing.outerOpenMap sign ⁻¹' S) := by
    apply (FiniteKinkPlumbing.isOpenEmbedding_outerOpenMap sign).isOpenMap.preimage_closure_subset_closure_preimage
    exact hp
  have hc : IsClosed {q : FiniteKinkPlumbing.outerOpen n | ‖(q.val.2 : Plane)‖=normalRadius} :=
    isClosed_eq ((continuous_subtype_val.comp (continuous_snd.comp continuous_subtype_val)).norm) continuous_const
  apply closure_minimal ?_ hc hy
  intro w hw
  have hb := (FiniteKinkBoundary.outsideInclusion_mem_iff sign w.val).mp hw.1
  have hn : ‖(w.val.1 : Plane)‖≠FiniteKinkPorts.outerRadius n :=
    fun he=>hw.2 ((outside_mem_negativeFace_iff sign w.val).mpr he)
  exact ((FiniteKinkBoundary.outsideBoundary_iff w.val).mp hb).resolve_left hn

theorem edgeCollar_initial_image (sign : Fin n → Bool) :
    edgeCollar sign '' {p : Rim n × I | (p.2:ℝ)<1} =
      Subtype.val ⁻¹' range (FiniteKinkPlumbing.outerOpenMap sign) := by
  ext x
  constructor
  · rintro ⟨p,hp,rfl⟩
    rw [←image_initial_strip sign]
    exact ⟨(p.1.val,p.2),hp,rfl⟩
  · rintro ⟨q,hqx⟩
    have hqp : FiniteKinkPlumbing.outerOpenMap sign q∈positiveBoundary sign := hqx.symm ▸ x.property
    have hnorm := positive_outer_normal_eq sign q hqp
    obtain ⟨p,hp,hep⟩ := (image_initial_strip sign).symm ▸ (show
      FiniteKinkPlumbing.outerOpenMap sign q∈range (FiniteKinkPlumbing.outerOpenMap sign) from mem_range_self q)
    have heq : collarOutside n p=q.val :=
      (FiniteKinkPlumbing.isClosedEmbedding_outsideInclusion sign).injective hep
    have hpnorm : p.1∈FiniteCorrectedOuterMark.torusBoundary n := by
      change ‖(p.1.2:Plane)‖=normalRadius
      have hh := congrArg (fun w : FiniteKinkPorts.Outside n => ‖(w.2:Plane)‖) heq
      exact hh.trans hnorm
    exact ⟨(⟨p.1,hpnorm⟩,p.2),hp,Subtype.ext (hep.trans hqx)⟩

theorem isOpen_edgeCollar_initial (sign : Fin n → Bool) :
    IsOpen (edgeCollar sign '' {p : Rim n × I | (p.2:ℝ)<1}) := by
  rw [edgeCollar_initial_image]
  exact (FiniteKinkPlumbing.isOpenEmbedding_outerOpenMap sign).isOpen_range.preimage continuous_subtype_val

theorem edgeCollar_zero_range (sign : Fin n → Bool) :
    range (fun p : Rim n => edgeCollar sign (p,0)) = edge sign := by
  ext x
  constructor
  · rintro ⟨p,rfl⟩
    change collar sign (p.val,0)∈negativeFace sign
    rw [collar_zero,negativeFace_eq_raw]
    exact mem_range_self p.val
  · intro hx
    change x.val∈negativeFace sign at hx
    rw [negativeFace_eq_raw] at hx
    obtain ⟨p,hp⟩ := hx
    have hpos : FiniteKinkPlumbing.outerMark sign p∈positiveBoundary sign := hp.symm ▸ x.property
    refine ⟨⟨p,positive_at_outerMark_normal_eq sign p hpos⟩,?_⟩
    apply Subtype.ext
    exact (collar_zero sign p).trans hp

end Poincare4D.ActualCornerEdgeNDR
