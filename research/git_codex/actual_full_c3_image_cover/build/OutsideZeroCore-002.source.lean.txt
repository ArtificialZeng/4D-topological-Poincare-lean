import OutsideZeroTarget
noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option linter.style.haveILetI false
namespace Poincare4D.ActualFullC3ImageCover
open Set Metric Topology unitInterval
open scoped Manifold ContDiff
open FiniteBranchingPlumbingTower (LevelTree Vertex)
open ThreeStageSmoothAtlas (lChartedSpace lIsManifold)
open ThreeStageSmoothAtlas.Incoming (ieSet ieFamily fSrc fMap)
open ManifoldRelativeImmersion (IPlane JFour)
open ActualTruncatedThirdCoreIncidence (truncC3Map t₁)
open ActualC3OutsideTimeZero
open GlobalSelfPlumbing (normalRadius Ambient)

def outsideZeroCoord (x : ℝ × ℝ) : ℂ := ⟨x.2, -x.1/8⟩

theorem outsideZeroCoord_continuous : Continuous outsideZeroCoord := by
  change Continuous (fun x : ℝ × ℝ => Complex.equivRealProdCLM.symm (x.2, -x.1/8))
  fun_prop

/-- The original outside chart covers a genuine CLOSED time-zero rectangle.
The old literal readout and compact-chart producer are actually consumed. -/
theorem outsideZeroCoverTarget_holds : outsideZeroCoverTarget := by
  intro T w τ₀ hτ₀
  letI := lChartedSpace (ieFamily T (T.children 1 w).1)
  letI := lIsManifold (ieFamily T (T.children 1 w).1)
  let δ : ℝ := min (1/16) (min ((τ₀-1/2)/2) ((1-τ₀)/2))
  have hδ : 0 < δ := lt_min (by norm_num) (lt_min (by linarith [hτ₀.1]) (by linarith [hτ₀.2]))
  have hδ16 : δ ≤ 1/16 := min_le_left _ _
  have hδa : δ ≤ (τ₀-1/2)/2 := le_trans (min_le_right _ _) (min_le_left _ _)
  have hδb : δ ≤ (1-τ₀)/2 := le_trans (min_le_right _ _) (min_le_right _ _)
  let C : Set (ℝ × ℝ) := Icc (0 : ℝ) δ ×ˢ Icc (τ₀-δ) (τ₀+δ)
  have hC : IsCompact C := isCompact_Icc.prod isCompact_Icc
  have hbox (x : ℝ × ℝ) (hx : x ∈ C) : (-x.1/8,x.2) ∈ outsideBox := by
    change -1/64 < -x.1/8 ∧ -x.1/8 < 1/64 ∧ 1/2 < x.2 ∧ x.2 < 1
    refine ⟨?_,?_,?_,?_⟩ <;> linarith [hx.1.1,hx.1.2,hx.2.1,hx.2.2,hτ₀.1,hτ₀.2]
  let K : Set ℂ := outsideZeroCoord '' C
  have hK : IsCompact K := hC.image outsideZeroCoord_continuous
  let g : ℂ → Ambient := fun z => (z,0)
  have hg : ContDiff ℝ ∞ g := contDiff_id.prodMk contDiff_const
  have hm (x : ℝ × ℝ) (hx : x ∈ C) :
      g (outsideZeroCoord x) ∈ fSrc T (T.children 1 w).1 (outsideSeamIndex T w) :=
    seamQ_mem T w (hbox x hx)
  have hKg (z : ℂ) (hz : z ∈ K) : g z ∈ fSrc T (T.children 1 w).1 (outsideSeamIndex T w) := by
    obtain ⟨x,hx,rfl⟩ := hz
    exact hm x hx
  obtain ⟨n,e,L,he,hL,hcover,_⟩ :=
    ActualCompactChartPieceCover.ieChartCompactPieceCoverTarget_holds T (T.children 1 w).1
      (outsideSeamIndex T w) g hg K hK hKg
  refine ⟨δ,hδ,by change δ < 1/4; linarith,n,e,L,he,hL,?_⟩
  intro t htδ τ hτ ht
  have hτ' := abs_le.mp hτ
  have hx : ((t : ℝ),τ) ∈ C := ⟨⟨t.2.1,htδ⟩,by constructor <;> linarith⟩
  have hq : outsideZeroCoord ((t : ℝ),τ) ∈ K := ⟨_,hx,rfl⟩
  obtain ⟨i,hi,hei⟩ := hcover (outsideZeroCoord ((t : ℝ),τ)) hq (hm _ hx)
  obtain ⟨h0,h1,hread⟩ := parent_readout T w (hbox _ hx) (hm _ hx)
    (show -((t : ℝ))/8 ≤ 0 by linarith [t.2.1])
  have htEq : (⟨-(-((t : ℝ))/8)/normalRadius,h0⟩ : I) = t := by
    apply Subtype.ext
    change -(-((t : ℝ))/8)/(1/8) = (t : ℝ)
    ring
  refine mem_iUnion.mpr ⟨i,_,hi,hei.trans (hread.trans ?_)⟩
  apply congrArg (truncC3Map T w)
  apply congrArg Sum.inr
  exact Subtype.ext (Prod.ext htEq rfl)
end Poincare4D.ActualFullC3ImageCover
#print axioms Poincare4D.ActualFullC3ImageCover.outsideZeroCoverTarget_holds
