import ConstructedCellLevelTraceTarget

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Topology TopologicalSpace
open scoped Manifold ContDiff Classical NNReal

namespace Poincare4D.ActualConstructedCellLevelTrace

open DifferentialGeometry.Topology DifferentialGeometry.Topology.Handle
open DifferentialGeometry.Topology.Morse DifferentialGeometry.Topology.Morse.CellAttachment
open DifferentialGeometry.Topology.Morse.ManifoldCellAttachment
open ProperCobordism ProperJointHandles AllStrataCommonCut ActualJointRoundingContract
open ActualAllStrataPairPasting ActualJointGlobalRegularFamily ControlledAllStrataAttachment
open ActualOriginalSelectedCellCollapse ActualNativeInteriorPair ActualBoundedEndPair
open CommonEndCutProducer EndRoundingSameCut BoundedModelEndPair PositiveConeGauge
open ActualCompactCollarScaleContract ActualEndRoundingPatch EndLocalRounding
open ControlledDeepPairScale ProperMorseHandleAttachment ProperMorseSlabCrossing
open NativeCriticalAttachment
attribute [local instance] CappedBoundary.cappedChartedSpace
  CappedBoundary.isManifold_capped TopologicalSpace.Opens.instChartedSpace

/-- On the entire half-cap at artificial time zero, cone rounding detects
exactly the positive ellipsoid face. Only its actual filled-cap bound is used;
the raw negative vector is never claimed invariant under cap transport. -/
private theorem halfcap_round_zero {n k : ℕ} (hk : k≤n)
    (c ε r δ R₀ R₁ : ℝ) (hε : 0<ε) (hr : 0<r)
    (hδ : 0<δ) (hδr : δ<r^2) (hRR : R₀<R₁) (hR₀ : 0≤R₀)
    (hbig : 2*(r^2+2*ε+δ)≤R₀^2)
    (z : halfEllipsoid hk ε r) (hz : z.val.2=0) :
    modelSublevelFamily hk c ε r δ R₀ R₁ 0
      (coneRound hk ε r δ z.val).1=0 ↔ ‖posPart hk z.val.1‖^2=r^2 := by
  have hv : ‖posPart hk z.val.1‖^2≤r^2 := by
    simpa only [hz,mul_zero,add_zero] using z.property.2.1
  have hn : ‖negPart hk z.val.1‖^2≤2*ε+‖posPart hk z.val.1‖^2 := by
    simpa only [hz,mul_zero,add_zero] using z.property.2.2
  have hB : modelSharpUnionBound ε r (‖negPart hk z.val.1‖^2)=r^2 := by
    apply max_eq_left
    linarith
  have hcap : 0<smoothCap ε r δ (‖negPart hk z.val.1‖^2) := smoothCap_pos hδ hδr
  have hr2 : 0<r^2 := sq_pos_of_pos hr
  have hratio : 0<smoothCap ε r δ (‖negPart hk z.val.1‖^2)/r^2 := div_pos hcap hr2
  have hcancel : (smoothCap ε r δ (‖negPart hk z.val.1‖^2)/r^2)*r^2=
      smoothCap ε r δ (‖negPart hk z.val.1‖^2) := div_mul_cancel₀ _ hr2.ne'
  simp only [modelSublevelFamily,sub_zero,zero_mul,one_mul,add_zero,sub_eq_zero]
  rw [modelRoundedFunction_eq_c_iff_attachedFunction_eq hk c ε r δ R₀ R₁
    hε hδ hRR hR₀ hbig]
  change c+(1/2:ℝ)*(‖posPart hk (modelSharpUnionRound hk ε r δ z.val.1)‖^2-
    smoothCap ε r δ (‖negPart hk (modelSharpUnionRound hk ε r δ z.val.1)‖^2))=c ↔ _
  rw [modelSharpUnionRound_negPart,modelSharpUnionRound_posPart_norm_sq hk ε r δ hδ hδr,hB]
  constructor
  · intro h
    nlinarith [hcancel]
  · intro h
    rw [h,hcancel]
    ring

/-- Actual capTransport changes positive coordinates by the real gauge map.
The normalized negative disk is preserved, which suffices for cap membership;
no equality of raw negative vectors is used. -/
private theorem comparison_positive_energy {n k : ℕ} (hk : k≤n)
    (ε R h r : ℝ) (hε : 0<ε) (hR : 0<R) (hh : 0<h) (hr : 0<r)
    (z : OriginalCap hk ε R h) (hz : z.val.2=0) :
    ‖posPart hk (comparisonCell hk ε R h r hε hR hh hr z).1‖^2=
      r^2*(‖posPart hk z.val.1‖/R)^2 := by
  let w : filledCap hk ε := ⟨z.val,⟨z.property.1,z.property.2.2.2⟩⟩
  have he := congrArg PositiveConeGauge.energy
    (capTransport_positive hk ε hε (gaugeHomeomorph R h r hR hh hr 1) w)
  have ht := (comparisonCell_end_iff hk ε R h r hε hR hh hr z).mpr hz
  change ‖posPart hk (comparisonCell hk ε R h r hε hR hh hr z).1‖^2+
      2*(comparisonCell hk ε R h r hε hR hh hr z).2=
    PositiveConeGauge.energy (forward R h r 1 (capPositive hk ε w)) at he
  rw [ht,mul_zero,add_zero,forward_one_energy] at he
  have hgauge : gauge R h (capPositive hk ε w)=‖posPart hk z.val.1‖/R := by
    change max (‖posPart hk z.val.1‖/R) (Real.sqrt (z.val.2/h))=_
    rw [hz,zero_div,Real.sqrt_zero,max_eq_left (div_nonneg (norm_nonneg _) hR.le)]
  simpa only [hgauge] using he

private theorem bounded_cap_zero {n k : ℕ} (hk : k≤n)
    (c ε : ℝ) (hε : 0<ε) (C : PositiveConeCompactCollar.Config)
    (D : ℝ) (hD : 0<D) (δ R₀ R₁ : ℝ) (hδ : 0<δ) (hδr : δ<C.r₁^2)
    (hRR : R₀<R₁) (hR₀ : 0≤R₀) (hbig : 2*(C.r₁^2+2*ε+δ)≤R₀^2)
    (z : OriginalCap hk ε C.r₀ C.h) (hz : z.val.2=0) :
    modelSublevelFamily hk c ε C.r₁ δ R₀ R₁ 0
      (boundedModelInitialHomeomorph hk c ε hε C D hD δ R₀ R₁ hδ hδr hRR hR₀ hbig
        ⟨z.val,Or.inr z.property⟩).val.1=0 ↔ ‖posPart hk z.val.1‖=C.r₀ := by
  rw [boundedModelInitial_apply,boundedModelEndPair_cell]
  change modelSublevelFamily hk c ε C.r₁ δ R₀ R₁ 0
    (coneRound hk ε C.r₁ δ
      (actualRectangularCapHomeomorph hk ε C.r₀ C.h C.r₁ hε
        C.r₀_pos C.h_pos C.r₁_pos z).val).1=0 ↔ _
  rw [halfcap_round_zero hk c ε C.r₁ δ R₀ R₁ hε C.r₁_pos hδ hδr hRR hR₀ hbig
    (actualRectangularCapHomeomorph hk ε C.r₀ C.h C.r₁ hε C.r₀_pos C.h_pos C.r₁_pos z)
    ((comparisonCell_end_iff hk ε C.r₀ C.h C.r₁ hε C.r₀_pos C.h_pos C.r₁_pos z).mpr hz)]
  change ‖posPart hk (comparisonCell hk ε C.r₀ C.h C.r₁ hε
    C.r₀_pos C.h_pos C.r₁_pos z).1‖^2=C.r₁^2 ↔ _
  rw [comparison_positive_energy hk ε C.r₀ C.h C.r₁ hε C.r₀_pos C.h_pos C.r₁_pos z hz]
  have hr2 : 0<C.r₁^2 := sq_pos_of_pos C.r₁_pos
  have hn : 0≤‖posPart hk z.val.1‖/C.r₀ := div_nonneg (norm_nonneg _) C.r₀_pos.le
  constructor
  · intro h
    have hs : (‖posPart hk z.val.1‖/C.r₀)^2=1 := by
      apply mul_left_cancel₀ hr2.ne'
      simpa only [mul_one] using h
    have hd : ‖posPart hk z.val.1‖/C.r₀=1 := by nlinarith [hs]
    exact (div_eq_one_iff_eq C.r₀_pos.ne').mp hd
  · intro h
    rw [h,div_self C.r₀_pos.ne']
    ring

section ModelParameters
variable {n k : ℕ} {hk : k≤n} {center η : ℝ}
  {H X : Type} [TopologicalSpace H] [TopologicalSpace X] [ChartedSpace H X]
  {I : ModelWithCorners ℝ (MorseModel n) H} {f : X→ℝ}
  {chart : MorseChart n k hk center I f}

private def parameterPoint (hk : k≤n) (d : CutData) (x : StandardHandle k (n-k)) : MorseModel n×ℝ :=
  (modelHandleMap hk d.E d.R (parameters d (x,0)).1,d.e*((parameters d (x,0)).2:ℝ)/2)

private theorem actual_cut_zero_face (c : ℝ) (d : CutData) (hR : 0<d.R)
    (q : RoundingData chart η) (S : CollarScaleData q.ε q.r q.R₂ (sourceEnergy d))
    (heq : d.δ=q.ε) (x : StandardHandle k (n-k)) :
    modelSublevelFamily hk c q.ε q.r q.δ q.R₀ q.R₁ 0
      (actualCutHomeomorph hk c d hR q S heq
        ⟨parameterPoint hk d x,Or.inr ⟨(x,0),rfl⟩⟩).val.1=0 ↔
        ‖(x.2 : EuclideanSpace ℝ (Fin (n-k)))‖=1 := by
  let C := actualConfig hk d hR q S
  have hw : parameterPoint hk d x∈rectangularCap hk d.δ C.r₀ C.h := by
    change parameterPoint hk d x∈rectangularCap hk d.δ (d.R*d.s) (d.e*d.s/2)
    rw [←range_original_parameters hk d hR]
    exact ⟨(x,0),rfl⟩
  let z : OriginalCap hk d.δ C.r₀ C.h := ⟨parameterPoint hk d x,hw⟩
  have ht : z.val.2=0 := by
    change d.e*((parameters d (x,0)).2:ℝ)/2=0
    rw [(parameters_zero_time_iff d (x,0)).mpr rfl]
    simp
  have hbig : 2*(C.r₁^2+2*d.δ+q.δ)≤q.R₀^2 := by
    simpa only [C,actualConfig,originalCutConfig,heq] using q.big
  have hbase := bounded_cap_zero hk c d.δ d.δ_pos C S.depth S.depth_pos
    q.δ q.R₀ q.R₁ q.δ_pos q.δ_lt q.R₀_R₁ q.R₀_nonneg hbig z ht
  have hpoint :
      (actualCutHomeomorph hk c d hR q S heq
        ⟨parameterPoint hk d x,Or.inr ⟨(x,0),rfl⟩⟩).val =
      (boundedModelInitialHomeomorph hk c d.δ d.δ_pos C S.depth S.depth_pos
        q.δ q.R₀ q.R₁ q.δ_pos q.δ_lt q.R₀_R₁ q.R₀_nonneg hbig
        ⟨z.val,Or.inr z.property⟩).val := rfl
  rw [hpoint]
  have hbase' :
      modelSublevelFamily hk c q.ε q.r q.δ q.R₀ q.R₁ 0
        (boundedModelInitialHomeomorph hk c d.δ d.δ_pos C S.depth S.depth_pos
          q.δ q.R₀ q.R₁ q.δ_pos q.δ_lt q.R₀_R₁ q.R₀_nonneg hbig
          ⟨z.val,Or.inr z.property⟩).val.1=0 ↔ ‖posPart hk z.val.1‖=C.r₀ := by
    simpa only [C,actualConfig,originalCutConfig,heq] using hbase
  rw [hbase']
  have hpos : ‖posPart hk z.val.1‖=(d.R*d.s)*‖(x.2 : EuclideanSpace ℝ (Fin (n-k)))‖ := by
    change ‖posPart hk (modelHandleMap hk d.E d.R (parameters d (x,0)).1)‖=_
    rw [modelHandleMap_posPart]
    change ‖d.R • (d.s • (x.2 : EuclideanSpace ℝ (Fin (n-k))))‖=_
    rw [smul_smul,norm_smul,Real.norm_eq_abs,abs_of_pos (mul_pos hR d.s_pos)]
  rw [hpos]
  change (d.R*d.s)*‖(x.2 : EuclideanSpace ℝ (Fin (n-k)))‖=d.R*d.s ↔ _
  constructor
  · intro h
    nlinarith [mul_pos hR d.s_pos]
  · intro h
    rw [h,mul_one]
end ModelParameters

private theorem index_snd_norm (k : ℕ) (h : k=2) (x : StandardHandle 2 3) :
    ‖((handleIndexHomeomorph k h x).2 : EuclideanSpace ℝ (Fin (5-k)))‖=‖x.2.val‖ := by
  subst k
  rfl

theorem actual_initial_cell_level_trace : initialCellLevelTraceTarget := by
  intro P _ _ _ _ U g f₀ f₁ u v N F c ρ A hg p h₂ q b
  let x := selectedCellParameters F p h₂ (q,b)
  let z := interiorCellPhysical A p x
  let w : allAttachmentSource A :=
    ⟨nativeInteriorSourceMap A p z,
      Or.inr ⟨⟨.inl p,x⟩,(nativeInteriorSource_original_cell A p x).symm⟩⟩
  have hw : A.cut.unionHomeomorph hg (selectedPoint A.cut p h₂ (q,b))=w := by
    apply Subtype.ext
    exact (nativeInteriorSource_original_cell A p x).symm
  have hr : w.val∈allRegion A (.inl p) :=
    whole_original_interior_cell_subset_nativeRegion A p
      ⟨x,(nativeInteriorSource_original_cell A p x).symm⟩
  have hmap : (controlledAllStrataPastingHomeomorph A w).val=
      nativeInteriorTargetMap A p (controlledInteriorFaceHomeomorph A p z) := by
    rw [controlledAllStrataPastingHomeomorph_on_region A (.inl p) w hr]
    change (controlledInteriorLiteralPairHomeomorph A p
      ⟨nativeInteriorSourceMap A p z,_⟩).val=_
    exact controlledInteriorLiteralPair_apply A p z
  rw [hw,hmap]
  change normalizedFamily A
    (nativeInteriorPoint A p (interiorTargetCoordinate A p
      (controlledInteriorFaceHomeomorph A p z)),0)=0 ↔ ‖b.val‖=1
  rw [normalizedFamily_on_interiorRegion A p _
    ⟨interiorTargetCoordinate A p (controlledInteriorFaceHomeomorph A p z),rfl⟩]
  rw [←(A.ratiosI p).1,nativeInterior_initial_value]
  have hm := actual_cut_zero_face c (interiorCut A p) (interiorCut_radius_pos A p)
    (A.qI p) ((controlledCompactCollarScales A).interior p) (interiorCut_epsilon A p) x
  have hn : ‖(x.2 : EuclideanSpace ℝ (Fin (5-F.interior.k p.val)))‖=‖b.val‖ :=
    index_snd_norm (F.interior.k p.val) h₂ (q,b)
  rw [←hn]
  exact hm

#print axioms actual_initial_cell_level_trace

end Poincare4D.ActualConstructedCellLevelTrace
