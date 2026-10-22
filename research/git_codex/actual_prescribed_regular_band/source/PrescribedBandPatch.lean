import PrescribedBandTarget

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 600000
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff Classical
namespace Poincare4D.PrescribedBandPatch
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Morse
open ProperCobordism NativeComparisonTransport CountableMorseSupplier ProperMorseHandleCharts
open NativeRelativeCriticalSwap RegularLevelSmoothTransport VariableRateSpeedTargets PrescribedBandTargets
open NativeLocalRateCutoff InteriorCorridorField VariableRateProfile
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace
variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P]
variable {U : Opens P} {g : CappedCylinder (U:Set P)→ℝ} {f₀ : P→ℝ} {f₁ : U→ℝ}

/-- The normalized field is extended globally through a genuinely positive
denominator; the actual modification has compact support in O. -/
structure NormalizedPatch (g : CappedCylinder (U:Set P)→ℝ)
    (y : CappedCylinder (U:Set P))
    (X : (x : CappedCylinder (U:Set P))→TangentSpace nativeModel x)
    (O : Set (CappedCylinder (U:Set P))) where
  p : CappedCylinder (U:Set P)→ℝ
  smoothP : ContMDiff nativeModel 𝓘(ℝ,ℝ) ∞ p
  bounds : ∀x,p x∈Icc 0 1
  compact : IsCompact (tsupport p)
  support : tsupport p⊆O
  H : Set (CappedCylinder (U:Set P))
  openH : IsOpen H
  contains : y∈H
  subset : H⊆O
  one : ∀x∈H,p x=1
  Z : (x : CappedCylinder (U:Set P))→TangentSpace nativeModel x
  smoothZ : ContMDiff nativeModel nativeModel.tangent ∞ (fun x=>(⟨x,Z x⟩ : TangentBundle nativeModel _))
  normalized : ∀x∈tsupport p,Z x=(modelSpeed g X x)⁻¹ • X x

theorem exists_normalized_patch (D₀ : OriginalMorseData U g f₀ f₁)
    (y : CappedCylinder (U:Set P))
    (X : (x : CappedCylinder (U:Set P))→TangentSpace nativeModel x)
    (hX : ContMDiff nativeModel nativeModel.tangent ∞ (fun x=>(⟨x,X x⟩ : TangentBundle nativeModel _)))
    (O : Set (CappedCylinder (U:Set P))) (hO : IsOpen O) (hy : y∈O)
    (hpos : ∀x∈O,0<modelSpeed g X x) : Nonempty (NormalizedPatch g y X O) := by
  obtain ⟨B,hB,hyB,hBO⟩ := exists_compact_buffer {y} O isCompact_singleton hO (singleton_subset_iff.mpr hy)
  obtain ⟨q,hq,hqb,hqone,hqc,hqO⟩ := exists_compact_cutoff nativeModel B O hB hO hBO
  obtain ⟨C,hC,hyC,hCB⟩ := exists_compact_buffer {y} (interior B) isCompact_singleton
    isOpen_interior hyB
  obtain ⟨p,hp,hpb,hpone,hpc,hpB⟩ := exists_compact_cutoff nativeModel C (interior B) hC isOpen_interior hCB
  let d : CappedCylinder (U:Set P)→ℝ := fun x=>q x*modelSpeed g X x+(1-q x)
  have hd : ContMDiff nativeModel 𝓘(ℝ,ℝ) ∞ d :=
    (hq.mul (modelSpeed_smooth D₀ hX)).add (contMDiff_const.sub hq)
  have hdp : ∀x,0<d x := by
    intro x
    by_cases hz : q x=0
    · simp [d,hz]
    · simpa [d] using positive_blend (hqb x) (hpos x (hqO (subset_tsupport q hz)))
  let Z : (x : CappedCylinder (U:Set P))→TangentSpace nativeModel x := fun x=>(d x)⁻¹ • X x
  have hZ : ContMDiff nativeModel nativeModel.tangent ∞ (fun x=>(⟨x,Z x⟩ : TangentBundle nativeModel _)) :=
    (hd.inv₀ (fun x=>ne_of_gt (hdp x))).smul_section (I:=nativeModel)
      (F:=Euclidean4×EuclideanSpace ℝ (Fin 1))
      (V:=fun x : CappedCylinder (U:Set P)=>TangentSpace nativeModel x) (s:=X) hX
  refine ⟨{
    p:=p,smoothP:=hp,bounds:=hpb,compact:=hpc,
    support:=hpB.trans (interior_subset.trans hBO),H:=interior C,openH:=isOpen_interior,
    contains:=hyC (mem_singleton y),subset:=interior_subset.trans (hCB.trans (interior_subset.trans hBO)),
    one:=fun x hx=>hpone x (interior_subset hx),Z:=Z,smoothZ:=hZ,normalized:=?_}⟩
  intro x hx
  have hq1 := hqone x (interior_subset (hpB hx))
  dsimp [Z,d]
  rw [hq1]
  simp

theorem normalized_rate {y : CappedCylinder (U:Set P)}
    {X : (x : CappedCylinder (U:Set P))→TangentSpace nativeModel x}
    {O : Set (CappedCylinder (U:Set P))} (A : NormalizedPatch g y X O)
    (hpos : ∀x∈O,0<modelSpeed g X x) (x : CappedCylinder (U:Set P))
    (hx : x∈tsupport A.p) : NormedSpace.fromTangentSpace (g x) (mfderiv nativeModel 𝓘(ℝ,ℝ) g x (A.Z x))= -1 := by
  rw [A.normalized x hx,map_smul]
  change (modelSpeed g X x)⁻¹ * NormedSpace.fromTangentSpace (g x) (mfderiv nativeModel 𝓘(ℝ,ℝ) g x (X x))= -1
  have hn : NormedSpace.fromTangentSpace (g x) (mfderiv nativeModel 𝓘(ℝ,ℝ) g x (X x))= -modelSpeed g X x := by
    simp only [modelSpeed,neg_neg]
    rfl
  rw [hn,mul_neg,inv_mul_cancel₀ (ne_of_gt (hpos x (A.support hx)))]

#print axioms exists_normalized_patch
#print axioms normalized_rate
end Poincare4D.PrescribedBandPatch
