import TriadRegularizationTargetR2
noncomputable section
set_option autoImplicit false
open Set Function Topology TopologicalSpace
open scoped Manifold ContDiff ContinuousMap
namespace Poincare4D.CompactTriadInterfaceR2
open ProperCobordism OriginalCountableMorseDecomposition CountableBufferedAttachments
open CompactTriadInterface
variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] {U : Opens P}
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

theorem subset_sublevelR2 (R : OriginalRealization U) (K : Set (W U))
    (n : ℕ) (h : K ⊆ R.exhaustion n) (x : K) : R.function x.val ≤ R.inputs.level n := by
  have hx := h x.property
  rw [R.exhaustion_eq n] at hx
  exact hx

def compactLiftR2 (R : OriginalRealization U) (K : Set (W U))
    (n : ℕ) (h : K ⊆ R.exhaustion n) : C(K, OriginalStage R n) :=
  let S := stages R.inputs R.data.smooth R.data.sublevels R.bottom_baseline R.top_baseline n
  { toFun := fun x => S.homeo.symm ⟨x.val, subset_sublevelR2 R K n h x⟩
    continuous_toFun := S.homeo.symm.continuous.comp (continuous_subtype_val.subtype_mk _) }


theorem compactLift_pointR2 (R : OriginalRealization U) (K : Set (W U))
    (n : ℕ) (h : K ⊆ R.exhaustion n) (x : K) :
    R.realization (colimitInclusion R.inputs R.data.smooth R.data.sublevels
      R.bottom_baseline R.top_baseline n (compactLiftR2 R K n h x)) = x.val := by
  rw [R.point]
  change ((stages R.inputs R.data.smooth R.data.sublevels R.bottom_baseline R.top_baseline n).homeo
    ((stages R.inputs R.data.smooth R.data.sublevels R.bottom_baseline R.top_baseline n).homeo.symm
      ⟨x.val, subset_sublevelR2 R K n h x⟩)).val = x.val
  rw [Homeomorph.apply_symm_apply]

/-- The repaired, actually supplied part of Section C of the review. -/
theorem compactStageComparisonTargetR2_holds : compactStageComparisonTargetR2 := by
  intro P _ _ _ _ U R K hK
  obtain ⟨n, hn⟩ := R.exhaustion.exists_superset_of_isCompact hK
  exact ⟨⟨n, compactLiftR2 R K n hn, compactLift_pointR2 R K n hn⟩⟩

def canonicalExportR2 {Z : CompactTriad U} {D : RelativeFiltration Z}
    {H : HandleHomology D} (S : CanonicalSphereRecordR2 D H) :
    CanonicalCoefficientExportR2 S := ⟨S.boundary, rfl⟩

def originalBandR2 (R : OriginalRealization U) (a b : ℝ) : Set (W U) :=
  {x | a ≤ R.function x ∧ R.function x ≤ b}

theorem originalBand_compactR2 (R : OriginalRealization U) (a b : ℝ) :
    IsCompact (originalBandR2 R a b) := by
  have hlow : IsClosed {x : W U | a ≤ R.function x} :=
    isClosed_le (continuous_const : Continuous (fun _ : W U => a)) R.data.smooth.continuous
  have heq : originalBandR2 R a b = {x : W U | R.function x ≤ b} ∩
      {x : W U | a ≤ R.function x} := by
    ext x
    exact and_comm
  rw [heq]
  exact (R.data.sublevels b).inter_right hlow


/-- A characteristic corner may move from a regular cut to the final upper
face. R1 incorrectly required these two different realizations to be equal. -/
theorem corner_requires_transportR2 {R : OriginalRealization U}
    {T Z : CompactTriad U} {D : RelativeFiltration T}
    (F : RegularComparisonR2 R T Z D) (j : Fin D.three)
    (q : Handle 3) (hf : q ∈ Foot 3) (hg : q ∈ FreeFace 3) :
    (F.middle (D.threeLayer.attach (j,⟨q,hf⟩)).val).val ≠
      F.final (D.threeLayer.cells (j,q)) := by
  have hchar : D.threeLayer.cells (j,q) ∈ T.upper := by
    rw [D.threeLayer.upper_eq]
    exact Or.inr ⟨(j,q),hg,rfl⟩
  have hfinal := F.upper _ ((F.final_upper _).mp hchar)
  have hmiddle := (F.middle_upper _).mp (D.threeLayer.attach (j,⟨q,hf⟩)).property
  intro he
  have hsame := congrArg F.function he
  rw [hfinal, hmiddle] at hsame
  linarith [F.cut_order.2.2]

end Poincare4D.CompactTriadInterfaceR2
#print axioms Poincare4D.CompactTriadInterfaceR2.compactStageComparisonTargetR2_holds
