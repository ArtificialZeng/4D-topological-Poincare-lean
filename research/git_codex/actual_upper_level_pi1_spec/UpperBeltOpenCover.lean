import CanonicalLiteralDiffeomorph
import DifferentialGeometry.Topology.ClosedBall.OpenAnnulus
import DifferentialGeometry.Topology.FundamentalGroup.Sphere

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
open Set Function Topology TopologicalSpace Metric
open scoped Manifold ContDiff Classical

namespace Poincare4D.ActualUpperLevelPi1
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Morse
open DifferentialGeometry.Topology.Morse.CellAttachment
open DifferentialGeometry.Topology.Morse.ManifoldCellAttachment
open ProperMorseHandleAttachment ProperMorseHandleCharts ActualMorseLevelSpheres
open ActualCriticalSurgeryComplement ActualCriticalBeltBarrier ActualCriticalSafeSlab
open ActualSmoothMorseNormalProducts ActualGlobalCriticalSurgeryComplement
open ActualLiteralCriticalTubeComplements ActualSmoothLiteralCriticalComplement
open ActualRegularMiddleLevelSmooth ActualRegularMiddleLevelBoundary
open ProperCobordism NativeComparisonTransport

/-- The actual positive rank-two annulus, retaining both original radii. -/
abbrev BeltAnnulus (s r : ℝ) :=
  {z : EuclideanSpace ℝ (Fin 2) // s < ‖z‖ ∧ ‖z‖ < r}

/-- Radial coordinates on the genuine two-dimensional annulus. -/
def beltAnnulusRadialHomeomorph {s r : ℝ} (hs : 0 ≤ s) :
    BeltAnnulus s r ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 × Ioo s r := by
  let E := EuclideanSpace ℝ (Fin 2)
  let S : Set E := {z | s < ‖z‖ ∧ ‖z‖ < r}
  let T : Set (Ioi (0 : ℝ)) := {t | s < t.val ∧ t.val < r}
  have hS : S ⊆ range (Subtype.val : ({0}ᶜ : Set E) → E) := by
    intro z hz
    exact ⟨⟨z,norm_pos_iff.mp (hs.trans_lt hz.1)⟩,rfl⟩
  have hT : Ioo s r ⊆ range (Subtype.val : Ioi (0 : ℝ) → ℝ) := by
    intro t ht
    exact ⟨⟨t,hs.trans_lt ht.1⟩,rfl⟩
  let e₁ : S ≃ₜ {z : ({0}ᶜ : Set E) // s < ‖z.val‖ ∧ ‖z.val‖ < r} :=
    (Topology.IsEmbedding.subtypeVal.homeomorphOfSubsetRange hS).symm
  let e₂ : {z : ({0}ᶜ : Set E) // s < ‖z.val‖ ∧ ‖z.val‖ < r} ≃ₜ
      ((univ : Set (Metric.sphere (0 : E) 1)) ×ˢ T) :=
    (homeomorphUnitSphereProd E).subtype (by
      intro z
      simp only [mem_prod,mem_univ,true_and,T,mem_ofPred_eq,
        homeomorphUnitSphereProd_apply_snd_coe])
  let e₃ : T ≃ₜ Ioo s r :=
    Topology.IsEmbedding.subtypeVal.homeomorphOfSubsetRange hT
  exact e₁.trans (e₂.trans ((Homeomorph.Set.prod univ T).trans
    ((Homeomorph.Set.univ _).prodCongr e₃)))

/-- The circle direction and nonempty radial interval give path connectedness;
no simple connectivity of this annulus is asserted. -/
theorem beltAnnulus_pathConnected {s r : ℝ} (hs : 0 ≤ s) (hsr : s < r) :
    PathConnectedSpace (BeltAnnulus s r) := by
  let : PathConnectedSpace (Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) :=
    circleSphereOneHomeomorph.surjective.pathConnectedSpace circleSphereOneHomeomorph.continuous
  let : PathConnectedSpace (Ioo s r) :=
    isPathConnected_iff_pathConnectedSpace.mp
      ((convex_Ioo s r).isPathConnected ⟨(s+r)/2,by constructor <;> linarith⟩)
  let e := beltAnnulusRadialHomeomorph (r:=r) hs
  exact e.symm.surjective.pathConnectedSpace e.symm.continuous

variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P]
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace
variable {U : Opens P} {g : CappedCylinder (U:Set P) → ℝ} {c ρ : ℝ}
  (Dq : MorseChart 5 2 two_le_five c fiveModel g)

/-- The ORIGINAL full open belt tube on the actual upper full level. -/
def upperBeltOpen : Opens (FullLevel U g (c+handleHeight Dq/2)) :=
  ⟨upperLevelToBelt Dq ⁻¹' beltTubeSet Dq,
    (isOpen_beltTubeSet Dq).preimage (upperLevelToBelt Dq).continuous⟩

/-- The original belt parametrization, changing only the endpoint height proof. -/
def upperBeltHomeomorph : BeltTubeDomain Dq ≃ₜ upperBeltOpen Dq :=
  (beltTubeHomeomorph Dq).trans
    ((upperLevelToBelt Dq).subtype (fun _=>Iff.rfl)).symm

/-- The actual unit positive sphere is the reference two-sphere with the
same vectors and inherited topology. -/
def beltSphereHomeomorph : CellBoundary 3 ≃ₜ SphereTwo :=
  Homeomorph.setCongr (by
    ext x
    change (‖x‖=1) ↔ x ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1
    exact mem_sphere_zero_iff_norm.symm)

theorem beltSphere_simplyConnected : SimplyConnectedSpace (CellBoundary 3) :=
  beltSphereHomeomorph.toHomotopyEquiv.simplyConnectedSpace

omit [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P] in
/-- The genuine open belt block is simply connected. -/
theorem beltTubeDomain_simplyConnected : SimplyConnectedSpace (BeltTubeDomain Dq) := by
  have hconv : Convex ℝ {z : EuclideanSpace ℝ (Fin 2) | ‖z‖ < handleRadius Dq} := by
    simpa [Metric.ball,dist_eq_norm] using convex_ball (0 : EuclideanSpace ℝ (Fin 2)) (handleRadius Dq)
  let : ContractibleSpace (BeltNormalDisk Dq) :=
    hconv.contractibleSpace ⟨0,by simpa using beltNormalRadius_pos Dq⟩
  let : SimplyConnectedSpace (CellBoundary 3) := beltSphere_simplyConnected
  apply simply_connected_iff_paths_homotopic.mpr
  refine ⟨inferInstance,?_⟩
  intro x y
  refine ⟨fun p q=>?_⟩
  rw [←Path.Homotopic.prod_projLeft_projRight p,←Path.Homotopic.prod_projLeft_projRight q]
  exact congrArg₂ Path.Homotopic.prod (Subsingleton.elim _ _) (Subsingleton.elim _ _)

omit [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P] in
theorem upperBeltOpen_simplyConnected : SimplyConnectedSpace (upperBeltOpen Dq) := by
  let : SimplyConnectedSpace (BeltTubeDomain Dq) := beltTubeDomain_simplyConnected Dq
  exact (upperBeltHomeomorph Dq).symm.toHomotopyEquiv.simplyConnectedSpace

variable {Dq} (hρ : 0 < ρ) (hρr : ρ < handleRadius Dq)

omit [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] in
/-- The exterior of the actual closed beta tube and the original full
open belt tube cover the ENTIRE original upper level. -/
theorem upperBelt_open_cover :
    (outgoingLiteralOpen hρ hρr : Set (FullLevel U g (c+handleHeight Dq/2))) ∪
      upperBeltOpen Dq = univ := by
  apply eq_univ_of_forall
  intro y
  by_cases ht : upperLevelToBelt Dq y ∈ closedBeltTubeImage Dq (outgoingTubeRadius Dq ρ)
  · right
    obtain ⟨w,_,he⟩ := ht
    change upperLevelToBelt Dq y ∈ beltTubeSet Dq
    rw [←he]
    exact beltTubeMap_mem Dq w
  · exact Or.inl ht

omit [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] in
/-- Exact cutoff on every ORIGINAL belt coordinate, including all of
the original chart-target and total-norm conditions. -/
theorem upperBeltHomeomorph_mem_exterior (w : BeltTubeDomain Dq) :
    (upperBeltHomeomorph Dq w).val ∈ outgoingLiteralOpen hρ hρr ↔
      outgoingTubeRadius Dq ρ < ‖w.1.val‖ := by
  change beltTubeMap Dq w ∉ closedBeltTubeImage Dq (outgoingTubeRadius Dq ρ) ↔ _
  rw [closedBeltTubeImage_eq]
  simp only [mem_ofPred_eq,beltTubeMap_mem,true_and,beltTubeMap_neg,not_le]

/-- Literal overlap of the two actual upper-level open regions. -/
def upperBeltOverlap : Opens (FullLevel U g (c+handleHeight Dq/2)) :=
  outgoingLiteralOpen hρ hρr ⊓ upperBeltOpen Dq

def beltAnnulusToUpper (w : BeltAnnulus (outgoingTubeRadius Dq ρ) (handleRadius Dq) × CellBoundary 3) :
    upperBeltOverlap hρ hρr :=
  let z : BeltTubeDomain Dq := (⟨w.1.val,w.1.property.2⟩,w.2)
  ⟨(upperBeltHomeomorph Dq z).val,
    ⟨(upperBeltHomeomorph_mem_exterior hρ hρr z).mpr w.1.property.1,
      (upperBeltHomeomorph Dq z).property⟩⟩

def upperToBeltAnnulus (x : upperBeltOverlap hρ hρr) :
    BeltAnnulus (outgoingTubeRadius Dq ρ) (handleRadius Dq) × CellBoundary 3 :=
  let z := (upperBeltHomeomorph Dq).symm ⟨x.val,x.property.2⟩
  (⟨z.1.val,⟨(upperBeltHomeomorph_mem_exterior hρ hρr z).mp (by
    change ((upperBeltHomeomorph Dq) ((upperBeltHomeomorph Dq).symm _)).val ∈ _
    rw [Homeomorph.apply_symm_apply]
    exact x.property.1),z.1.property⟩⟩,z.2)

omit [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] in
theorem beltAnnulusToUpper_continuous : Continuous (beltAnnulusToUpper hρ hρr) := by
  apply Continuous.subtype_mk
  exact continuous_subtype_val.comp ((upperBeltHomeomorph Dq).continuous.comp
    (((continuous_subtype_val.comp continuous_fst).subtype_mk _).prodMk continuous_snd))

omit [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] in
theorem upperToBeltAnnulus_continuous : Continuous (upperToBeltAnnulus hρ hρr) := by
  have hc : Continuous (fun x : upperBeltOverlap hρ hρr =>
      (upperBeltHomeomorph Dq).symm ⟨x.val,x.property.2⟩) :=
    (upperBeltHomeomorph Dq).symm.continuous.comp (continuous_subtype_val.subtype_mk _)
  exact ((continuous_subtype_val.comp (continuous_fst.comp hc)).subtype_mk _).prodMk
    (continuous_snd.comp hc)

/-- The entire actual overlap, with both directions, is exactly the positive
rank-two normal annulus times the original positive two-sphere. -/
def upperBeltOverlapHomeomorph :
    (BeltAnnulus (outgoingTubeRadius Dq ρ) (handleRadius Dq) × CellBoundary 3) ≃ₜ
      upperBeltOverlap hρ hρr where
  toFun := beltAnnulusToUpper hρ hρr
  invFun := upperToBeltAnnulus hρ hρr
  left_inv w := by
    apply Prod.ext
    · apply Subtype.ext
      change ((upperBeltHomeomorph Dq).symm
        ⟨(upperBeltHomeomorph Dq (⟨w.1.val,w.1.property.2⟩,w.2)).val,_⟩).1.val=w.1.val
      rw [Homeomorph.symm_apply_apply]
    · change ((upperBeltHomeomorph Dq).symm
        ⟨(upperBeltHomeomorph Dq (⟨w.1.val,w.1.property.2⟩,w.2)).val,_⟩).2=w.2
      rw [Homeomorph.symm_apply_apply]
  right_inv x := by
    apply Subtype.ext
    change ((upperBeltHomeomorph Dq) ((upperBeltHomeomorph Dq).symm
      ⟨x.val,x.property.2⟩)).val=x.val
    exact congrArg Subtype.val ((upperBeltHomeomorph Dq).apply_symm_apply _)
  continuous_toFun := beltAnnulusToUpper_continuous hρ hρr
  continuous_invFun := upperToBeltAnnulus_continuous hρ hρr

omit [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] in
theorem upperBeltOverlap_pathConnected : PathConnectedSpace (upperBeltOverlap hρ hρr) := by
  let : PathConnectedSpace (BeltAnnulus (outgoingTubeRadius Dq ρ) (handleRadius Dq)) :=
    beltAnnulus_pathConnected (outgoingTubeRadius_pos Dq (ρ:=ρ)).le
      (outgoingTubeRadius_lt_handleRadius hρ hρr)
  let : SimplyConnectedSpace (CellBoundary 3) := beltSphere_simplyConnected
  let e := upperBeltOverlapHomeomorph hρ hρr
  exact e.surjective.pathConnectedSpace e.continuous

end Poincare4D.ActualUpperLevelPi1
