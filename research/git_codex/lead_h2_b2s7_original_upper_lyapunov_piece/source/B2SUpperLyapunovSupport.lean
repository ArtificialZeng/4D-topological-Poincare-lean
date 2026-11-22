import B2SUpperLyapunovPiece

noncomputable section
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff Classical

namespace Poincare4D.B2S

open ProperCobordism Section10Skeleton NativeComparisonTransport ProperMorseHandleCharts
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Morse.CellAttachment
open DifferentialGeometry.Topology.GradientLikeStrip NativeRelativeCriticalSwap UpperTransverse

variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P] {U : Opens P}
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

private local instance fiveIsManifold : IsManifold fiveModel ∞ (W U) := by
  change IsManifold (nativeModel.transContinuousLinearEquiv fiveCoordinates) ∞ _
  infer_instance

variable {Z : RelTriad U} {D : BoundaryData Z} {S : MorseState D}
  {C : NativePair S} {X : OneCrossing C} {B : OriginalCommonRegularTube X}

open scoped BigOperators

/-- A finite subcover of compact K supplies a smooth compactly supported
cutoff that equals one on an open neighborhood of K. -/
private theorem exists_upperSpatialCutoff {K O : Set (W U)} (hK : IsCompact K)
    (hO : IsOpen O) (hKO : K ⊆ O) :
    ∃ (χ : W U → ℝ) (N : Set (W U)), IsOpen N ∧ K ⊆ N ∧ N ⊆ O ∧
      ContMDiff fiveModel 𝓘(ℝ,ℝ) ∞ χ ∧ HasCompactSupport χ ∧ tsupport χ ⊆ O ∧
      EqOn χ 1 N ∧ ∀ x, χ x ∈ Icc (0 : ℝ) 1 := by
  have hl (z : W U) : ∃ b : SmoothBumpFunction fiveModel z, z ∈ K →
      tsupport b ⊆ O := by
    let U₀ := if z ∈ K then O else univ
    have hU : U₀ ∈ 𝓝 z := by
      by_cases hz : z ∈ K
      · simpa only [U₀, ite_eq_left hz] using hO.mem_nhds (hKO hz)
      · simp [U₀,hz]
    obtain ⟨b,_,hb⟩ := (SmoothBumpFunction.nhds_basis_tsupport (I := fiveModel) z).mem_iff.mp hU
    exact ⟨b,fun hz => by simpa only [U₀,ite_eq_left hz] using hb⟩
  choose b hb using hl
  let A := fun z => interior {x | (b z : W U → ℝ) x = 1}
  have hA : ∀ z ∈ K, A z ∈ 𝓝 z := by
    intro z _
    exact isOpen_interior.mem_nhds (mem_interior_iff_mem_nhds.mpr (b z).eventuallyEq_one)
  obtain ⟨F,hFK,hKF⟩ := hK.elim_nhds_subcover A hA
  let N := ⋃ z ∈ F, A z
  let χ : W U → ℝ := fun x => 1 - ∏ z ∈ F, (1 - (b z : W U → ℝ) x)
  let L := ⋃ z ∈ F, tsupport (b z : W U → ℝ)
  have hL : IsCompact L := F.isCompact_biUnion fun z _ => (b z).hasCompactSupport
  have hLO : L ⊆ O := by
    intro x hx
    obtain ⟨z,hz,hxz⟩ := mem_iUnion₂.mp hx
    exact hb z (hFK z hz) hxz
  have hχL : tsupport χ ⊆ L := by
    apply closure_minimal _ hL.isClosed
    intro x hx
    by_contra h
    have hb₀ (z : W U) (hz : z ∈ F) : (b z : W U → ℝ) x = 0 :=
      image_eq_zero_of_notMem_tsupport (fun hz' => h (mem_iUnion₂.mpr ⟨z,hz,hz'⟩))
    have hpr : (∏ z ∈ F, (1 - (b z : W U → ℝ) x)) = ∏ z ∈ F, (1 : ℝ) :=
      Finset.prod_congr rfl fun z hz => by rw [hb₀ z hz,sub_zero]
    exact hx (by simp [χ,hpr])
  have hχ1 : EqOn χ 1 N := by
    intro x hx
    obtain ⟨z,hz,hxz⟩ := mem_iUnion₂.mp hx
    have hz1 : x ∈ {x | (b z : W U → ℝ) x = 1} :=
      interior_subset (s := {x | (b z : W U → ℝ) x = 1}) hxz
    change (b z : W U → ℝ) x = 1 at hz1
    change χ x = 1
    unfold χ
    rw [Finset.prod_eq_zero hz (by rw [hz1,sub_self]),sub_zero]
  have hNO : N ⊆ O := by
    intro x hx
    have hmem : x ∈ Function.support χ := by
      rw [Function.mem_support, hχ1 hx]
      exact one_ne_zero
    exact hLO (hχL (subset_closure hmem))
  have hpro : ContMDiff fiveModel 𝓘(ℝ,ℝ) ∞ (fun x => ∏ z ∈ F, (1 - (b z : W U → ℝ) x)) :=
    ContMDiff.prod fun z _ => contMDiff_const.sub (b z).contMDiff
  refine ⟨χ,N,isOpen_iUnion fun _ => isOpen_iUnion fun _ => isOpen_interior,hKF,hNO,
    contMDiff_const.sub hpro,hL.of_isClosed_subset isClosed_closure hχL,hχL.trans hLO,hχ1,?_⟩
  intro x
  have h₀ : 0 ≤ ∏ z ∈ F, (1 - (b z : W U → ℝ) x) := Finset.prod_nonneg fun z _ =>
    sub_nonneg.mpr (b z).le_one
  have h₁ : ∏ z ∈ F, (1 - (b z : W U → ℝ) x) ≤ 1 :=
    Finset.prod_le_one₀ (fun z _ => sub_nonneg.mpr (b z).le_one) (fun z _ => by linarith [(b z).nonneg (x := x)])
  exact ⟨sub_nonneg.mpr h₁,by dsimp [χ]; linarith⟩

variable {A : OriginalCommonBlendCutoffs B} {R : OriginalCommonCalibratedPatch A}
  {L : OriginalCentralLyapunovPatch R} (Q : OriginalUpperLyapunovPiece B L)

/-- The q branch can use one supported scalar plateau in the actual
protected carrier. The original compact central blend stays fixed. -/
structure OriginalUpperSupportedProfiles where
  χ : W U → ℝ
  O : Set (W U)
  open_O : IsOpen O
  plateau_contains : Q.carrier ⊆ O
  room : O ⊆ upperLyapunovRoom B A
  χ_smooth : ContMDiff fiveModel 𝓘(ℝ,ℝ) ∞ χ
  χ_compact : HasCompactSupport χ
  χ_support : tsupport χ ⊆ upperLyapunovRoom B A
  χ_one : EqOn χ 1 O

theorem exists_originalUpperSupportedProfiles :
    Nonempty (OriginalUpperSupportedProfiles Q) := by
  obtain ⟨χ,O,hO,hK,hG,hs,hcomp,ht,hχ,_⟩ := exists_upperSpatialCutoff Q.carrier_compact
    (isOpen_upperLyapunovRoom B A) Q.carrier_in_room
  exact ⟨⟨χ,O,hO,hK,hG,hs,hcomp,ht,hχ⟩⟩

namespace OriginalUpperSupportedProfiles

variable {Q} (E : OriginalUpperSupportedProfiles Q)

def axial (x : W U) : ℝ := E.χ x * B.qCalibrated x
def quadratic (η : ℝ) (x : W U) : ℝ := E.χ x * B.qQuadratic η x

omit [T2Space P] in
private theorem smooth_mul {f : W U → ℝ}
    (hf : ContMDiffOn fiveModel 𝓘(ℝ,ℝ) ∞ f (upperLyapunovRoom B A))
    (hG : IsOpen (upperLyapunovRoom B A)) :
    ContMDiff fiveModel 𝓘(ℝ,ℝ) ∞ (fun x => E.χ x * f x) := by
  intro x
  by_cases hx : x ∈ upperLyapunovRoom B A
  · exact E.χ_smooth.contMDiffAt.mul (hf.contMDiffAt (hG.mem_nhds hx))
  · have H : IsOpen (tsupport E.χ)ᶜ := (isClosed_tsupport _).isOpen_compl
    have hs : x ∈ (tsupport E.χ)ᶜ := fun hy => hx (E.χ_support hy)
    have hzero : (fun y => E.χ y * f y) =ᶠ[𝓝 x] (fun _ => (0 : ℝ)) := by
      filter_upwards [H.mem_nhds hs] with y hy
      have hχ : E.χ y = 0 := image_eq_zero_of_notMem_tsupport hy
      rw [hχ,zero_mul]
    exact contMDiffAt_const.congr_of_eventuallyEq hzero

theorem smooth (η : ℝ) :
    ContMDiff fiveModel 𝓘(ℝ,ℝ) ∞ E.axial ∧ ContMDiff fiveModel 𝓘(ℝ,ℝ) ∞ (E.quadratic η) :=
  ⟨E.smooth_mul ((qHeightCoordinate_smooth B.upper).mono (fun _ hx => hx.2.2.1))
      (isOpen_upperLyapunovRoom B A),
    E.smooth_mul ((upperTransversePotential_smooth B.upper η).mono (fun _ hx => hx.2.2.1.1))
      (isOpen_upperLyapunovRoom B A)⟩

omit [T2Space P] in
theorem support_safe (η : ℝ) :
    HasCompactSupport E.axial ∧ HasCompactSupport (E.quadratic η) ∧
    tsupport E.axial ∪ tsupport (E.quadratic η) ⊆ interior Z.carrier \ closure D.N := by
  have ha : tsupport E.axial ⊆ tsupport E.χ := tsupport_mul_subset_left
  have hq : tsupport (E.quadratic η) ⊆ tsupport E.χ := tsupport_mul_subset_left
  exact ⟨E.χ_compact.of_isClosed_subset (isClosed_tsupport _) ha,
    E.χ_compact.of_isClosed_subset (isClosed_tsupport _) hq,
    (union_subset ha hq).trans (E.χ_support.trans fun _ hx => hx.1.1)⟩

omit [T2Space P] in
theorem zero_on_protected_collar (η : ℝ) :
    EqOn E.axial 0 (closure D.N) ∧ EqOn (E.quadratic η) 0 (closure D.N) := by
  have h := (E.support_safe η).2.2
  exact ⟨fun _ hx => image_eq_zero_of_notMem_tsupport (fun hz => (h (Or.inl hz)).2 hx),
    fun _ hx => image_eq_zero_of_notMem_tsupport (fun hz => (h (Or.inr hz)).2 hx)⟩

omit [T2Space P] in
theorem plateau_germs {x : W U} (hx : x ∈ E.O) (η : ℝ) :
    E.axial =ᶠ[𝓝 x] B.qCalibrated ∧ E.quadratic η =ᶠ[𝓝 x] B.qQuadratic η := by
  constructor <;> filter_upwards [E.open_O.mem_nhds hx] with y hy <;>
    simp only [axial,quadratic,E.χ_one hy,Pi.one_apply,one_mul]

omit [T2Space P] in
theorem plateau_rates {x : W U} (hx : x ∈ E.O) (η : ℝ) :
    dfV fiveModel E.axial C.strip.V x = dfV fiveModel B.qCalibrated C.strip.V x ∧
      dfV fiveModel (E.quadratic η) C.strip.V x = dfV fiveModel (B.qQuadratic η) C.strip.V x := by
  obtain ⟨ha,hq⟩ := E.plateau_germs hx η
  constructor
  · unfold dfV
    rw [ha.mfderiv_eq (I := fiveModel) (I' := 𝓘(ℝ,ℝ)),ha.eq_of_nhds]
    rfl
  · unfold dfV
    rw [hq.mfderiv_eq (I := fiveModel) (I' := 𝓘(ℝ,ℝ)),hq.eq_of_nhds]
    rfl

theorem rate_signs {x : W U} (hx : x ∈ E.O) {η : ℝ} (hη : 0 < η) :
    0 ≤ dfV fiveModel (E.quadratic η) C.strip.V x ∧
    (x ∉ closure (range X.gamma) →
      0 < dfV fiveModel (E.quadratic η) C.strip.V x ∨
        (dfV fiveModel (E.quadratic η) C.strip.V x = 0 ∧
          0 < dfV fiveModel E.axial C.strip.V x)) ∧
    (x ∈ closure (range X.gamma) →
      dfV fiveModel (E.quadratic η) C.strip.V x = 0 ∧
        (x ≠ C.q → dfV fiveModel E.axial C.strip.V x < 0)) := by
  rw [(E.plateau_rates hx η).1,(E.plateau_rates hx η).2]
  exact upperLyapunov_signs B (E.room hx) hη

theorem endpoint_rates (η : ℝ) :
    dfV fiveModel (E.quadratic η) C.strip.V C.q = 0 ∧
      dfV fiveModel E.axial C.strip.V C.q = 0 := by
  have hx : C.q ∈ Q.carrier := Or.inr (subset_closure Q.endpoint_mem)
  have hO := E.plateau_contains hx
  rw [(E.plateau_rates hO η).1,(E.plateau_rates hO η).2]
  exact upper_endpoint_rates B (E.room hO) η

theorem mixed_profile_noncritical {x : W U} (hx : x ∈ E.O) (η : ℝ)
    {μ : ℝ} (hμ : 0 < μ) :
    mfderiv fiveModel 𝓘(ℝ,ℝ) (fun y => E.quadratic η y + μ * E.axial y) x ≠ 0 := by
  have he : (fun y => E.quadratic η y + μ * E.axial y) =ᶠ[𝓝 x]
      qProfilePotential B.upper η μ := by
    obtain ⟨ha,hq⟩ := E.plateau_germs hx η
    filter_upwards [ha,hq] with y hay hqy
    change _ = B.qQuadratic η y + μ * B.qCalibrated y
    rw [hay,hqy]
  intro h
  apply upperProfile_mfderiv_ne_zero B (E.room hx) η hμ
  ext v
  have hv := DFunLike.congr_fun (he.mfderiv_eq (I := fiveModel) (I' := 𝓘(ℝ,ℝ))) v
  rw [h] at hv
  exact hv.symm

omit [T2Space P] in
theorem equality_on_old_pure_q_overlap (η : ℝ) :
    EqOn E.axial A.centralAxial (E.O ∩ Q.overlap) ∧
      EqOn (E.quadratic η) (A.centralQuadratic η) (E.O ∩ Q.overlap) := by
  constructor <;> intro x hx
  · exact (E.plateau_germs hx.1 η).1.eq_of_nhds.trans ((Q.overlap_eq_pure_q η).1 hx.2).symm
  · exact (E.plateau_germs hx.1 η).2.eq_of_nhds.trans ((Q.overlap_eq_pure_q η).2 hx.2).symm

theorem overlap_contains_start : commonCenter B Q.start ∈ E.O ∩ Q.overlap :=
  ⟨E.plateau_contains (interior_subset Q.overlap_center.1.2),Q.overlap_center⟩

end OriginalUpperSupportedProfiles

theorem exists_originalUpperSupportedLyapunovPiece (L : OriginalCentralLyapunovPatch R)
    (hclear : closure (range X.gamma) ⊆ interior Z.carrier \ closure D.N) :
    ∃ Q : OriginalUpperLyapunovPiece B L, Nonempty (OriginalUpperSupportedProfiles Q) := by
  obtain ⟨Q⟩ := exists_originalUpperLyapunovPiece B L hclear
  exact ⟨Q,exists_originalUpperSupportedProfiles Q⟩

end Poincare4D.B2S
