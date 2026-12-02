import B2SCommonRegularRead
import Mathlib.Geometry.Manifold.BumpFunction
noncomputable section
open Set Function Filter Topology TopologicalSpace Metric
open scoped Manifold ContDiff Classical

namespace Poincare4D.B2S

open ProperCobordism Section10Skeleton NativeComparisonTransport ProperMorseHandleCharts
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Morse
open DifferentialGeometry.Topology.GradientLikeStrip
open DifferentialGeometry.Topology.Morse.CellAttachment
open NativeRelativeCriticalSwap LowerModel

variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P] {U : Opens P}
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

private local instance fiveIsManifold : IsManifold fiveModel ∞ (W U) := by
  change IsManifold (nativeModel.transContinuousLinearEquiv fiveCoordinates) ∞ _
  infer_instance

variable {Z : RelTriad U} {D : BoundaryData Z} {S : MorseState D} {C : NativePair S}

variable {X : OneCrossing C}

open scoped BigOperators

/-- A finite subcover of compact K supplies a smooth compactly supported
cutoff that equals one on an open neighborhood of K. -/
private theorem exists_commonSpatialCutoff {K O : Set (W U)} (hK : IsCompact K)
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

/-- Increasing upper weight, with both plateaus specified in the actual height. -/
def commonHeightWeight (a b : ℝ) (s : ℝ) : ℝ :=
  Real.smoothTransition ((s-a)/(b-a))

theorem commonHeightWeight_smooth (a b : ℝ) : ContDiff ℝ ∞ (commonHeightWeight a b) :=
  Real.smoothTransition.contDiff.comp ((contDiff_id.sub contDiff_const).div_const _)

structure OriginalCommonBlendCutoffs (B : OriginalCommonRegularTube X) where
  a : ℝ
  b : ℝ
  lo : ℝ
  hi : ℝ
  order : B.cp < a ∧ a < lo ∧ lo < hi ∧ hi < b ∧ b < B.cq
  K : Set (W U)
  K_eq : K = (fun s => commonRegularMove C B.cp s (X.gamma B.lower.sectionData.τ)) '' Icc a b
  compact_K : IsCompact K
  O : Set (W U)
  open_O : IsOpen O
  K_in_O : K ⊆ O
  O_in_domain : O ⊆ B.domain
  χ : W U → ℝ
  χ_smooth : ContMDiff fiveModel 𝓘(ℝ,ℝ) ∞ χ
  χ_compact : HasCompactSupport χ
  χ_support : tsupport χ ⊆ B.domain
  χ_one : EqOn χ 1 O
  χ_mem : ∀ x, χ x ∈ Icc (0 : ℝ) 1

theorem exists_originalCommonBlendCutoffs (B : OriginalCommonRegularTube X) :
    Nonempty (OriginalCommonBlendCutoffs B) := by
  let a := B.cp + (B.cq - B.cp) / 5
  let b := B.cp + 4 * (B.cq - B.cp) / 5
  let lo := B.cp + 2 * (B.cq - B.cp) / 5
  let hi := B.cp + 3 * (B.cq - B.cp) / 5
  have hg : B.cp < B.cq := B.height_order
  have h : B.cp < a ∧ a < lo ∧ lo < hi ∧ hi < b ∧ b < B.cq := by
    dsimp [a,b,lo,hi]
    exact ⟨by linarith,by linarith,by linarith,by linarith,by linarith⟩
  let G := fun s => commonRegularMove C B.cp s (X.gamma B.lower.sectionData.τ)
  let K := G '' Icc a b
  have hK : IsCompact K := isCompact_Icc.image
    ((originalFlow_joint_continuous C).comp ((continuous_const.sub continuous_id).prodMk continuous_const))
  have hKD : K ⊆ B.domain := by
    rintro _ ⟨s,hs,rfl⟩
    exact B.center s ⟨h.1.trans_le hs.1,hs.2.trans_lt h.2.2.2.2⟩
  obtain ⟨χ,O,hO,hKO,hOD,hχ,hχc,hχD,hone,hmem⟩ :=
    exists_commonSpatialCutoff hK B.open_tube hKD
  exact ⟨⟨a,b,lo,hi,h,K,rfl,hK,O,hO,hKO,hOD,χ,hχ,hχc,hχD,hone,hmem⟩⟩

namespace OriginalCommonBlendCutoffs

variable {B : OriginalCommonRegularTube X} (A : OriginalCommonBlendCutoffs B)

def weightP (x : W U) : ℝ := A.χ x * (1 - commonHeightWeight A.lo A.hi (S.f x))
def weightQ (x : W U) : ℝ := A.χ x * commonHeightWeight A.lo A.hi (S.f x)

omit [T2Space P] in
theorem weights_smooth :
    ContMDiff fiveModel 𝓘(ℝ,ℝ) ∞ A.weightP ∧ ContMDiff fiveModel 𝓘(ℝ,ℝ) ∞ A.weightQ := by
  have h := (commonHeightWeight_smooth A.lo A.hi).comp_contMDiff (original_height_smooth_five S)
  exact ⟨A.χ_smooth.mul (contMDiff_const.sub h),A.χ_smooth.mul h⟩

omit [T2Space P] in
theorem weights_support :
    (HasCompactSupport A.weightP ∧ tsupport A.weightP ⊆ B.domain) ∧
      (HasCompactSupport A.weightQ ∧ tsupport A.weightQ ⊆ B.domain) := by
  have hp : tsupport A.weightP ⊆ tsupport A.χ := tsupport_mul_subset_left
  have hq : tsupport A.weightQ ⊆ tsupport A.χ := tsupport_mul_subset_left
  exact ⟨⟨A.χ_compact.of_isClosed_subset (isClosed_tsupport _) hp,hp.trans A.χ_support⟩,
    ⟨A.χ_compact.of_isClosed_subset (isClosed_tsupport _) hq,hq.trans A.χ_support⟩⟩

omit [T2Space P] in
theorem weights_overlap {s : ℝ} (hs : s ∈ Ioo A.lo A.hi) :
    let x := commonRegularMove C B.cp s (X.gamma B.lower.sectionData.τ)
    0 < A.weightP x ∧ 0 < A.weightQ x ∧ A.weightP x + A.weightQ x = 1 := by
  let x := commonRegularMove C B.cp s (X.gamma B.lower.sectionData.τ)
  have hi : s ∈ Icc A.a A.b :=
    ⟨A.order.2.1.le.trans hs.1.le,hs.2.le.trans A.order.2.2.2.1.le⟩
  have hx : x ∈ A.K := by rw [A.K_eq]; exact mem_image_of_mem _ hi
  have hχ : A.χ x = 1 := A.χ_one (A.K_in_O hx)
  have hy : X.gamma B.lower.sectionData.τ ∈ B.sectionP :=
    ⟨B.orbit_in_V, B.lower.sectionData.section_height⟩
  have hf : S.f x = s := B.move_height _ hy _
    ⟨A.order.1.le.trans hi.1,hi.2.trans A.order.2.2.2.2.le⟩
  have hgap : 0 < A.hi - A.lo := sub_pos.mpr A.order.2.2.1
  have h₀ : 0 < (s - A.lo) / (A.hi - A.lo) := div_pos (sub_pos.mpr hs.1) hgap
  have h₁ : (s - A.lo) / (A.hi - A.lo) < 1 :=
    (div_lt_one hgap).mpr (by linarith [hs.2])
  have hpos : 0 < commonHeightWeight A.lo A.hi s := Real.smoothTransition.pos_of_pos h₀
  have hlt : commonHeightWeight A.lo A.hi s < 1 := Real.smoothTransition.lt_one_of_lt_one h₁
  change 0 < A.weightP x ∧ 0 < A.weightQ x ∧ A.weightP x + A.weightQ x = 1
  rw [weightP,weightQ,hχ,hf,one_mul,one_mul]
  exact ⟨sub_pos.mpr hlt,hpos,by ring⟩

end OriginalCommonBlendCutoffs
end Poincare4D.B2S
