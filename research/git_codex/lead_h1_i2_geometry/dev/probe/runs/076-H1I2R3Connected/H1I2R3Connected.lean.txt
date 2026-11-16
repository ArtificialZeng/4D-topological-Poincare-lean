import H1I2R3Exterior
import H1I2NetSurjective
import H1I2NetFrontier
noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
open Set Function Topology TopologicalSpace Metric
open scoped Manifold ContDiff ContinuousMap
namespace Poincare4D.H1.Handle.H1I2
open Section10Skeleton OriginalCountableMorseDecomposition ProperCobordism
open DifferentialGeometry.Topology NativeComparisonTransport
variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] {U : Opens P}
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

theorem neat_all_joined_of_kernel {X C : Set (W U)} (N : NeatFrontier U X)
    (hInv : Inv1 X) (hCX : C ⊆ X) (hC : IsPathConnected C)
    (L : Set (W U)) (hL : IsCompact L) (H : C(unitInterval × W U,W U))
    (hzero : ∀ w, H (0,w) = w)
    (hstay : ∀ t w, w ∉ L → H (t,w) ∈ X)
    (hend : ∀ w, w ∉ L → H (1,w) ∈ C) : ∀ x y : X, Joined x y := by
  have hreach : ∀ y : X, ∃ z : X, z.val ∈ C ∧ Joined y z := by
    intro y
    obtain ⟨b,hb,hyb⟩ := neat_component_escapes_compact N hInv y L hL
    let z : X := ⟨H (1,b.val),hstay 1 b.val hb⟩
    let γ : Path b z :=
      ⟨⟨fun t => ⟨H (t,b.val),hstay t b.val hb⟩,
        (H.continuous.comp (continuous_id.prodMk continuous_const)).subtype_mk _⟩,
        Subtype.ext (hzero b.val),rfl⟩
    exact ⟨z,hend b.val hb,hyb.trans ⟨γ⟩⟩
  intro x y
  obtain ⟨a,ha,hxa⟩ := hreach x
  obtain ⟨b,hb,hyb⟩ := hreach y
  have hab : Joined a b := ((hC.joinedIn _ ha _ hb).mono hCX).joined_subtype
  exact hxa.trans (hab.trans hyb.symm)

/-- The proper Euclidean top end forces every noncompact component of a neat
upper tail to meet one common path-connected exterior inside X. -/
theorem neat_all_joined (R : OriginalRealization U) {X : Set (W U)}
    (N : NeatFrontier U X) (hInv : Inv1 X) (h : ℕ)
    (htail : {w | R.inputs.level h ≤ R.function w} ⊆ X) : ∀ x y : X, Joined x y := by
  obtain ⟨e⟩ := R.cap_euclidean
  have hK : IsCompact ((top (U : Set P)) ⁻¹' R.exhaustion h) :=
    R.top_proper.isCompact_preimage (R.exhaustion.isCompact h)
  obtain ⟨r,hr⟩ := (hK.image e.continuous).isBounded.subset_ball (0 : Euclidean4)
  let a : ℝ := max r 0 + 1
  have ha : 0 < a := by dsimp [a]; linarith [le_max_right r 0]
  have hra : r < a := by dsimp [a]; linarith [le_max_left r 0]
  let D : Set U := e ⁻¹' {z | a ≤ ‖z‖}
  let C : Set (W U) := (top (U : Set P)) '' D
  have hD : IsPathConnected D := by
    have he : e.symm '' {z : Euclidean4 | a ≤ ‖z‖} = D := by
      ext u
      constructor
      · rintro ⟨z,hz,rfl⟩; simpa only [D,mem_preimage,mem_ofPred_eq,e.apply_symm_apply] using hz
      · intro hu; exact ⟨e u,hu,e.symm_apply_apply u⟩
    rw [← he]
    exact (pathConnected_exterior
      (Module.one_lt_rank_of_one_lt_finrank (by norm_num [Euclidean4])) ha).image e.symm.continuous
  have hC : IsPathConnected C := hD.image (top (U : Set P)).continuous
  have hCX : C ⊆ X := by
    rintro w ⟨u,hu,rfl⟩
    apply htail
    change R.inputs.level h ≤ R.function (top (U : Set P) u)
    by_contra hf
    have huK : u ∈ (top (U : Set P)) ⁻¹' R.exhaustion h := by
      rw [R.exhaustion_eq h]
      exact (lt_of_not_ge hf).le
    have hb := hr ⟨u,huK,rfl⟩
    have hn : ‖e u‖ < r := by simpa only [mem_ball,dist_zero_right] using hb
    change a ≤ ‖e u‖ at hu
    linarith
  let L := R.exhaustion (h+1) ∪ R.top_retraction ⁻¹' (e.symm '' closedBall 0 a)
  have hL : IsCompact L := (R.exhaustion.isCompact (h+1)).union
    (R.top_retraction_proper.isCompact_preimage ((isCompact_closedBall 0 a).image e.symm.continuous))
  apply neat_all_joined_of_kernel N hInv hCX hC L hL
    R.top_deformation.toHomotopy.toContinuousMap R.top_deformation.map_zero_left
  · intro t w hw
    have hw0 : w ∉ R.exhaustion (h+1) := fun hc => hw (Or.inl hc)
    have hs := (R.control h).2.1 t w hw0
    rw [R.exhaustion_eq h] at hs
    change ¬ R.function (R.top_deformation (t,w)) ≤ R.inputs.level h at hs
    apply htail
    exact (not_le.mp hs).le
  · intro w hw
    have hnot : R.top_retraction w ∉ e.symm '' closedBall 0 a :=
      fun hc => hw (Or.inr hc)
    have hout : a < ‖e (R.top_retraction w)‖ := by
      apply lt_of_not_ge
      intro hnorm
      apply hnot
      exact ⟨e (R.top_retraction w),by simpa only [mem_closedBall,dist_zero_right] using hnorm,
        e.symm_apply_apply (R.top_retraction w)⟩
    exact ⟨R.top_retraction w,hout.le,(R.top_deformation.map_one_left w).symm⟩
end Poincare4D.H1.Handle.H1I2
