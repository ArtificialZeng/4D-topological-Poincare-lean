import H2JNativeFlow
import H2JProfilePatch

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
open Set Function Topology TopologicalSpace
open scoped Manifold ContDiff

namespace Poincare4D.H2J
open Section10Skeleton OriginalCountableMorseDecomposition ProperCobordism
open H2F H2L A2X NativeComparisonTransport

variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] {U : Opens P} {seed : OriginalRealization U}
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

/-- The field-to-motion step on an entire compact, calibrated and slab-free
ridge. The proof chooses the common width and uses only one orbit flow. -/
theorem ridgeMotion_of_field {O : AnchoredOutput seed} {B X : ℕ → RelTriad U} {i : ℕ}
    {f g : W U → ℝ} (hf : ContMDiff nativeModel 𝓘(ℝ,ℝ) ∞ f) (hg : ContMDiff nativeModel 𝓘(ℝ,ℝ) ∞ g)
    {C K R : Set (W U)} (hC : IsCompact C) (hK : IsCompact K) (hR : IsOpen R)
    (hKR : K ⊆ R) (hRC : R ⊆ interior C)
    (hzero : ∀ x ∈ C, (f x,g x) = (0,0) → x ∈ interior K)
    (hcollar : C ⊆ range (boundaryCollar U).map)
    (hslabs : Disjoint C (((canonicalSlabs O B X).Yslabs i).carrier ∪
      ((canonicalSlabs O B X).Qslabs i).carrier))
    {V : NativeField U} (F : NativeFlowFamily V) (hV : ∀ x ∈ R, V x ∈ inwardDirections f g x) :
    ∃ ε > (0:ℝ), ∃ M : SlabPreservingMotion O B X i,
      (∀ t x, x ∉ C → M.move (t,x) = x) ∧
      ∀ T : Set (W U), (∀ x ∈ interior C, x ∈ T ↔ 0 ≤ f x ∧ 0 ≤ g x) →
        (M.finish '' T) ∩ interior C = {x | 0 ≤ chamfer ε (f x,g x)} ∩ interior C := by
  let d : W U → ℝ × ℝ := fun x => (f x,g x)
  let A := interior C
  have hdc : Continuous d := hf.continuous.prodMk hg.continuous
  obtain ⟨δ,hδ,G,hGo,hKG,hflow,hstay⟩ := F.uniformConfinement hK hR hKR
  obtain ⟨ε,hε,hεδ,hbox⟩ := small_profile_box hdc hC hzero hδ
  have hdepth : ∀ x ∈ A, d x ∈ profileBox ε → ∀ t, |t| ≤ ε/2 →
      F.flow (t,x) ∈ A ∧ d (F.flow (t,x)) = ((d x).1+t,(d x).2+t) := by
    intro x hx hb t ht
    have hxK : x ∈ K := interior_subset (hbox x (interior_subset hx) hb)
    have ht' : t ∈ Icc (-δ) δ := abs_le.1 (ht.trans (by linarith))
    have hs (s : ℝ) (hs : s ∈ Icc (-δ) δ) : F.flow (s,x) ∈ R := hstay ⟨hs,hKG hxK⟩
    exact ⟨hRC (hs t ht'),F.translateOn hf hg hV hδ hs t ht'⟩
  let F' := localProfileFrom hε F.flow F.zero F.add hdepth
  let H := G ∩ A
  have hH : IsOpen H := hGo.inter isOpen_interior
  have hKH : K ⊆ H := fun x hx => ⟨hKG hx,hRC (hKR hx)⟩
  have hsupport : ∀ x ∉ K, diagonalDisplacement ε (gatedDepth ε A d x) = 0 := by
    intro x hx
    apply profile_zero_off_box hε
    intro hp
    have hh := (gatedDepth_box hε).1 hp
    exact hx (interior_subset (hbox x (interior_subset hh.1) hh.2))
  have hcg : ContinuousOn (gatedDepth ε A d) H :=
    hdc.continuousOn.congr (fun _ hx => gatedDepth_inside hx.2)
  have hfG : ContinuousOn F'.flow (Icc (-ε/2) (ε/2) ×ˢ H) := by
    apply hflow.mono
    rintro ⟨t,x⟩ ⟨ht,hx⟩
    exact ⟨⟨by linarith [ht.1],by linarith [ht.2]⟩,hx.1⟩
  let M : SlabPreservingMotion O B X i := {
    move := ⟨F'.move,F'.move_continuous hε hcg hH hK.isClosed hKH hfG hsupport⟩
    start := F'.move_start
    injective := F'.move_injective hε
    off_collar := fun t _ hx => gatedProfile_fixed hε F' t (fun h => hx (hcollar (interior_subset h)))
    on_slabs := fun t _ hx => gatedProfile_fixed hε F' t
      (fun h => disjoint_left.1 hslabs (interior_subset h) hx) }
  exact ⟨ε,hε,M,fun t _ hx => gatedProfile_fixed hε F' t (fun h => hx (interior_subset h)),
    fun _ h => gatedProfile_germ hε F' h⟩

end Poincare4D.H2J
