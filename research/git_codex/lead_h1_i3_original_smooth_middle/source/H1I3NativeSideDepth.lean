import H1I3ControlledMiddlePaths
import HA3Flow

noncomputable section
set_option linter.unusedSectionVars false
open Set Function Topology TopologicalSpace
open scoped Manifold ContDiff ContinuousMap
namespace Poincare4D.H1.Handle.I3SmoothMiddle
open Section10Skeleton OriginalCountableMorseDecomposition ProperCobordism
open DifferentialGeometry.Topology NativeComparisonTransport DifferentialGeometry.Manifold
open I3StrictLower
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] {U : Opens P}

/-- Inward depth from the selected actual physical side. -/
def sideDepth (U : Opens P) (s : Side) (w : W U) : ℝ :=
  match s with
  | .bottom => haHeight U w
  | .top => 1-haHeight U w

theorem sideDepth_continuous (s : Side) : Continuous (sideDepth U s) := by
  cases s
  · exact haHeight_smooth.continuous
  · exact continuous_const.sub haHeight_smooth.continuous

theorem sideDepth_nonneg (s : Side) (w : W U) : 0 ≤ sideDepth U s w := by
  cases s
  · exact w.val.2.property.1
  · exact sub_nonneg.mpr w.val.2.property.2

theorem sideDepth_zero_iff (s : Side) (w : W U) : sideDepth U s w = 0 ↔ w ∈ sideSet U s := by
  cases s
  · change haHeight U w = 0 ↔ w ∈ range (bottom (U : Set P))
    rw [ha_range_bottom]
    rfl
  · change 1-haHeight U w = 0 ↔ w ∈ range (top (U : Set P))
    rw [ha_range_top]
    change 1-haHeight U w = 0 ↔ haHeight U w = 1
    constructor <;> intro h <;> linarith

theorem sideDepth_physical_interior (s : Side) {w : W U}
    (h0 : 0 < sideDepth U s w) (h1 : sideDepth U s w < 1/2) :
    w ∈ interiorStratum U := by
  cases s
  · exact interiorStratum_of_depth h0 (h1.trans (by norm_num))
  · change 0 < 1-(w.val.2:ℝ) at h0
    change 1-(w.val.2:ℝ) < 1/2 at h1
    exact interiorStratum_of_depth (by linarith) (by linarith)

theorem sideDepth_injective_base (s : Side) {x y : W U}
    (hb : haPi U x = haPi U y) (hd : sideDepth U s x = sideDepth U s y) : x = y := by
  apply Subtype.ext
  refine Prod.ext hb (Subtype.ext ?_)
  cases s
  · exact hd
  · change 1-(x.val.2:ℝ) = 1-(y.val.2:ℝ) at hd
    linarith

/-- Native half-product coordinates before the Euclidean base chart is read.
The top includes the true open cap condition on the base. -/
structure NativeSideWrite (U : Opens P) (s : Side) (p : W U) where
  base : Set P
  base_open : IsOpen base
  tip_base : haPi U p ∈ base
  write : P × ℝ → W U
  continuous_write : ContinuousOn write (base ×ˢ univ)
  smooth_write : ContMDiffOn (𝓘(ℝ,Euclidean4).prod 𝓘(ℝ)) nativeModel ∞ write
    (base ×ˢ Ico 0 (1/2))
  base_exact : ∀ q ∈ base ×ˢ Ico 0 (1/2), haPi U (write q) = q.1
  depth_exact : ∀ q ∈ base ×ˢ Ico 0 (1/2), sideDepth U s (write q) = q.2

theorem native_side_write_exists (s : Side) {p : W U} (hp : p ∈ sideSet U s) :
    Nonempty (NativeSideWrite U s p) := by
  cases s with
  | bottom =>
    exact ⟨⟨univ,isOpen_univ,mem_univ _,haIb U,haIb_continuous.continuousOn,
      haIb_smooth,fun _ _ => rfl,fun q hq => haHeight_haIb q hq.2.1 hq.2.2.le⟩⟩
  | top =>
    obtain ⟨v,rfl⟩ := hp
    let e := openSubtypePartialDiffeomorph (𝓘(ℝ,Euclidean4)) U ⟨v⟩
    have ht : e.target = (U : Set P) := openSubtypePartialDiffeomorph_target _ _ _
    have htBase (x : P) (hx : x ∈ (U : Set P)) : x ∈ e.symm.source := by
      change x ∈ e.target
      rwa [ht]
    let f : P × ℝ → ↥U × ℝ := fun y => (e.symm y.1,y.2)
    have hSmooth : ContMDiffOn (𝓘(ℝ,Euclidean4).prod 𝓘(ℝ))
        (𝓘(ℝ,Euclidean4).prod 𝓘(ℝ)) ∞ f ((U : Set P) ×ˢ Ico 0 (1/2)) := by
      exact (e.symm.contMDiffOn.comp contMDiffOn_fst (fun q hq => htBase q.1 hq.1)).prodMk
        contMDiffOn_snd
    have hCont : ContinuousOn f ((U : Set P) ×ˢ univ) :=
      (e.symm.contMDiffOn.continuousOn.comp continuous_fst.continuousOn
        (fun q hq => htBase q.1 hq.1)).prodMk continuous_snd.continuousOn
    have hIt : Continuous (haIt U) := by
      unfold haIt
      fun_prop
    let wr := haIt U ∘ f
    have hSm : ContMDiffOn (𝓘(ℝ,Euclidean4).prod 𝓘(ℝ)) nativeModel ∞ wr
        ((U : Set P) ×ˢ Ico 0 (1/2)) :=
      (haIt_smooth (U := U)).comp hSmooth
        (fun q hq => ⟨mem_univ _,hq.2.1,hq.2.2.le.trans (by norm_num)⟩)
    refine ⟨⟨U,U.isOpen,v.property,wr,hIt.comp_continuousOn hCont,hSm,?_,?_⟩⟩
    · intro q hq
      change (e.symm q.1).val = q.1
      exact e.right_inv (ht.symm ▸ hq.1)
    · intro q hq
      change 1-haHeight U (haIt U (f q)) = q.2
      rw [haHeight_haIt _ hq.2.1 (hq.2.2.le.trans (by norm_num))]
      ring

theorem NativeSideWrite.tip_exact {s : Side} {p : W U} (D : NativeSideWrite U s p)
    (hp : p ∈ sideSet U s) : D.write (haPi U p,0) = p := by
  have h : (haPi U p, (0:ℝ)) ∈ D.base ×ˢ Ico 0 (1/2) :=
    ⟨D.tip_base,le_rfl,by norm_num⟩
  apply sideDepth_injective_base s (D.base_exact _ h)
  rw [D.depth_exact _ h,(sideDepth_zero_iff s p).mpr hp]

end Poincare4D.H1.Handle.I3SmoothMiddle
