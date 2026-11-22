import H1I3MarkedCircleSmooth
import H1I3MarkedDiskCircleSource

noncomputable section
set_option linter.unusedSectionVars false
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff ContinuousMap
namespace Poincare4D.H1.Handle.I3AttachingCircle
open Section10Skeleton OriginalCountableMorseDecomposition ProperCobordism
open DifferentialGeometry.Topology NativeComparisonTransport DifferentialGeometry.Manifold
open I3Middle I3StrictLower I3SmoothMiddle I3NativePeriodic I3UpperSide
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

section Longitude
variable {M : Type*} [TopologicalSpace M] {p q : M}

def longitudePath (c : Path p q) : Path p q :=
  c.reparam longitude longitude_continuous longitude_zero longitude_one

def longitudeHom (c : Path p q) : c.Homotopy (longitudePath c) :=
  Path.Homotopy.reparam c longitude longitude_continuous longitude_zero longitude_one

theorem longitudeHom_mem (c : Path p q) {G : Set M} (h : ∀ t, c t ∈ G)
    (z : I × I) : longitudeHom c z ∈ G := h _

theorem longitudePath_range (c : Path p q) : range (longitudePath c) = range c := by
  change range (c ∘ longitude) = range c
  rw [range_comp,longitude_surjective.range_eq,image_univ]
end Longitude

variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] {U : Opens P} {s : Side} {p q : W U}
  {R : OriginalRealization U} {m b : ℕ} {X : Set (W U)}
  {N : NeatFrontier U X} {L A : Path p q} {T : PreparedTipPair R m b N s L A}
  {D : EmbeddedLowerMiddle T}
  (E : FullLowerEmbedding D) (K : FullUpperEmbedding T)

/-- Literal regular attaching circle on the complex unit-circle source. -/
def diskBoundaryRead : Circle → W U := actualCircle E K ∘ markedCircleParam.symm

theorem diskBoundaryRead_smooth : ContMDiff (𝓡 1) nativeModel ∞ (diskBoundaryRead E K) :=
  (actualCircle_smooth E K).comp markedCircleParam.symm.contMDiff

theorem diskBoundaryRead_embedding : IsEmbedding (diskBoundaryRead E K) :=
  (actualCircle_embedding E K).comp markedCircleParam.symm.toHomeomorph.isEmbedding

theorem diskBoundaryRead_derivative_injective (z : Circle) :
    Injective (mfderiv (𝓡 1) nativeModel (diskBoundaryRead E K) z) := by
  let d := markedCircleParam
  have hd : d ∘ d.symm = id := funext d.apply_symm_apply
  have hc := mfderiv_comp z
    (d.contMDiff.mdifferentiableAt (by simp) (x := d.symm z))
    (d.symm.contMDiff.mdifferentiableAt (by simp) (x := z))
  rw [hd,mfderiv_id] at hc
  have hleft : LeftInverse (mfderiv 𝓘(ℝ) (𝓡 1) d (d.symm z))
      (mfderiv (𝓡 1) 𝓘(ℝ) d.symm z) := fun v => (congrArg (fun e => e v) hc).symm
  change Injective (mfderiv (𝓡 1) nativeModel (actualCircle E K ∘ d.symm) z)
  rw [mfderiv_comp z ((actualCircle_smooth E K).mdifferentiableAt (by simp))
    (d.symm.contMDiff.mdifferentiableAt (by simp))]
  exact (actualCircle_derivative_injective E K (d.symm z)).comp hleft.injective

theorem diskBoundaryRead_lower (t : I) :
    diskBoundaryRead E K (diskLowerSource t) = longitudePath E.improved.lower t := by
  unfold diskBoundaryRead diskLowerSource
  rw [Function.comp_apply,Diffeomorph.symm_apply_apply]
  exact circleRead_lower E.improved.lower K.upper (longitude t)

theorem diskBoundaryRead_upper (t : I) :
    diskBoundaryRead E K (diskUpperSource t) = longitudePath K.upper t := by
  unfold diskBoundaryRead diskUpperSource
  rw [Function.comp_apply,Diffeomorph.symm_apply_apply]
  exact circleRead_upper E.improved.lower K.upper (longitude t)

theorem diskBoundaryRead_left_mark : diskBoundaryRead E K (-1) = p := by
  unfold diskBoundaryRead
  rw [← markedCircleParam_zero,Function.comp_apply,Diffeomorph.symm_apply_apply]
  exact actualCircle_start E K

theorem diskBoundaryRead_right_mark : diskBoundaryRead E K 1 = q := by
  unfold diskBoundaryRead
  rw [← markedCircleParam_half,Function.comp_apply,Diffeomorph.symm_apply_apply]
  exact actualCircle_half E K

theorem diskBoundaryRead_range_eq :
    range (diskBoundaryRead E K) = range (actualCircle E K) := by
  have hs : Surjective (markedCircleParam.symm : Circle → Circle1) := markedCircleParam.symm.surjective
  rw [diskBoundaryRead,range_comp,hs.range_eq,image_univ]

theorem diskBoundaryRead_range :
    range (diskBoundaryRead E K) = range E.improved.lower ∪ range K.upper :=
  (diskBoundaryRead_range_eq E K).trans (circleRead_range _ _)

theorem diskBoundaryRead_on_side :
    range (diskBoundaryRead E K) ∩ sideSet U s = range K.upper := by
  rw [diskBoundaryRead_range_eq,actualCircle_on_side]

theorem diskBoundaryRead_band (z : Circle) : diskBoundaryRead E K z ∈ H1.band R m b :=
  actualCircle_band E K (markedCircleParam.symm z)

/-- Smoothness is in the original boundary model. Regularity is the
injective manifold derivative, including at both cap seam points. -/
structure SmoothMarkedAttachingCircle : Prop where
  embedding : IsEmbedding (diskBoundaryRead E K)
  smooth : ContMDiff (𝓡 1) nativeModel ∞ (diskBoundaryRead E K)
  regular : ∀ z, Injective (mfderiv (𝓡 1) nativeModel (diskBoundaryRead E K) z)
  left_mark : diskBoundaryRead E K (-1) = p
  right_mark : diskBoundaryRead E K 1 = q
  lower_read : ∀ t, diskBoundaryRead E K (diskLowerSource t) = longitudePath E.improved.lower t
  upper_read : ∀ t, diskBoundaryRead E K (diskUpperSource t) = longitudePath K.upper t
  image : range (diskBoundaryRead E K) = range E.improved.lower ∪ range K.upper
  side_read : range (diskBoundaryRead E K) ∩ sideSet U s = range K.upper
  band : ∀ z, diskBoundaryRead E K z ∈ H1.band R m b
  cap_tangent : ∀ θ, θ = 0 ∨ θ = 1/2 →
    HasDerivAt (fun v => sideDepth U s (actualAngular E K v)) 0 θ

theorem original_smooth_marked_attaching_circle : SmoothMarkedAttachingCircle E K :=
  ⟨diskBoundaryRead_embedding E K,diskBoundaryRead_smooth E K,diskBoundaryRead_derivative_injective E K,
    diskBoundaryRead_left_mark E K,diskBoundaryRead_right_mark E K,
    diskBoundaryRead_lower E K,diskBoundaryRead_upper E K,diskBoundaryRead_range E K,
    diskBoundaryRead_on_side E K,diskBoundaryRead_band E K,fun _ => seam_depth_hasDerivAt_zero E K⟩

/-- Carry the old whiskered classes to the actual frozen disk reads, using
only reparametrizations within the images of the two supplied arcs. -/
theorem original_marked_circle_with_whiskers
    {p₀ q₀ : W U} {γ δ : Path p₀ q₀} (Δ : γ.Homotopy δ)
    (left : Path p p₀) (right : Path q₀ q)
    (ηL : ((left.trans γ).trans right).Homotopy L)
    (T₀ : PreparedTipPair R m b N s L ((left.trans δ).trans right))
    {D₀ : EmbeddedLowerMiddle T₀} (E₀ : FullLowerEmbedding D₀) (K₀ : FullUpperEmbedding T₀)
    (hηL : ∀ z, ηL z ∈ X ∩ H1.band R m b)
    (hleft : ∀ t, left t ∈ H1.band R m b)
    (hright : ∀ t, right t ∈ H1.band R m b)
    (hΔ : ∀ z, Δ z ∈ H1.band R m b) :
    SmoothMarkedAttachingCircle E₀ K₀ ∧
    (∀ z, ((ηL.trans (T₀.lowerHom.trans E₀.improved.homotopy)).trans
      (longitudeHom E₀.improved.lower)) z ∈ X ∩ H1.band R m b) ∧
    (∀ z, ((T₀.upperHom.trans K₀.homotopy).trans
      (longitudeHom K₀.upper)) z ∈ sideSet U s ∩ H1.band R m b) ∧
    (∀ z, ((longitudeHom E₀.improved.lower).symm.trans
      (((ηL.trans (T₀.lowerHom.trans E₀.improved.homotopy)).symm.trans
        (I3Collar.whiskerHomotopy left right Δ)).trans
        ((T₀.upperHom.trans K₀.homotopy).trans (longitudeHom K₀.upper)))) z ∈ H1.band R m b) := by
  obtain ⟨hold,hband⟩ := middle_class_compositions Δ left right ηL
    (T₀.lowerHom.trans E₀.improved.homotopy) hηL E₀.improved.old_class hleft hright hΔ
  have hL (t : I) : E₀.improved.lower t ∈ X ∩ H1.band R m b :=
    (show (T₀.lowerHom.trans E₀.improved.homotopy) (1,t) = E₀.improved.lower t from
      (T₀.lowerHom.trans E₀.improved.homotopy).apply_one t) ▸ E₀.improved.old_class (1,t)
  have hLower := I3Collar.trans_mem _ _ hold
    (longitudeHom_mem E₀.improved.lower hL)
  have hUpper := I3Collar.trans_mem _ _ K₀.original_upper_class
    (longitudeHom_mem K₀.upper K₀.upper_side_band)
  refine ⟨original_smooth_marked_attaching_circle E₀ K₀,hLower,hUpper,?_⟩
  exact I3Collar.trans_mem _ _
    (fun z => longitudeHom_mem E₀.improved.lower (fun t => (hL t).2) _)
    (I3Collar.trans_mem _ _ hband (fun z => (hUpper z).2))

end Poincare4D.H1.Handle.I3AttachingCircle
