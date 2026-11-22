import H1I3AttachingAnnulusPolar
import Mathlib.Topology.Order.Compact

noncomputable section
set_option linter.unusedSectionVars false
open Set Filter Function Metric Topology TopologicalSpace
open scoped Manifold ContDiff ContinuousMap
namespace Poincare4D.H1.Handle.I3AttachingAnnulus

/- The stable435 compact uniform-injectivity argument, recorded locally because that module is absent from the pinned objects. -/
theorem exists_injOn_prod_nhds
    {X Y Z : Type*} [TopologicalSpace X] [CompactSpace X]
    [TopologicalSpace Y] [TopologicalSpace Z] [T2Space Z]
    {f : X × Y → Z} {y₀ : Y}
    (hf : Continuous f) (hzero : Function.Injective (fun x ↦ f (x, y₀)))
    (hlocal : ∀ x, ∃ U ∈ 𝓝 (x, y₀), InjOn f U) :
    ∃ V ∈ 𝓝 y₀, InjOn f (univ ×ˢ V) := by
  let S : Set ((X × X) × (Y × Y)) :=
    {q | f (q.1.1, q.2.1) = f (q.1.2, q.2.2) → (q.1.1, q.2.1) = (q.1.2, q.2.2)}
  have hS : S ∈ (𝓝ˢ (univ : Set (X × X))) ×ˢ 𝓝 (y₀, y₀) := by
    apply isCompact_univ.mem_nhdsSet_prod_of_forall
    intro p _
    rw [← nhds_prod_eq]
    by_cases hpp : p.1 = p.2
    · obtain ⟨U, hU, hinj⟩ := hlocal p.1
      have hleft : ∀ᶠ q in 𝓝 (p, (y₀, y₀)), (q.1.1, q.2.1) ∈ U :=
        ((continuousAt_fst.fst).prodMk (continuousAt_snd.fst)).preimage_mem_nhds hU
      have hright : ∀ᶠ q in 𝓝 (p, (y₀, y₀)), (q.1.2, q.2.2) ∈ U :=
        ((continuousAt_fst.snd).prodMk (continuousAt_snd.snd)).preimage_mem_nhds
          (by simpa only [hpp] using hU)
      filter_upwards [hleft, hright] with q hql hqr
      exact fun heq ↦ hinj hql hqr heq
    · have hne : f (p.1, y₀) ≠ f (p.2, y₀) := fun h ↦ hpp (hzero h)
      have hopen : IsOpen {q : (X × X) × (Y × Y) |
          f (q.1.1, q.2.1) ≠ f (q.1.2, q.2.2)} :=
        (isClosed_eq (hf.comp ((continuous_fst.fst).prodMk (continuous_snd.fst)))
          (hf.comp ((continuous_fst.snd).prodMk (continuous_snd.snd)))).isOpen_compl
      exact Filter.mem_of_superset (hopen.mem_nhds hne) (fun q hq heq ↦ (hq heq).elim)
  obtain ⟨A, hA, B, hB, hAB⟩ := mem_prod_iff.mp hS
  rw [nhds_prod_eq] at hB
  obtain ⟨V₁, hV₁, V₂, hV₂, hV⟩ := mem_prod_iff.mp hB
  refine ⟨V₁ ∩ V₂, inter_mem hV₁ hV₂, ?_⟩
  intro z hz w hw heq
  exact hAB (show ((z.1, w.1), (z.2, w.2)) ∈ A ×ˢ B from
    ⟨subset_of_mem_nhdsSet hA (mem_univ _), hV ⟨hz.2.1, hw.2.2⟩⟩) heq

open Section10Skeleton OriginalCountableMorseDecomposition ProperCobordism
open DifferentialGeometry.Topology NativeComparisonTransport DifferentialGeometry.Manifold
open I3Middle I3StrictLower I3SmoothMiddle I3NativePeriodic I3UpperSide I3AttachingCircle
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] {U : Opens P} {s : Side} {p q : W U}
  {R : OriginalRealization U} {m b : ℕ} {X : Set (W U)}
  {N : NeatFrontier U X} {L A : Path p q} {T : PreparedTipPair R m b N s L A}
  {D : EmbeddedLowerMiddle T}
  (E : FullLowerEmbedding D) (K : FullUpperEmbedding T)

/-- The geometric strip germ requires neither a global embedding nor a
band-width bound. It fixes the entire supplied marked circle. -/
structure MarkedStripGerm where
  width : ℝ
  width_pos : 0 < width
  read : Circle × ℝ → W U
  boundary : ∀ z, read (z,0) = diskBoundaryRead E K z
  smooth : ContMDiffOn radialModel nativeModel ∞ read (radialDomain width)
  rank : ∀ z ∈ radialDomain width, Injective (mfderivWithin radialModel nativeModel read (radialDomain width) z)
  local_inj : ∀ z : Circle, ∃ O : Set (Circle×ℝ), IsOpen O ∧ (z,0) ∈ O ∧
    InjOn read (O ∩ radialDomain width)
  interior : ∀ z ∈ radialDomain width, 0 < z.2 → read z ∈ interiorStratum U
  inward : ∀ z : Circle, diskBoundaryRead E K z ∈ sideSet U s → ∃ a > 0,
    HasDerivWithinAt (fun t => sideDepth U s (read (z,t))) a (Icc 0 width) 0

theorem MarkedStripGerm.thin (S : MarkedStripGerm E K) :
    ∃ ρ : ℝ, 0 < ρ ∧ ρ < 1 ∧ ρ ≤ S.width ∧
      InjOn S.read (radialDomain ρ) ∧ MapsTo S.read (radialDomain ρ) (H1.band R m b) := by
  let t₀ : Icc (0:ℝ) S.width := ⟨0,le_rfl,S.width_pos.le⟩
  let lift : Circle × Icc (0:ℝ) S.width → Circle × ℝ := Prod.map id Subtype.val
  have hLift : Continuous lift := continuous_id.prodMap continuous_subtype_val
  have hLi : Injective lift := by
    intro x y h
    exact Prod.ext (congrArg (fun z : Circle × ℝ => z.1) h)
      (Subtype.ext (congrArg (fun z : Circle × ℝ => z.2) h))
  have hmem (x : Circle × Icc (0:ℝ) S.width) : lift x ∈ radialDomain S.width :=
    ⟨mem_univ _,x.2.property⟩
  let f := S.read ∘ lift
  have hf : Continuous f :=
    S.smooth.continuousOn.comp_continuous hLift hmem
  have hz (z : Circle) : f (z,t₀) = diskBoundaryRead E K z := S.boundary z
  have hi0 : Injective (fun z => f (z,t₀)) := by
    intro x y h
    exact (diskBoundaryRead_embedding E K).injective ((hz x).symm.trans (h.trans (hz y)))
  have hlocal (z : Circle) : ∃ V ∈ 𝓝 (z,t₀), InjOn f V := by
    obtain ⟨O,ho,hz₀,hO⟩ := S.local_inj z
    refine ⟨lift ⁻¹' O,(ho.preimage hLift).mem_nhds hz₀,?_⟩
    intro x hx y hy e
    exact hLi (hO ⟨hx,hmem x⟩ ⟨hy,hmem y⟩ e)
  obtain ⟨V,hV,hInj⟩ := exists_injOn_prod_nhds hf hi0 hlocal
  let good := f ⁻¹' H1.band R m b
  have hgOpen : IsOpen good := (original_band_open R m b).preimage hf
  have hg : good ∈ (𝓝ˢ (univ : Set Circle)) ×ˢ 𝓝 t₀ := by
    apply isCompact_univ.mem_nhdsSet_prod_of_forall
    intro z _
    rw [← nhds_prod_eq]
    apply hgOpen.mem_nhds
    change f (z,t₀) ∈ H1.band R m b
    rw [hz]
    exact diskBoundaryRead_band E K z
  obtain ⟨B,hB,Q,hQ,hBQ⟩ := mem_prod_iff.mp hg
  have hN : V ∩ Q ∈ comap (Subtype.val : Icc 0 S.width → ℝ) (𝓝 0) := by
    have hh := inter_mem hV hQ
    rw [IsInducing.subtypeVal.nhds_eq_comap t₀] at hh
    exact hh
  obtain ⟨O,hO,hOsub⟩ := mem_comap.mp hN
  obtain ⟨δ,hδ,hδO⟩ := Metric.mem_nhds_iff.mp hO
  let ρ := min (S.width/2) (min (δ/2) (1/2))
  have hr : 0 < ρ := lt_min (half_pos S.width_pos) (lt_min (half_pos hδ) (by norm_num))
  have hrw : ρ ≤ S.width := (min_le_left ..).trans (half_le_self S.width_pos.le)
  have hrδ : ρ < δ := (min_le_right ..).trans_lt ((min_le_left ..).trans_lt (half_lt_self hδ))
  have hr1 : ρ < 1 := (min_le_right ..).trans_lt ((min_le_right ..).trans_lt (by norm_num))
  let ext (z : Circle × ℝ) (hz : z ∈ radialDomain ρ) : Circle × Icc (0:ℝ) S.width :=
    (z.1,⟨z.2,hz.2.1,hz.2.2.trans hrw⟩)
  have hq (z : Circle×ℝ) (hz : z ∈ radialDomain ρ) : (ext z hz).2 ∈ V ∩ Q := by
    apply hOsub
    apply hδO
    rw [Metric.mem_ball,Real.dist_eq,sub_zero,abs_of_nonneg hz.2.1]
    exact hz.2.2.trans_lt hrδ
  refine ⟨ρ,hr,hr1,hrw,?_,?_⟩
  · intro x hx y hy e
    have ee : ext x hx = ext y hy := hInj ⟨mem_univ _,(hq x hx).1⟩ ⟨mem_univ _,(hq y hy).1⟩ e
    exact congrArg lift ee
  · intro z hz
    exact hBQ ⟨subset_of_mem_nhdsSet hB (mem_univ z.1),(hq z hz).2⟩

end Poincare4D.H1.Handle.I3AttachingAnnulus
