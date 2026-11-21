import H2FFrameR31

noncomputable section
set_option autoImplicit false
open Set Function Topology TopologicalSpace Metric
open scoped Manifold ContDiff

namespace Poincare4D.H2F
open Section10Skeleton ProperCobordism B2S OriginalCountableMorseDecomposition NativeComparisonTransport
open CompactTriadInterface (Handle Foot)

attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] {U : Opens P} {Z : RelTriad U}
  {D : BoundaryData Z} {S : MorseState D} {p : Crit S}

/-- The literal cut union and the closed old carrier force every limit
of noncell points in the after-sublevel into the old carrier. -/
theorem outside_cell_closure_in_before_R31 (J : NativeCutR2 S p) :
    closure ((Z.carrier ∩ S.f ⁻¹' Iic J.above) \ range J.cell) ⊆ J.before.carrier := by
  apply closure_minimal _ J.before.final_embedding.isClosed_range
  rw [J.carrier_eq]
  exact fun _ hx => hx.1.resolve_right hx.2

/-- Away from the foot and the actual boundary of the sublevel, the
cell must contain an ambient neighbourhood. -/
theorem nonfoot_below_upper_interior_R31 (J : NativeCutR2 S p)
    (hs : NativeCutOnlyFootR3 J) (q : Handle (Index S p)) (hq : q ∉ Foot (Index S p))
    (hZ : J.cell q ∈ interior Z.carrier) (ht : S.f (J.cell q) < J.above) :
    J.cell q ∈ interior (range J.cell) := by
  let V := interior Z.carrier ∩ S.f ⁻¹' Iio J.above ∩ J.before.carrierᶜ
  have ho : IsOpen V := (isOpen_interior.inter (isOpen_Iio.preimage S.smooth.continuous)).inter
    J.before.final_embedding.isClosed_range.isOpen_compl
  have hsub : V ⊆ range J.cell := by
    intro y hy
    have hx : y ∈ Z.carrier ∩ S.f ⁻¹' Iic J.above := ⟨interior_subset hy.1.1,show S.f y ≤ J.above from
      le_of_lt (show S.f y < J.above from hy.1.2)⟩
    rw [J.carrier_eq] at hx
    exact hx.resolve_left hy.2
  exact interior_maximal hsub ho ⟨⟨hZ,ht⟩,fun h => hq (hs q h)⟩

/-- A positive-radius face in a literal product chart is a boundary of
any bounded-radius image inside that chart. -/
theorem bounded_positive_radius_no_interior_R31 {X E F : Type}
    [TopologicalSpace X] [TopologicalSpace E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (e : OpenPartialHomeomorph X (E×F)) {T : Set X} {x : X} (hx : x ∈ e.source)
    (r : ℝ) (hr : 0 < r) (hxr : ‖(e x).2‖ = r)
    (hbound : ∀ y ∈ T ∩ e.source, ‖(e y).2‖ ≤ r) : x ∉ interior T := by
  intro h
  let O := e '' (interior T ∩ e.source)
  have hO : IsOpen O := e.isOpen_image_of_subset_source (isOpen_interior.inter e.open_source) inter_subset_right
  let ray : ℝ → E×F := fun t => ((e x).1,t • (e x).2)
  have hRay : Continuous ray := continuous_const.prodMk (continuous_id.smul continuous_const)
  have hmem : (1 : ℝ) ∈ ray ⁻¹' O := by
    change ray 1 ∈ O
    have eq : ray 1 = e x := by simp [ray]
    rw [eq]
    exact ⟨x,⟨h,hx⟩,rfl⟩
  obtain ⟨ε,hε,he⟩ := Metric.isOpen_iff.mp (hO.preimage hRay) 1 hmem
  let t : ℝ := 1 + ε/2
  have ht : 1 < t := by dsimp [t]; linarith
  have hball : t ∈ ball (1 : ℝ) ε := by
    rw [mem_ball,Real.dist_eq,abs_of_pos (sub_pos.mpr ht)]
    dsimp [t]
    linarith
  obtain ⟨y,hy,hye⟩ := he hball
  have hb := hbound y ⟨interior_subset hy.1,hy.2⟩
  rw [hye] at hb
  change ‖t • (e x).2‖ ≤ r at hb
  rw [norm_smul,Real.norm_of_nonneg (by linarith),hxr] at hb
  nlinarith

/-- A chart cell with a capped free direction can only meet that free
radius at the actual upper level (or at a foot or a physical face).
In particular the regular-window bound alone for a local chart cell
cannot be used for a global seam certificate. -/
theorem capped_free_face_at_upper_R31 (J : NativeCutR2 S p) (hs : NativeCutOnlyFootR3 J)
    {E F : Type} [TopologicalSpace E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (e : OpenPartialHomeomorph (W U) (E×F)) (q : Handle (Index S p))
    (hq : q ∉ Foot (Index S p)) (hZ : J.cell q ∈ interior Z.carrier)
    (hsrc : J.cell q ∈ e.source) (r : ℝ) (hr : 0 < r) (hqRad : ‖(e (J.cell q)).2‖ = r)
    (hbound : ∀ y ∈ range J.cell ∩ e.source, ‖(e y).2‖ ≤ r) :
    S.f (J.cell q) = J.above := by
  have hc : J.cell q ∈ Z.carrier ∩ S.f ⁻¹' Iic J.above := by
    rw [J.carrier_eq]
    exact Or.inr (mem_range_self q)
  have hle : S.f (J.cell q) ≤ J.above := hc.2
  by_contra hne
  exact bounded_positive_radius_no_interior_R31 e hsrc r hr hqRad hbound
    (nonfoot_below_upper_interior_R31 J hs q hq hZ (lt_of_le_of_ne hle hne))

end Poincare4D.H2F
