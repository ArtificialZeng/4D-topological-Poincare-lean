import B2SLowerPieceRates
import Lean

noncomputable section
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff Classical

namespace Poincare4D.B2S
open ProperCobordism Section10Skeleton NativeComparisonTransport ProperMorseHandleCharts
open DifferentialGeometry.Topology DifferentialGeometry.Topology.GradientLikeStrip
open DifferentialGeometry.Topology.Morse.CellAttachment NativeRelativeCriticalSwap
open OriginalCommonCalibratedPatch

variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P] {U : Opens P}
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

private local instance fiveIsManifold : IsManifold fiveModel ∞ (W U) := by
  change IsManifold (nativeModel.transContinuousLinearEquiv fiveCoordinates) ∞ _
  infer_instance

variable {Z : RelTriad U} {D : BoundaryData Z} {S : MorseState D} {C : NativePair S}
  {X : OneCrossing C} {B : OriginalCommonRegularTube X} {A : OriginalCommonBlendCutoffs B}
  {R : OriginalCommonCalibratedPatch A}

/-- The lower closed part of the original orbit, including the lower endpoint. -/
def lowerClosedOrbitPart (X : OneCrossing C) (m : ℝ) : Set (W U) :=
  closure (range X.gamma) ∩ S.f ⁻¹' Iic m

theorem lowerClosedOrbitPart_compact (X : OneCrossing C) (m : ℝ) :
    IsCompact (lowerClosedOrbitPart X m) :=
  (crossing_closure_compact X).inter_right (isClosed_Iic.preimage S.smooth.continuous)

def lowerCutoffRoom (A : OriginalCommonBlendCutoffs B) (d : ℝ) : Set (W U) :=
  B.lowerPieceDomain d ∩
    (originalCancellationRoom D ∩ (S.f ⁻¹' Ioo C.a C.b ∩ S.f ⁻¹' Iio A.lo))

theorem lowerCutoffRoom_open (A : OriginalCommonBlendCutoffs B) (d : ℝ) :
    IsOpen (lowerCutoffRoom A d) :=
  (B.lowerPieceDomain_open d).inter ((isOpen_interior.sdiff isClosed_closure).inter
    ((isOpen_Ioo.preimage S.smooth.continuous).inter (isOpen_Iio.preimage S.smooth.continuous)))

def centralLowerSweep (L : OriginalCentralLyapunovPatch R) (t : ℝ) : Set (W U) :=
  (fun z : ℝ × W U => commonRegularMove C B.cp z.1 z.2) ''
    (Icc L.l t ×ˢ commonRegularSection C B.cp (closure L.V))

omit [T2Space P] in
private theorem centralLowerSweep_compact (L : OriginalCentralLyapunovPatch R) (t : ℝ) :
    IsCompact (centralLowerSweep L t) :=
  (isCompact_Icc.prod (L.compact_V.inter_right
    (isClosed_singleton.preimage S.smooth.continuous))).image
      ((originalFlow_joint_continuous C).comp ((continuous_const.sub continuous_fst).prodMk continuous_snd))

omit [T2Space P] in
private theorem centralLowerSweep_in_cutoff (L : OriginalCentralLyapunovPatch R) (d : ℝ)
    {t : ℝ} (ht : t < A.lo) :
    centralLowerSweep L t ⊆ lowerCutoffRoom A d := by
  rintro x ⟨⟨s,y⟩,⟨hs,hy⟩,rfl⟩
  have hs' : s ∈ Icc L.l L.r := ⟨hs.1,hs.2.trans (ht.trans
    (A.order.2.2.1.trans L.order.2.2.1)).le⟩
  have hx := L.closed_sweep y hy.1 s hs'
  have hsafe := B.domain_safe hx.1
  have hyv : y ∈ B.sectionP := ⟨R.V_subset (L.section_in hy.1),hy.2⟩
  have hf := B.move_height y hyv s
    ⟨(R.order.1.trans L.order.1.le).trans hs.1,
      hs'.2.trans (L.order.2.2.2.le.trans R.order.2.2.2)⟩
  refine ⟨Or.inr hx.1.1.1,hsafe.1.1,hsafe.1.2,?_⟩
  change S.f (commonRegularMove C B.cp s y) < A.lo
  rw [hf]
  exact hs.2.trans_lt ht

omit [T2Space P] in
private theorem centralLowerSweep_covers (L : OriginalCentralLyapunovPatch R)
    {t : ℝ} {x : W U} (hx : x ∈ L.room) (ht : S.f x ≤ t) :
    x ∈ centralLowerSweep L t := by
  exact ⟨(S.f x,C.flow.π B.cp x),⟨⟨hx.2.1.1.le,ht⟩,subset_closure hx.2.2,(B.project_p x hx.1).2⟩,
    B.inverse_p x hx.1⟩

/-- The actual checked finite-bump lemma is private in the pinned cutoff
module. Resolve that exact declaration to reuse its kernel proof. -/
private theorem pinned_spatial_cutoff {K O : Set (W U)} (hK : IsCompact K)
    (hO : IsOpen O) (hKO : K ⊆ O) :
    ∃ (χ : W U → ℝ) (N : Set (W U)), IsOpen N ∧ K ⊆ N ∧ N ⊆ O ∧
      ContMDiff fiveModel 𝓘(ℝ,ℝ) ∞ χ ∧ HasCompactSupport χ ∧ tsupport χ ⊆ O ∧
      EqOn χ 1 N ∧ ∀ x, χ x ∈ Icc (0 : ℝ) 1 := by
  run_tac
    let n := (Lean.Name.num `_private.B2SCommonRegularCutoff 0) ++ `Poincare4D.B2S.exists_commonSpatialCutoff
    let e ← Lean.Meta.mkConstWithFreshMVarLevels n
    let goal ← Lean.Elab.Tactic.getMainGoal
    Lean.Elab.Tactic.replaceMainGoal (← goal.apply e)
  exacts [hK,hO,hKO]

/-- One compact lower piece and its cutoff extension for the same central
patch. The extra cutoff is confined to the old safe lower room. -/
structure OriginalLowerLyapunovPiece (L : OriginalCentralLyapunovPatch R) where
  d : ℝ
  d_order : d ∈ Ioo B.cp L.l
  d_native : ascentCenter B d ∈ lowerNativeModelBall C
  m : ℝ
  t₁ : ℝ
  t₂ : ℝ
  order : L.l < m ∧ m < t₁ ∧ t₁ < t₂ ∧ t₂ < A.lo
  N : Set (W U)
  open_N : IsOpen N
  N_safe : N ⊆ lowerCutoffRoom A d
  χ : W U → ℝ
  χ_smooth : ContMDiff fiveModel 𝓘(ℝ,ℝ) ∞ χ
  χ_compact : HasCompactSupport χ
  χ_support : tsupport χ ⊆ lowerCutoffRoom A d
  χ_one : EqOn χ 1 N
  χ_range : ∀ x, χ x ∈ Icc (0 : ℝ) 1
  central_low_in_N : ∀ x ∈ L.room, S.f x ≤ t₂ → x ∈ N
  K : Set (W U)
  compact_K : IsCompact K
  K_in_room : K ⊆ N ∩ S.f ⁻¹' Iio t₁
  orbit_in_interior : lowerClosedOrbitPart X m ⊆ interior K

theorem exists_originalLowerLyapunovPiece (L : OriginalCentralLyapunovPatch R)
    (hclear : closure (range X.gamma) ⊆ originalCancellationRoom D) :
    Nonempty (OriginalLowerLyapunovPiece L) := by
  obtain ⟨d,hd,hdN⟩ := B.exists_lower_native_cut_extension (R.order.1.trans_lt L.order.1)
  obtain ⟨t₂,ht₂l,ht₂⟩ := exists_between L.order.2.1
  obtain ⟨t₁,ht₁l,ht₁⟩ := exists_between ht₂l
  obtain ⟨m,hml,hm⟩ := exists_between ht₁l
  let K₀ := lowerClosedOrbitPart X m
  have hK₀ : K₀ ⊆ lowerCutoffRoom A d := by
    intro x hx
    have hlow : S.f x ≤ m := hx.2
    have hlo := hlow.trans_lt (hm.trans (ht₁.trans ht₂))
    have hhi := hlo.trans (A.order.2.2.1.trans (A.order.2.2.2.1.trans A.order.2.2.2.2))
    exact ⟨B.lower_orbit_mem_piece_domain hd.1 hx.1 hhi,hclear hx.1,
      original_closedOrbit_strictBand X hx.1,hlo⟩
  obtain ⟨χ,N,hN,hKN,hNs,hχ,hχc,hχs,hχ1,hχr⟩ := pinned_spatial_cutoff
    ((lowerClosedOrbitPart_compact X m).union (centralLowerSweep_compact L t₂))
    (lowerCutoffRoom_open A d) (union_subset hK₀ (centralLowerSweep_in_cutoff L d ht₂))
  have hKO : K₀ ⊆ N ∩ S.f ⁻¹' Iio t₁ := fun _ hx => ⟨hKN (Or.inl hx),hx.2.trans_lt hm⟩
  let : LocallyCompactSpace (ModelProd Euclidean4 (EuclideanHalfSpace 1)) :=
    nativeModel.locallyCompactSpace
  let : LocallyCompactSpace (W U) :=
    ChartedSpace.locallyCompactSpace (ModelProd Euclidean4 (EuclideanHalfSpace 1)) (W U)
  obtain ⟨Q,hQ,hKQ,hQc,hcc⟩ := exists_open_between_and_isCompact_closure
    (lowerClosedOrbitPart_compact X m) (hN.inter (isOpen_Iio.preimage S.smooth.continuous)) hKO
  exact ⟨{
    d := d, d_order := hd, d_native := hdN
    m := m, t₁ := t₁, t₂ := t₂, order := ⟨hml,hm,ht₁,ht₂⟩
    N := N, open_N := hN, N_safe := hNs
    χ := χ, χ_smooth := hχ, χ_compact := hχc, χ_support := hχs, χ_one := hχ1, χ_range := hχr
    central_low_in_N := fun _ hx h => hKN (Or.inr (centralLowerSweep_covers L hx h))
    K := closure Q, compact_K := hcc, K_in_room := hQc
    orbit_in_interior := hKQ.trans (interior_maximal subset_closure hQ) }⟩

end Poincare4D.B2S
