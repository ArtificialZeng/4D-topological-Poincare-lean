import B2CIntrinsicCutoffAssemblyR3b

noncomputable section
set_option autoImplicit false
open Set TopologicalSpace
open scoped Manifold ContDiff Topology

namespace Poincare4D.B2S.StandaloneR3b
open ProperCobordism Section10Skeleton NativeComparisonTransport ProperMorseHandleCharts
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Morse NativeRelativeCriticalSwap

attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace
variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P] {U : Opens P} {Z : RelTriad U}
  {D : BoundaryData Z} {A : AdmissibleInputR3 D} {S : AdmissibleState A} {p q : W U}
  {J : B2CIntrinsicPairWindowR3b S p q} {G : B2CIntrinsicChartBackgroundR3b J}
  {E : B2CIntrinsicStripR3b G}

namespace B2CIntrinsicFlowR3b
variable (F : B2CIntrinsicFlowR3b E)

theorem projection_in_windowR3b {c : ℝ} (hc : c ∈ Icc J.a J.b)
    {x : W U} (hx : S.val.f x ∈ Icc J.a J.b) :
    S.val.f (F.projection c x) ∈ Icc J.a J.b := by
  let g (t : ℝ) := S.val.f (F.flow t x)
  let T := S.val.f x - c
  have h0 : g 0 = S.val.f x := by simp only [g,F.initial]
  have hAnti : Antitone g := F.f_flow_antitone x
  have hD (t : ℝ) : HasDerivAt (fun r => g r + r)
      (dfV fiveModel S.val.f E.V (F.flow t x) + 1) t :=
    (F.hasDerivAt_f_flow x t).add (hasDerivAt_id t)
  have hMon : Monotone (fun r => g r + r) := by
    apply monotone_of_deriv_nonneg (fun r => (hD r).differentiableAt)
    intro r
    rw [(hD r).deriv]
    linarith [(E.rate (F.flow r x)).1]
  change g T ∈ Icc J.a J.b
  rcases le_total (0 : ℝ) T with ht | ht
  · have hUp := hAnti ht
    have hLow := hMon ht
    dsimp only at hLow
    rw [h0] at hUp hLow
    exact ⟨by dsimp [T] at hLow; linarith [hc.1],hUp.trans hx.2⟩
  · have hLow := hAnti ht
    have hUp := hMon ht
    dsimp only at hUp
    rw [h0] at hLow hUp
    exact ⟨hx.1.trans hLow,by dsimp [T] at hUp; linarith [hc.2]⟩

def intrinsicOrderingRoomR3b (D : BoundaryData Z) : Set (W U) :=
  originalCancellationRoom D ∩ nativeModel.interior (W U)

theorem intrinsicOrderingRoom_openR3b :
    IsOpen (intrinsicOrderingRoomR3b D) :=
  (isOpen_interior.sdiff isClosed_closure).inter (nativeModel.isOpen_interior (n := ∞) (by simp))

theorem preserves_intrinsic_ordering_roomR3b {x : W U}
    (hx : x ∈ intrinsicOrderingRoomR3b D) (hf : S.val.f x ∈ Icc J.a J.b)
    {t : ℝ} (ht : S.val.f (F.flow t x) ∈ Icc J.a J.b) :
    F.flow t x ∈ intrinsicOrderingRoomR3b D := by
  refine ⟨F.preserves_active_room hx.1 hf ht,?_⟩
  apply (nativeModel.isInteriorPoint_iff_not_isBoundaryPoint _).mpr
  change F.flow t x ∉ nativeModel.boundary (W U)
  rw [CappedBoundary.boundary_eq_ends (E := Euclidean4) U]
  intro hEnd
  have hx' := (nativeModel.isInteriorPoint_iff_not_isBoundaryPoint x).mp hx.2
  change x ∉ nativeModel.boundary (W U) at hx'
  rw [CappedBoundary.boundary_eq_ends (E := Euclidean4) U] at hx'
  exact hx' (hEnd.elim (fun h => Or.inl ((F.ends x t).1.mp h)) (fun h => Or.inr ((F.ends x t).2.mp h)))

theorem projection_room_iffR3b {x : W U} {c : ℝ}
    (hc : c ∈ Icc J.a J.b) (hx : S.val.f x ∈ Icc J.a J.b) :
    F.projection c x ∈ intrinsicOrderingRoomR3b D ↔ x ∈ intrinsicOrderingRoomR3b D := by
  have hy := F.projection_in_windowR3b hc hx
  constructor
  · intro h
    let t := S.val.f x-c
    have hr : S.val.f (F.flow (-t) (F.projection c x)) ∈ Icc J.a J.b := by
      change S.val.f (F.flow (-t) (F.flow t x)) ∈ Icc J.a J.b
      rwa [F.flow_neg_flow]
    have hr' := F.preserves_intrinsic_ordering_roomR3b h hy hr
    change F.flow (-t) (F.flow t x) ∈ intrinsicOrderingRoomR3b D at hr'
    rwa [F.flow_neg_flow] at hr'
  · intro h
    exact F.preserves_intrinsic_ordering_roomR3b h hx hy

theorem projection_eq_implies_common_orbitR3b {x y : W U} {c : ℝ}
    (h : F.projection c x = F.projection c y) :
    ∃ t : ℝ, F.flow t x = y := by
  let u := S.val.f x - c
  let v := S.val.f y - c
  change F.flow u x = F.flow v y at h
  exact ⟨u-v, by
    have hh := congrArg (F.flow (-v)) h
    rw [F.add,F.flow_neg_flow] at hh
    exact hh⟩

end B2CIntrinsicFlowR3b

end Poincare4D.B2S.StandaloneR3b
