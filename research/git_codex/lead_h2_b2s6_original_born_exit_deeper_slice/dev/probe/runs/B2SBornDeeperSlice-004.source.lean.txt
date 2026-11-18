import B2SBornDeeperRank

noncomputable section
set_option autoImplicit false

open Set Metric Filter Function Topology TopologicalSpace Manifold Bundle
open scoped Manifold ContDiff
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Morse
open DifferentialGeometry.Analysis.ODE

namespace Poincare4D.B2S
open ProperCobordism Section10Skeleton NativeComparisonTransport ProperMorseHandleCharts
open NativeRelativeCriticalSwap

attribute [local instance] finrank_real_complex_fact'
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

local notation "IR" => 𝓘(ℝ,ℝ)
local notation "IE" => 𝓘(ℝ,E5)
local notation "IC" => (ModelWithCorners.prod IR (𝓡 1))

variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P] {U : Opens P}
private local instance : IsManifold fiveModel ∞ (W U) := by
  change IsManifold (nativeModel.transContinuousLinearEquiv fiveCoordinates) ∞ _
  infer_instance
variable {Z : RelTriad U} {D : BoundaryData Z} {S : MorseState D} {p : W U}
  {Q : OriginalOldFlowbox S p} {R a b ε : ℝ}
  {B : NativeBirthHeight S Q.chart a (S.f p) b}
  {F : NativeBirthField B (Q.chart '' ball (0:E5) (R/4))}
  (G : BornDeeperIncomingFlow (ε := ε) F)

local notation "L" => bornOldExitTime B ε (-R/2)
local notation "pBorn" => Q.chart (axis B.localBirth.r)

def bornDeeperTime (R c : ℝ) : ℝ := -R/2-c

/-- Closed continuation to one requested old regular slice of the very same
chart. Its parameters and the entire incoming flow are retained. -/
structure BornDeeperSlice (c : ℝ) : Prop where
  time : (bornDeeperTime R c) ∈ Icc 0 (R/8)
  strip_open : IsOpen (bornDeeperStrip Q R)
  strip_fields : EqOn B.f S.f (bornDeeperStrip Q R) ∧
    (∀ x ∈ bornDeeperStrip Q R, F.V x = S.V x ∧ bornUnitField F x = originalOldUnit S x)
  start : ∀ z : Circle, bornDeeperExtension G (0,z) = bornFlowCylinder G ε (L,z)
  incoming : ∀ t ≤ L, ∀ z : Circle, bornDeeperJoined G (t,z) = bornFlowCylinder G ε (t,z)
  outgoing : ∀ s ∈ Icc 0 (bornDeeperTime R c), ∀ z : Circle,
    bornDeeperJoined G (L+s,z) = bornDeeperExtension G (s,z)
  old_flow : ∀ s ∈ Icc 0 (bornDeeperTime R c), ∀ z : Circle,
    bornDeeperExtension G (s,z) = Q.motion.flow (bornFlowCylinder G ε (L,z)) s
  support_clear : ∀ s ∈ Icc 0 (bornDeeperTime R c), ∀ z : Circle,
    let x := bornDeeperExtension G (s,z)
    x ∈ bornDeeperStrip Q R ∧ x ∉ F.K ∧ nativeModel.IsInteriorPoint x ∧
      x ∈ (interior Z.carrier \ closure D.N) \ oldMorseChartRegions S ∧ S.f x ∈ Ioo a b
  exact_coordinates : ∀ s ∈ Icc 0 (bornDeeperTime R c), ∀ z : Circle,
    let y := Q.chart.symm (bornDeeperExtension G (s,z))
    y = bornDeeperExitCoord G z - s • axis 1 ∧ ‖y‖ ≤ 5*R/8 ∧ y 0 = -R/2-s ∧
      (∀ j : Fin 5, j ≠ 0 → y j = bornDeeperExitCoord G z j)
  old_height : ∀ s ∈ Icc 0 (bornDeeperTime R c), ∀ z : Circle,
    S.f (bornDeeperExtension G (s,z)) = S.f p + (-R/2) - s
  old_equation : ∀ s ∈ Icc 0 (bornDeeperTime R c), ∀ z : Circle,
    HasMFDerivAt IR fiveModel (fun t => bornDeeperExtension G (t,z)) s
      ((1:ℝ →L[ℝ] ℝ).smulRight (originalOldUnit S (bornDeeperExtension G (s,z)))) ∧
    dfV fiveModel S.f (originalOldUnit S) (bornDeeperExtension G (s,z)) = -1
  common_germ : ∃ η : ℝ, 0 < η ∧ ∀ s ∈ Ioo (-η) η, ∀ z : Circle,
    bornDeeperExtension G (s,z) = bornFlowCylinder G ε (L+s,z)
  joined_smooth : ∀ t ∈ Icc 0 (L+(bornDeeperTime R c)), ∀ z : Circle,
    ContMDiffAt IC nativeModel ∞ (bornDeeperJoined G) (t,z)
  joined_height : ∀ t ∈ Icc 0 (L+(bornDeeperTime R c)), ∀ z : Circle,
    B.f (bornDeeperJoined G (t,z)) = B.f pBorn-ε-t
  joined_embedding : IsClosedEmbedding
    (fun q : (Icc 0 (L+(bornDeeperTime R c)) ×ˢ (univ : Set Circle)) => bornDeeperJoined G q.val)
  extension_embedding : IsClosedEmbedding
    (fun q : (Icc 0 (bornDeeperTime R c) ×ˢ (univ : Set Circle)) => bornDeeperExtension G q.val)
  extension_rank : ∀ s ∈ Icc 0 (bornDeeperTime R c), ∀ z : Circle,
    Injective (mfderiv IC nativeModel (bornDeeperExtension G) (s,z))
  end_mark : ∀ z : Circle,
    let x := bornDeeperJoined G (L+(bornDeeperTime R c),z)
    (Q.chart.symm x) 0 = c ∧ S.f x = S.f p+c ∧ B.f x = S.f p+c ∧
      Q.chart (Q.chart.symm x) = x ∧ x ∉ F.K

theorem bornDeeperSlice_of_markedExit (H : BornDeeperOutlet G) (hR : B.δ = R)
    (hε : 0 < ε) (hr : √(2*ε) < F.low.r₀)
    {c : ℝ} (hc : c ∈ Icc (-5*R/8) (-R/2)) : BornDeeperSlice G c := by
  have hd : (bornDeeperTime R c) ∈ Icc 0 (R/8) := by
    unfold bornDeeperTime
    exact ⟨by linarith [hc.2],by linarith [hc.1]⟩
  have hlift (s : ℝ) (hs : s ∈ Icc 0 (bornDeeperTime R c)) : s ∈ Icc 0 (R/8) := ⟨hs.1,hs.2.trans hd.2⟩
  have hfull (t : ℝ) (ht : t ∈ Icc 0 (L+(bornDeeperTime R c))) : t ∈ Icc 0 (L+R/8) :=
    ⟨ht.1,by linarith [ht.2,hd.2]⟩
  have hC (s : ℝ) (hs : s ∈ Icc 0 (bornDeeperTime R c)) (z : Circle) :=
    bornDeeperCoord_clear G H hR (hlift s hs) z
  have hstrip (s : ℝ) (hs : s ∈ Icc 0 (bornDeeperTime R c)) (z : Circle) :
      bornDeeperExtension G (s,z) ∈ bornDeeperStrip Q R := ⟨_,(hC s hs z).2,rfl⟩
  have hS := bornDeeperStrip_fields (F := F) hR
  refine {
    time := hd
    strip_open := isOpen_bornDeeperStrip hR
    strip_fields := hS
    start := bornDeeperExtension_zero G H
    incoming := fun _ ht z => bornDeeperJoined_before G ht z
    outgoing := fun _ hs z => bornDeeperJoined_after G H hs.1 z
    old_flow := ?_
    support_clear := ?_
    exact_coordinates := ?_
    old_height := fun s hs z => bornDeeperExtension_height G H hR (hlift s hs) z
    old_equation := ?_
    common_germ := bornDeeperExtension_uniform_germ G H hR hε hr
    joined_smooth := fun t ht z => bornDeeperJoined_smoothAt G H hR hε hr (q := (t,z)) (hfull t ht).2
    joined_height := fun t ht z => bornDeeperJoined_height G H hR (hfull t ht) z
    joined_embedding := bornDeeperJoined_closedEmbedding G H hR hε hr hd.2
    extension_embedding := ?_
    extension_rank := fun s hs z => bornDeeperExtension_rank G H hR hε hr (hC s hs z).2.1
    end_mark := ?_ }
  · intro s hs z
    have hx := bornDeeperExit_target G H hR z
    have hsB : bornDeeperCoord G (s,z) ∈ ball (0:E5) B.δ := hR.symm ▸ (hC s hs z).2.1
    exact (Q.line _ (Q.chart.map_target hx) s (B.ball_source hsB)).trans
      (congrArg (fun x => Q.motion.flow x s) (H.read z))
  · intro s hs z
    have hx := bornDeeperStrip_safe (F := F) hR (hstrip s hs z)
    exact ⟨hstrip s hs z,hx.2.2.2.2.2,hx.2.1,hx.2.2.1,hx.2.2.2.1⟩
  · intro s hs z
    rw [bornDeeperExtension_chart G hR (hC s hs z).2.1]
    exact ⟨rfl,(hC s hs z).1,bornDeeperCoord_axis G H s z,
      fun _ hj => bornDeeperCoord_lateral G s z hj⟩
  · intro s hs z
    exact ⟨bornDeeperExtension_integral G H hR (hC s hs z).2.1,
      originalOldUnit_rate S (bornDeeperStrip_safe (F := F) hR (hstrip s hs z)).2.2.2.2.1⟩
  · let : CompactSpace Circle := isCompact_iff_compactSpace.mp (isCompact_sphere (0:ℂ) 1)
    let T := Icc 0 (bornDeeperTime R c) ×ˢ (univ : Set Circle)
    let : CompactSpace T := isCompact_iff_compactSpace.mp (isCompact_Icc.prod isCompact_univ)
    have hs : ContMDiffOn IC nativeModel ∞ (bornDeeperExtension G) T :=
      (bornDeeperExtension_smooth G H hR hε hr).mono
        (fun q hq => (hC q.1 hq.1 q.2).2.1)
    apply hs.continuousOn.domRestrict.isClosedEmbedding
    intro u v he
    have h := congrArg S.f he
    change S.f (bornDeeperExtension G (u.val.1,u.val.2)) =
      S.f (bornDeeperExtension G (v.val.1,v.val.2)) at h
    rw [bornDeeperExtension_height G H hR (hlift _ u.property.1),
      bornDeeperExtension_height G H hR (hlift _ v.property.1)] at h
    have ht : u.val.1 = v.val.1 := by linarith
    refine Subtype.ext (Prod.ext ht ?_)
    change bornDeeperExtension G (u.val.1,u.val.2) =
      bornDeeperExtension G (v.val.1,v.val.2) at he
    rw [← ht] at he
    exact bornDeeperExtension_time_injective G H hR hε hr (hlift _ u.property.1) he
  · intro z
    change (Q.chart.symm (bornDeeperJoined G (L+(bornDeeperTime R c),z))) 0 = c ∧ _
    rw [bornDeeperJoined_after G H hd.1]
    have hcut : (bornDeeperTime R c) ∈ Icc 0 (bornDeeperTime R c) := ⟨hd.1,le_rfl⟩
    have hY := bornDeeperExtension_chart G hR (hC _ hcut z).2.1
    have hh := bornDeeperExtension_height G H hR hd z
    have hx := bornDeeperStrip_safe (F := F) hR (hstrip _ hcut z)
    refine ⟨?_,?_,?_,Q.chart.right_inv hx.1,hx.2.2.2.2.2⟩
    · rw [hY,bornDeeperCoord_axis G H]
      unfold bornDeeperTime
      ring
    · rw [hh]
      unfold bornDeeperTime
      ring
    · rw [hS.1 (hstrip _ hcut z),hh]
      unfold bornDeeperTime
      ring

end Poincare4D.B2S
