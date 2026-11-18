import B2SBornDeeperContinuation

noncomputable section
set_option autoImplicit false

open Set Metric Filter Function Topology TopologicalSpace Manifold
open scoped Manifold ContDiff
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Morse

namespace Poincare4D.B2S
open ProperCobordism Section10Skeleton NativeComparisonTransport ProperMorseHandleCharts
open NativeRelativeCriticalSwap

attribute [local instance] finrank_real_complex_fact'
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

local notation "IR" => 𝓘(ℝ,ℝ)
local notation "IE" => 𝓘(ℝ,E5)
local notation "IS" => (𝓡 1)
local notation "IC" => (ModelWithCorners.prod IR IS)

variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P] {U : Opens P}
variable {Z : RelTriad U} {D : BoundaryData Z} {S : MorseState D} {p : W U}
  {Q : OriginalOldFlowbox S p} {R a b ε : ℝ}
  {B : NativeBirthHeight S Q.chart a (S.f p) b}
  {F : NativeBirthField B (Q.chart '' ball (0:E5) (R/4))}
  (G : BornDeeperIncomingFlow (ε := ε) F)

local notation "L" => bornOldExitTime B ε (-R/2)

omit [T2Space P] in
theorem bornDeeperExitCoord_smooth (H : BornDeeperOutlet G) (hR : B.δ = R)
    (hε : 0 < ε) (hr : √(2*ε) < F.low.r₀) :
    ContMDiff IS IE ∞ (bornDeeperExitCoord G) := by
  have he : (fun z : Circle => bornDeeperCoord G (0,z)) = bornDeeperExitCoord G := by
    funext z
    simp [bornDeeperCoord]
  rw [← he]
  exact (bornDeeperCoord_smooth G H hR hε hr).comp (contMDiff_const.prodMk contMDiff_id)

omit [T2Space P] in
theorem bornDeeperExitCoord_rank (H : BornDeeperOutlet G) (hR : B.δ = R)
    (hε : 0 < ε) (hr : √(2*ε) < F.low.r₀) (z : Circle) :
    Injective (mfderiv IS IE (bornDeeperExitCoord G) z) := by
  let f : W U → W U := fun x => G.flow x (-L)
  let undo : E5 → W U := f ∘ Q.chart
  have hf : ContMDiff nativeModel nativeModel ∞ f :=
    G.smooth.comp (contMDiff_const.prodMk contMDiff_id)
  have hsrc : bornDeeperExitCoord G z ∈ Q.chart.source :=
    Q.chart.map_target (bornDeeperExit_target G H hR z)
  have hc := (Q.chart.contMDiffOn_toFun.contMDiffAt
    (Q.chart.open_source.mem_nhds hsrc)).mdifferentiableAt (by simp)
  have hu : MDifferentiableAt IE nativeModel undo (bornDeeperExitCoord G z) :=
    ((hf (Q.chart (bornDeeperExitCoord G z))).mdifferentiableAt (by simp)).comp _ hc
  have he : undo ∘ bornDeeperExitCoord G = bornAttachingCircle F ε := by
    funext w
    change G.flow (Q.chart (bornDeeperExitCoord G w)) (-L) = _
    rw [H.read w]
    change G.flow (G.flow (bornAttachingCircle F ε w) L) (-L) = _
    rw [← G.add,neg_add_cancel,G.zero]
  have hD := mfderiv_comp z hu
    ((bornDeeperExitCoord_smooth G H hR hε hr z).mdifferentiableAt (by simp))
  rw [he] at hD
  intro v w hvw
  apply bornAttachingCircle_rank F hε hr z
  exact (DFunLike.congr_fun hD v).trans
    ((congrArg _ hvw).trans (DFunLike.congr_fun hD w).symm)

omit [T2Space P] in
/-- On the closed strip the smooth extension has injective native differential.
Recover elapsed time and the immutable starting coordinates in the chart. -/
theorem bornDeeperExtension_rank (H : BornDeeperOutlet G) (hR : B.δ = R)
    (hε : 0 < ε) (hr : √(2*ε) < F.low.r₀) {q : ℝ × Circle}
    (hq : bornDeeperCoord G q ∈ ball (0:E5) R) :
    Injective (mfderiv IC nativeModel (bornDeeperExtension G) q) := by
  let τ : E5 → ℝ := fun y => -R/2-y 0
  let read : E5 → ℝ × E5 := fun y => (τ y,y+τ y • axis 1)
  let IP := ModelWithCorners.prod IR IE
  have hτ : ContMDiff IE IR ∞ τ :=
    (contDiff_const.sub (contDiff_apply ℝ (fun _ : Fin 5 => ℝ) 0)).contMDiff
  have hread : ContMDiff IE IP ∞ read :=
    hτ.prodMk (contMDiff_id.add (hτ.smul contMDiff_const))
  have he : read ∘ bornDeeperCoord G = Prod.map id (bornDeeperExitCoord G) := by
    funext v
    rcases v with ⟨s,z⟩
    have hs : τ (bornDeeperCoord G (s,z)) = s := by
      change -R/2-bornDeeperCoord G (s,z) 0 = s
      rw [bornDeeperCoord_axis G H]
      ring
    change (τ (bornDeeperCoord G (s,z)),
      bornDeeperCoord G (s,z)+τ (bornDeeperCoord G (s,z)) • axis 1) =
        (s,bornDeeperExitCoord G z)
    rw [hs]
    simp [bornDeeperCoord]
  have hC := ((bornDeeperCoord_smooth G H hR hε hr) q).mdifferentiableAt (by simp)
  have hD := mfderiv_comp q ((hread (bornDeeperCoord G q)).mdifferentiableAt (by simp)) hC
  rw [he] at hD
  have hI : Injective (mfderiv IC IP (Prod.map id (bornDeeperExitCoord G)) q) := by
    rw [mfderiv_prodMap mdifferentiableAt_id
      ((bornDeeperExitCoord_smooth G H hR hε hr q.2).mdifferentiableAt (by simp)), mfderiv_id]
    intro u v huv
    have ht := congrArg (fun x : ℝ × E5 => x.1) huv
    change u.1 = v.1 at ht
    have hs := congrArg (fun x : ℝ × E5 => x.2) huv
    exact Prod.ext ht (bornDeeperExitCoord_rank G H hR hε hr q.2 hs)
  have hCoord : Injective (mfderiv IC IE (bornDeeperCoord G) q) := by
    intro u v huv
    apply hI
    exact (DFunLike.congr_fun hD u).trans
      ((congrArg _ huv).trans (DFunLike.congr_fun hD v).symm)
  have hsrc : bornDeeperCoord G q ∈ Q.chart.source := B.ball_source (hR.symm ▸ hq)
  have hChart := (Q.chart.contMDiffOn_toFun.contMDiffAt
    (Q.chart.open_source.mem_nhds hsrc)).mdifferentiableAt (by simp)
  have hInv := (Q.chart.isLocalDiffeomorphAt IE nativeModel ∞ hsrc).isInvertible_mfderiv (by simp)
  change Injective (mfderiv IC nativeModel (Q.chart ∘ bornDeeperCoord G) q)
  rw [mfderiv_comp q hChart hC]
  exact hInv.injective.comp hCoord

end Poincare4D.B2S
