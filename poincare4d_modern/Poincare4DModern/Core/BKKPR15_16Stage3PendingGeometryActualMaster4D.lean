import Poincare4DModern.Core.BKKPR15_16Stage3PendingGeometryModelFinish4D
import Poincare4DModern.Core.BKKPR15_16Stage3ActualMasterPaste4D

/-! Direct use of the selected actual local master and its pasted
Whitney-moved sphere in the fixed pending-state update. No extra
foreign-patch source-cover or no-triple assumptions are introduced. -/
set_option autoImplicit false
noncomputable section
namespace Poincare4DModern.Core
open Set Metric Topology Filter Function
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ,Euc4)) ∞ M]
  {r : M → HalfLine} {δ_geom δ δ' δW : ControlRadius} {K : Set M} {ι : Type}
  {P : TwoScaleGenuineSmoothCInfDETInput r δ_geom K ι}
  {S : Stage2BalancedDETData P δ} {D : Stage3MixedWhitneyArcs S}
  (T : Stage3SelectedMixedWhitneyFamily D δW)
  {N : D.κ → Set M} {V V_F V' : Stage2BalancedDETData P δ'} {L L' : Set D.κ}
  (R : Stage3PendingGeometry T N V L) (hLL : L' ⊆ L)
  {Dcur : Stage3MixedWhitneyArcs V_F} {kcur : Dcur.κ} {O C₀ : Set M}
  (A : Stage3ActualMasterLocalOutput Dcur kcur
    (fun l : L' => (T.framed l.1).wCore) O C₀)

include R hLL

/-- Feed the exact existing local-master record and paste output into
all three pending geometry clauses. The stationary disc edits avoid
foreign pending W's, and the intermediate F clearing kept the actual
sphere family unchanged. -/
theorem stage3_pending_geometry_local_of_actual_master
    (Gm : CInfFramedSphere M K)
    (hPaste : ∀ p ∈ stage3MoveRect A.t A.s,
      Gm.core (Dcur.sphereStripParam kcur p) = stage3MovedCore A.moved p)
    (hOut : ∀ u ∉ Dcur.sphereStripParam kcur '' stage3MoveRect A.t A.s,
      Gm.core u = (V_F.G₁ (Dcur.pair kcur).sphere).core u)
    (hGerm : ∀ u ∉ Dcur.sphereStripParam kcur '' stage3MoveRect A.t A.s,
      sphereLocalCoreMap4D Gm u =ᶠ[𝓝 (sphereLocalCoord4D u)]
        sphereLocalCoreMap4D (V_F.G₁ (Dcur.pair kcur).sphere) u)
    (hAfterF : ∀ i, V'.F₁ i = V_F.F₁ i)
    (hAfterG : V'.G₁ = V_F.replaceSphereFamily (Dcur.pair kcur).sphere Gm)
    (hClearG : ∀ i, V_F.G₁ i = V.G₁ i)
    {UF : Set M} (hF : ∀ i, CoreEditSupported (V.F₁ i).core (V'.F₁ i).core UF)
    (hFforeign : ∀ k ∈ L', Disjoint UF ((T.framed k).wCore '' parabLens2D)) :
    (∀ k ∈ L', ∀ p ∈ parabLensInt2D, ∀ i (u : SphereS2),
      IsManifoldTransverseAt 4 (T.framed k).wCore
        (sphereLocalCoreMap4D (V'.G₁ i) u) p (sphereLocalCoord4D u)) ∧
    (∀ k ∈ L', ∀ p ∈ parabLensInt2D, ∀ a b : SheetDom ι, a ≠ b →
      sheetCore V'.F₁ V'.G₁ a = sheetCore V'.F₁ V'.G₁ b →
      (T.framed k).wCore p ≠ sheetCore V'.F₁ V'.G₁ a) ∧
    (∀ k ∈ L', ∀ l ∈ L', k ≠ l →
      ∀ p ∈ parabLens2D, ∀ q ∈ parabLens2D,
      (T.framed k).wCore p = (T.framed l).wCore q →
      ∀ a : SheetDom ι, (T.framed k).wCore p ≠ sheetCore V'.F₁ V'.G₁ a) := by
  let j₀ := (Dcur.pair kcur).sphere
  let ψ := Dcur.sphereStripParam kcur
  let PG := stage3MoveRect A.t A.s
  let f := stage3MovedCore A.moved
  have hself : V'.G₁ j₀ = Gm := by rw [hAfterG]; exact V_F.replaceSphereFamily_self j₀ Gm
  have hψ : Function.Injective ψ :=
    p1aSphereStripSource_injective (Dcur.sphereNorth kcur) (Dcur.sphereStripHomeomorph kcur).injective
  have hEq (p : Euc 2) (hp : p∈PG) : f p = (V'.G₁ j₀).core (ψ p) := by
    rw [hself]; exact (hPaste p hp).symm
  have hStatEq (i : ι) (u : SphereS2) (ho : ¬(i=j₀ ∧ u∈ψ '' PG)) :
      (V'.G₁ i).core u = (V.G₁ i).core u := by
    by_cases hi : i=j₀
    · subst i; rw [hself,← hClearG]; exact hOut u (fun h => ho ⟨rfl,h⟩)
    · rw [hAfterG,V_F.replaceSphereFamily_ne j₀ Gm i hi,hClearG]
  have hStatGerm (i : ι) (u : SphereS2) (ho : ¬(i=j₀ ∧ u∈ψ '' PG)) :
      sphereLocalCoreMap4D (V'.G₁ i) u =ᶠ[𝓝 (sphereLocalCoord4D u)]
        sphereLocalCoreMap4D (V.G₁ i) u := by
    by_cases hi : i=j₀
    · subst i; rw [hself,← hClearG]; exact hGerm u (fun h => ho ⟨rfl,h⟩)
    · rw [hAfterG,V_F.replaceSphereFamily_ne j₀ Gm i hi,hClearG]
      exact EventuallyEq.rfl
  refine stage3_pending_geometry_local_of_model T R hLL j₀ ψ PG f hψ hEq hStatEq hStatGerm hF hFforeign
    ?_ ?_ ?_ ?_ ?_
  · intro p hp k hk q hq
    rw [hself]
    intro he
    have hLocal : sphereLocalCoreMap4D Gm (ψ p) (sphereLocalCoord4D (ψ p)) = Gm.core (ψ p) := by
      unfold sphereLocalCoreMap4D
      rw [sphereLocalParam4D_sphereLocalCoord4D]
      exact Gm.extMap_eq _ ⟨0,Metric.mem_closedBall_self zero_le_one⟩
    have hHit : f p = (T.framed k).wCore q := (hPaste p hp).symm.trans (hLocal.symm.trans he.symm)
    exact A.foreign_hit_transverse_after_paste Gm (fun p hp => (hPaste p hp).symm)
      (i := ⟨k,hk⟩) hp hq hHit he
  · intro p hp i x
    rw [hAfterF]
    exact A.noF p hp i x
  · intro p hp k hk q hq he i u hstat
    rw [← hClearG]
    exact (A.foreign_hit_no_triples (i := ⟨k,hk⟩) hp hq he).2.1 i u hstat
  · intro p p' hp hp' hne he k hk q hq h
    exact (A.foreign_hit_no_triples (i := ⟨k,hk⟩) hp hq h).1 p' hp' hne.symm he
  · intro p hp k hk l hl q hq v hv he he'
    by_contra hnot
    have hpq : (⟨k,hk⟩,q) ≠ (⟨l,hl⟩,v) := by
      intro h
      exact hnot ⟨congrArg Subtype.val (congrArg Prod.fst h),congrArg Prod.snd h⟩
    exact (A.foreign_hit_no_triples (i := ⟨k,hk⟩) hp hq he).2.2 ⟨l,hl⟩ v hv hpq he'

#print axioms stage3_pending_geometry_local_of_actual_master

end Poincare4DModern.Core
