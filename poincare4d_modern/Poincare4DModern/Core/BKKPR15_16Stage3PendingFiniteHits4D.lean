import Poincare4DModern.Core.BKKPR15_16Stage3PendingProtectedRebase4D
import Poincare4DModern.Core.BKKPR15_16Stage3FiniteWhitneyHits4D

/-! Current whole strict-interior hit finiteness from protected boundary
neighborhoods and actual transversality. The original finite set covers
all hits near the unchanged guiding boundary; its complement is a
compact subset of the strict model lens. -/
set_option autoImplicit false
noncomputable section
namespace Poincare4DModern.Core
open Set Metric Topology Filter Function
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ,Euc4)) ∞ M]
  {r : M → HalfLine} {δ_geom δ δ' : ControlRadius} {K : Set M} {ι : Type}
  {P : TwoScaleGenuineSmoothCInfDETInput r δ_geom K ι}
  {S : Stage2BalancedDETData P δ} (D : Stage3MixedWhitneyArcs S)
  (V : Stage2BalancedDETData P δ')
  {L : Set D.κ} {N : D.κ → Set M} (hProtect : D.ProtectedCoreAgreement V L N)

/-- Local finiteness of current original sheet intersections with one
pending strict Whitney interior. No new global intersection enumeration
or perturbation is needed when the current whole transversality is known. -/
theorem stage3_pending_strict_hits_finite
    {k : D.κ} (hk : k ∈ L) {α : Euc 2 → M} {U : Set (Euc 2)}
    (hU : IsOpen U) (hLU : parabLens2D ⊆ U)
    (hsm : ContMDiffOn (𝓘(ℝ,Euc 2)) (𝓘(ℝ,Euc4)) ∞ α U)
    (hB : α '' (parabLens2D \ parabLensInt2D) ⊆ interior (N k))
    (hFin : {pa : Euc 2 × SheetDom ι | pa.1 ∈ parabLensInt2D ∧
      α pa.1 = sheetCore S.F₁ S.G₁ pa.2}.Finite)
    (htrD : ∀ p ∈ parabLensInt2D, ∀ i (x : ClosedD2),
      IsManifoldTransverseAt 4 α (discCoreMap4D (V.F₁ i)) p x.1)
    (htrG : ∀ p ∈ parabLensInt2D, ∀ i (u : SphereS2),
      IsManifoldTransverseAt 4 α (sphereLocalCoreMap4D (V.G₁ i) u) p (sphereLocalCoord4D u)) :
    {pa : Euc 2 × SheetDom ι | pa.1 ∈ parabLensInt2D ∧
      α pa.1 = sheetCore V.F₁ V.G₁ pa.2}.Finite := by
  let A := parabLens2D ∩ α ⁻¹' (interior (N k))ᶜ
  have hCont : ContinuousOn α parabLens2D := hsm.continuousOn.mono hLU
  have hA : IsCompact A := by
    letI : CompactSpace parabLens2D := isCompact_iff_compactSpace.mp isCompact_parabLens2D
    let A' := (fun p : parabLens2D => α p.1) ⁻¹' (interior (N k))ᶜ
    have hA' : IsCompact A' := (isOpen_interior.isClosed_compl.preimage hCont.domRestrict).isCompact
    have heq : Subtype.val '' A' = A := by
      ext p
      constructor
      · rintro ⟨z,hz,rfl⟩
        exact ⟨z.2,hz⟩
      · intro hp
        exact ⟨⟨p,hp.1⟩,hp.2,rfl⟩
    rw [← heq]
    exact hA'.image continuous_subtype_val
  have hAint : A ⊆ parabLensInt2D := by
    intro p hp
    by_contra hnot
    exact hp.2 (hB ⟨p,⟨hp.1,hnot⟩,rfl⟩)
  have hFinNew := stage3_finite_actual_core_hits_on_compact V hA hU
    (Set.inter_subset_left.trans hLU) hsm
    (fun p hp => htrD p (hAint hp)) (fun p hp => htrG p (hAint hp))
  refine (hFin.union hFinNew).subset ?_
  rintro ⟨p,a⟩ ⟨hp,he⟩
  by_cases hN : α p ∈ interior (N k)
  · left
    refine ⟨hp,?_⟩
    rcases a with ⟨i,x⟩|⟨i,u⟩
    · change α p = (V.F₁ i).core x at he
      exact he.trans ((hProtect k hk).1 i x (Or.inr (by rw [← he]; exact interior_subset hN)))
    · change α p = (V.G₁ i).core u at he
      exact he.trans ((hProtect k hk).2 i u (Or.inr (by rw [← he]; exact interior_subset hN)))
  · right
    exact ⟨⟨parabLensInt2D_subset_parabLens2D hp,hN⟩,he⟩

#print axioms stage3_pending_strict_hits_finite

end Poincare4DModern.Core
