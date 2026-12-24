import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.OAI_SwarmSep_Assemble4D
import Submission.P4D.Poincare4DModern.Core.OAI_SwarmSep_ProperThin4D

set_option maxSynthPendingDepth 3

noncomputable section


/-! Final body-relative assembly after interior-core surgery. The full
open-base clearance required by v2 follows from core clearance and an
already proper outer collar, by exact normal thinning. -/
set_option autoImplicit false
noncomputable section

namespace Poincare4DModern.Core
open Set Metric Topology Function
open scoped ContDiff Manifold
open Poincare4DModern.DiffTop

section
variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {δ_geom δ_out η_fill : ControlRadius} {K : Set M} {ι : Type}
  {P : TwoScaleGenuineSmoothCInfDETInput r δ_geom K ι}
  {OG : TwoScaleProp16_1Output P δ_out η_fill}
  {N₀ : OG.κ → Set M} {G_W : ∀ k : OG.κ, SmoothModelHeight2Grope4D (OG.b_W k)}

def sepSurgeryOpen (Q : P1BGeometricHandoffV3 OG N₀ G_W) (k : OG.κ) : Set M :=
  (r ⁻¹' sepShellBand δ_out (sepGropeShell OG k) ∩ OG.obstacleWExtᶜ) \
    ((⋃ l, (G_W l).toEmbeddedCappedGrope4D.bodyCarrier) ∪ (⋃ l, range (Q.dual l).framing))

theorem isOpen_sepSurgeryOpen (Q : P1BGeometricHandoffV3 OG N₀ G_W)
    (hGW : ∀ k, (G_W k).toEmbeddedCappedGrope4D.carrier ⊆ N₀ k)
    (hNlf : LocallyFinite N₀) (k : OG.κ) : IsOpen (sepSurgeryOpen Q k) := by
  have hB : IsClosed (⋃ l, (G_W l).toEmbeddedCappedGrope4D.bodyCarrier) :=
    (hNlf.subset fun l => (G_W l).toEmbeddedCappedGrope4D.bodyCarrier_subset_carrier.trans (hGW l)).isClosed_iUnion
      fun l => (G_W l).isCompact_bodyCarrier_v2.isClosed
  let _ : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  let _ : CompactSpace SphereS2 := isCompact_iff_compactSpace.mp (isCompact_sphere _ _)
  have hD : IsClosed (⋃ l, range (Q.dual l).framing) :=
    (hNlf.subset fun l => (Q.dual_sub l).trans interior_subset).isClosed_iUnion
      fun l => (isCompact_range (Q.dual l).framing.continuous).isClosed
  exact (((isOpen_sepShellBand δ_out (sepGropeShell OG k)).preimage P.continuous_r).inter
    OG.isClosed_obstacleWExt.isOpen_compl).sdiff (hB.union hD)

/-- Reduce the final v2 data to a core-level geometric construction
with exact proper collars. The remaining core separation only has to
be checked for pairs in overlapping shell windows. -/
theorem sepBalancedCaps_of_coreSurgery
    (Q : P1BGeometricHandoffV3 OG N₀ G_W)
    (hNdisj : ∀ k, Disjoint (N₀ k) OG.obstacleW)
    (hNsmall : ∀ k, HasControlDiameter r (gropeHeightRaisingRadius δ_out) (N₀ k))
    (hGW : ∀ k, (G_W k).toEmbeddedCappedGrope4D.carrier ⊆ N₀ k)
    (hNouter : ∀ k l, Disjoint (N₀ k) ((OG.outerCollar l).collarMap '' outerCollarOuterHalf))
    (hNother : ∀ k l, k ≠ l → Disjoint (N₀ k) (range (OG.outerCollar l).collarMap))
    (hBody : Pairwise (fun k l => Disjoint (G_W k).toEmbeddedCappedGrope4D.bodyCarrier
      (G_W l).toEmbeddedCappedGrope4D.bodyCarrier))
    (hInner : ∀ k, (OG.outerCollar k).collarMap '' outerCollarInnerOpen ⊆
      (G_W k).stage1.toThickened.intSet)
    (hNlf : LocallyFinite N₀)
    (C : ∀ k (i : Height2CapIndex (G_W k)), SmoothCap4D (height2CapBoundary (G_W k) i))
    (hCore : ∀ k i (u : ClosedD2), (u : Euc2) ∈ OpenD2 → (C k i).disc.core u ∈ sepSurgeryOpen Q k)
    (hCollar : ∀ k i, ∃ c : ℝ, c < 1 ∧ ∀ p : StandardHandle, c ≤ ‖(p.1 : Euc2)‖ →
      (p.1 : Euc2) ∈ OpenD2 → (C k i).disc.framing p ∈ sepSurgeryOpen Q k)
    (hNear : ∀ j j' : Σ k, Height2CapIndex (G_W k), j ≠ j' →
      sepShellFirst (sepGropeShell OG j.1) ≤ sepShellLast (sepGropeShell OG j'.1) →
      sepShellFirst (sepGropeShell OG j'.1) ≤ sepShellLast (sepGropeShell OG j.1) →
      Disjoint (range (C j.1 j.2).disc.core) (range (C j'.1 j'.2).disc.core))
    (hSign : ∀ k i (u v : ClosedD2), u ≠ v → (C k i).disc.core u = (C k i).disc.core v →
      manifoldTransverseSign4D P.orient
        (discCoreMap4D (C k i).disc) (discCoreMap4D (C k i).disc) u.1 v.1 ≠ 0)
    (hFin : ∀ k i, {p : ClosedD2 × ClosedD2 | p.1 ≠ p.2 ∧
      (C k i).disc.core p.1 = (C k i).disc.core p.2}.Finite)
    (hTriple : ∀ k i (x y z : ClosedD2), x ≠ y → x ≠ z → y ≠ z →
      (C k i).disc.core x = (C k i).disc.core y → (C k i).disc.core x ≠ (C k i).disc.core z)
    (hBal : ∀ k i, discSelfInterSignSum P.orient (C k i).disc = 0) :
    Nonempty (V3BalancedCoreCaps_v2 Q (sepEnlargedNhd OG N₀ G_W)) := by
  classical
  choose rc hrc hc using hCollar
  have hthin (k : OG.κ) (i : Height2CapIndex (G_W k)) :=
    (C k i).sep_thinProperIntoOpen (isOpen_sepSurgeryOpen Q hGW hNlf k)
      (hCore k i) (rc k i) (hrc k i) (hc k i)
  choose D _hDsub hDO hDmap hDcore _hDcoll using hthin
  have hRange (k : OG.κ) (i : Height2CapIndex (G_W k)) :
      range (D k i).disc.core = range (C k i).disc.core :=
    congrArg range (funext (hDcore k i))
  apply sepBalancedCaps_of_local_surgery Q hNdisj hNsmall hGW hNouter hNother hBody hInner hNlf D
  · intro k i x hx
    exact (hDO k i hx).1.1
  · intro k i x hx
    exact (hDO k i hx).1.2
  · intro k i l
    exact Set.disjoint_left.mpr fun x hx hb =>
      (hDO k i hx).2 (Or.inl (mem_iUnion.mpr ⟨l,hb⟩))
  · intro k i l
    exact Set.disjoint_left.mpr fun x hx hb =>
      (hDO k i hx).2 (Or.inr (mem_iUnion.mpr ⟨l,hb⟩))
  · intro j j' h h1 h2
    rw [hRange j.1 j.2,hRange j'.1 j'.2]
    exact hNear j j' h h1 h2
  · intro k i u v huv heq
    rw [hDmap k i]
    rw [hDcore k i u,hDcore k i v] at heq
    exact hSign k i u v huv heq
  · intro k i
    simpa only [hDcore] using hFin k i
  · intro k i x y z hxy hxz hyz hEq
    rw [hDcore k i x,hDcore k i y] at hEq
    rw [hDcore k i x,hDcore k i z]
    exact hTriple k i x y z hxy hxz hyz hEq
  · intro k i
    have he : (fun u : Euc2 => (D k i).disc.extMap (euc2ProdToEuc4 (u,0))) =
        fun u : Euc2 => (C k i).disc.extMap (euc2ProdToEuc4 (u,0)) := hDmap k i
    unfold discSelfInterSignSum selfInterSignSum4D
    rw [he]
    exact hBal k i

end
end Poincare4DModern.Core

#print axioms Poincare4DModern.Core.isOpen_sepSurgeryOpen
#print axioms Poincare4DModern.Core.sepBalancedCaps_of_coreSurgery
