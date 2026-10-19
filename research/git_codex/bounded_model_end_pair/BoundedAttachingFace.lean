import OriginalLowerExtension
import ModelEndPairRelative

noncomputable section
set_option autoImplicit false
open Set Function Topology
open scoped NNReal
namespace Poincare4D.BoundedModelEndPair
open DifferentialGeometry.Topology
open DifferentialGeometry.Topology.Morse
open DifferentialGeometry.Topology.Morse.CellAttachment
open PositiveConeGauge PositiveConeCompactCollar EndRoundingSameCut CompactLowerNormalExtension

variable {n k : ℕ} (hk : k≤n) (c ε : ℝ) (hε : 0<ε)
variable (C : Config) (D : ℝ) (hD : 0<D)

/-- The compact lower extension agrees with the original raw cap map on
its complete attaching rectangle, including all closed-face corners. -/
theorem bounded_lower_cap_gluing (u : NegativeUnit k)
    (w : PositiveCoordinates (n-k)) (hw : w∈rectangle C.r₀ C.h) :
    (lowerHomeomorph hk c ε hε C D hD 1 (boundaryLower hk c ε hε u w)).1 =
      (capTransport hk ε hε (gaugeHomeomorph C.r₀ C.h C.r₁ C.r₀_pos C.h_pos C.r₁_pos 1)
        (boundaryCap hk ε hε u w)).1 := by
  have hc := lowerTo_from hk c ε hε (u,(w,0))
  have hd : lowerDepth hk ε (boundaryLower hk c ε hε u w).1=0 :=
    congrArg (fun q : LowerCoordinates n k => (q.2.2:ℝ)) hc
  have hp : (lowerToCoordinates hk c ε hε (boundaryLower hk c ε hε u w)).2.1=w :=
    congrArg (fun q : LowerCoordinates n k => q.2.1) hc
  rw [lowerHomeomorph_apply,lowerForward_front_raw hk c ε hε C D hD 1 _ hd (by rw [hp];exact hw)]
  change (lowerFromCoordinates hk c ε hε
    ((lowerToCoordinates hk c ε hε (boundaryLower hk c ε hε u w)).1,
      (forward C.r₀ C.h C.r₁ 1
        (lowerToCoordinates hk c ε hε (boundaryLower hk c ε hε u w)).2.1,
        (lowerToCoordinates hk c ε hε (boundaryLower hk c ε hε u w)).2.2))).1=_
  rw [show lowerToCoordinates hk c ε hε (boundaryLower hk c ε hε u w)=(u,(w,0)) from hc,
    capTransport_boundary]
  exact boundary_lower_cap hk c ε hε u (forward C.r₀ C.h C.r₁ 1 w)

theorem capPositive_boundary (u : NegativeUnit k) (w : PositiveCoordinates (n-k)) :
    capPositive hk ε (boundaryCap hk ε hε u w)=w := by
  apply Prod.ext
  · exact posPart_recombine hk _ _
  · rfl

theorem bounded_original_attaching (z : OriginalFace hk c ε C.r₀ C.h) :
    (lowerHomeomorph hk c ε hε C D hD 1
      (originalAttaching hk c ε C.r₀ C.h z)).1 =
      comparisonCell hk ε C.r₀ C.h C.r₁ hε C.r₀_pos C.h_pos C.r₁_pos z.1 := by
  let q : filledCap hk ε := ⟨z.1.1,⟨z.1.2.1,z.1.2.2.2.2⟩⟩
  obtain ⟨u,w,hlo,hcap⟩ := boundary_representation hk c ε hε q z.2
  have hl : originalAttaching hk c ε C.r₀ C.h z=boundaryLower hk c ε hε u w :=
    Subtype.ext hlo.symm
  have hw : w∈rectangle C.r₀ C.h := by
    have hr := (filled_mem_rectangular_iff hk ε C.r₀ C.h q).mp z.1.2
    rw [←hcap,capPositive_boundary] at hr
    exact hr
  rw [hl]
  change _=(capTransport hk ε hε
    (gaugeHomeomorph C.r₀ C.h C.r₁ C.r₀_pos C.h_pos C.r₁_pos 1) q).1
  rw [←hcap]
  exact bounded_lower_cap_gluing hk c ε hε C D hD u w hw

end Poincare4D.BoundedModelEndPair
