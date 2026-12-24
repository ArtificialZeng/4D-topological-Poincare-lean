import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Outer.BKKPR20_Step1_Step1BBarrierAssembly5D

set_option maxSynthPendingDepth 3

noncomputable section


/-! Local geometric certificates for the residual Step 1B surgeries.
No global spread assertion is a field of the certificate. -/

set_option autoImplicit false
noncomputable section

namespace Poincare4DModern.Outer
open Set Metric Topology Filter Function
open Poincare4DModern.Core Poincare4DModern.DiffTop
open scoped NNReal Topology ContDiff Manifold BigOperators Classical

private abbrev Euc5 := Euc 5

variable {P : Type} [MetricSpace P] [SecondCountableTopology P] [LocallyCompactSpace P]
  [ChartedSpace Euc4 P] [IsManifold (𝓘(ℝ, Euc4)) ∞ P]
  {U : Set P} {hU : IsOpen U} {D : CappedProperEndData U} {eU : U ≃ₜ Euc4}
  {δ : ControlRadius}

/-- Data for a locally finite family of geometric edits, with a finite number
of barrier layers. The edited field and Morse height need only satisfy the
local cutoff, Morse, and ascent conditions; there is no new spread hypothesis. -/
structure W2LocalEditCertificate5D (S : BoundedSpreadMorseStructure5D hU D eU δ) where
  ι : Type
  N : ℕ
  K : ι → Set (CappedInterior U)
  W : ι → Set (CappedInterior U)
  layer : ι → Fin N
  hK_cpt : ∀ i, IsCompact (K i)
  hK_lf : LocallyFinite (fun i => (Subtype.val : CappedInterior U → CappedCylinder U) '' K i)
  hW : ∀ i, IsOpen (W i)
  hdisj : Pairwise (Disjoint on W)
  hlf : LocallyFinite W
  hKW : ∀ i, K i ⊆ W i
  d : ℝ
  hd : 0 ≤ d
  hrK : ∀ i x, x ∈ K i → ∀ y, y ∈ K i → |S.r_sm y.1 - S.r_sm x.1| ≤ d
  g : CappedInterior U → ℝ
  Y : SmoothVectorField 5 (CappedInterior U)
  B : FlowBoxBarrierData5D K W g Y layer
  idx : CappedInterior U → Fin 6
  hg : ContMDiff (𝓘(ℝ, Euc5)) 𝓘(ℝ, ℝ) ∞ g
  hg_out : ∀ w : CappedInterior U, (∀ i, w ∉ K i) → g w = S.F_self w.1
  hY_out : ∀ w : CappedInterior U, (∀ i, w ∉ K i) → Y.toFun w = S.X_self.toFun w
  hg_bounds : ∀ w : CappedInterior U, -(1 / 2 : ℝ) < g w ∧ g w < 11 / 2
  hg_morse : IsMorse 5 g
  hcrit_fin : ∀ R : ℝ, {w : CappedInterior U | IsCriticalPt 5 g w ∧ S.r_sm w.1 ≤ R}.Finite
  hidx : ∀ p : CappedInterior U, IsCriticalPt 5 g p →
    ∀ (k' : ℕ) (_ : k' ≤ 5) (φ' : OpenPartialHomeomorph (CappedInterior U) Euc5),
      p ∈ φ'.source → φ' p = 0 →
      ContMDiffOn (𝓘(ℝ, Euc5)) (𝓘(ℝ, Euc5)) 1 φ' φ'.source →
      ContMDiffOn (𝓘(ℝ, Euc5)) (𝓘(ℝ, Euc5)) 1 φ'.symm φ'.target →
      (∀ y ∈ φ'.target, g (φ'.symm y) = g p + morseQuad k' 5 y) → k' = (idx p).1
  hself : ∀ w : CappedInterior U, IsCriticalPt 5 g w →
    g w ∈ Ioo (((idx w).1 : ℝ) - 1 / 4) (((idx w).1 : ℝ) + 1 / 4)
  hY_nn : ∀ x, 0 ≤ Y.lieDeriv g x
  hY_pos : ∀ x, 0 < Y.lieDeriv g x ↔ ¬ IsCriticalPt 5 g x

/-- Realize a local geometric edit using the existing barrier assembly,
preserving the control map and with a collar on which the field agrees. -/
theorem W2LocalEditCertificate5D.realize
    {S : BoundedSpreadMorseStructure5D hU D eU δ}
    (C : BoundedSpreadBoundaryCollar5D S) (E : W2LocalEditCertificate5D S) :
    ∃ (S' : BoundedSpreadMorseStructure5D hU D eU δ) (C' : BoundedSpreadBoundaryCollar5D S'),
      S'.Wctrl = S.Wctrl ∧ S'.r_sm = S.r_sm ∧
      S'.R_spread = (E.N + 1 : ℝ) * S.R_spread + E.N * E.d ∧
      S'.F_self ∘ Subtype.val = E.g ∧ S'.X_self = E.Y ∧ S'.critIdx = E.idx ∧
      C'.V₀ ⊆ C.V₀ ∧ C'.V₁ ⊆ C.V₁ ∧
      (∀ w : CappedInterior U, w.1 ∈ C'.V₀ ∪ C'.V₁ → S'.X_self.toFun w = S.X_self.toFun w) :=
  exists_boundedSpread_flowBox_interiorEdit_5d S C E.hK_cpt E.hK_lf
    E.hW E.hdisj E.hlf E.hKW E.hd E.hrK E.g E.Y E.B E.idx E.hg E.hg_out E.hY_out
    E.hg_bounds E.hg_morse E.hcrit_fin E.hidx E.hself E.hY_nn E.hY_pos

/-- End-path control depends only on the radial function. -/
theorem W2HasControlledEndPaths5D.congr_radius
    {S S' : BoundedSpreadMorseStructure5D hU D eU δ}
    {A : ℝ} (H : HasControlledEndPaths5D S A) (hr : S'.r_sm = S.r_sm) :
    HasControlledEndPaths5D S' A := by
  refine ⟨H.hC_pos, ?_, ?_⟩
  · simpa only [hr] using H.hBot
  · simpa only [hr] using H.hTop

/-- The data of an assembled edit, with exact control and collar transport. -/
structure W2LocalEditResult5D
    {S : BoundedSpreadMorseStructure5D hU D eU δ}
    (E : W2LocalEditCertificate5D S) (C : BoundedSpreadBoundaryCollar5D S) where
  S' : BoundedSpreadMorseStructure5D hU D eU δ
  C' : BoundedSpreadBoundaryCollar5D S'
  Wctrl_eq : S'.Wctrl = S.Wctrl
  r_sm_eq : S'.r_sm = S.r_sm
  spread_eq : S'.R_spread = (E.N + 1 : ℝ) * S.R_spread + E.N * E.d
  F_eq : S'.F_self ∘ Subtype.val = E.g
  X_eq : S'.X_self = E.Y
  idx_eq : S'.critIdx = E.idx
  V₀_subset : C'.V₀ ⊆ C.V₀
  V₁_subset : C'.V₁ ⊆ C.V₁
  collar_agrees : ∀ w : CappedInterior U, w.1 ∈ C'.V₀ ∪ C'.V₁ →
    S'.X_self.toFun w = S.X_self.toFun w

theorem W2LocalEditCertificate5D.realizeResult
    {S : BoundedSpreadMorseStructure5D hU D eU δ}
    (E : W2LocalEditCertificate5D S) (C : BoundedSpreadBoundaryCollar5D S) :
    Nonempty (W2LocalEditResult5D E C) := by
  obtain ⟨S', C', hw, hr, hs, hf, hx, hi, hV₀, hV₁, hA⟩ := E.realize C
  exact ⟨⟨S', C', hw, hr, hs, hf, hx, hi, hV₀, hV₁, hA⟩⟩

#print axioms W2LocalEditCertificate5D.realizeResult
#print axioms W2LocalEditCertificate5D.realize
#print axioms W2HasControlledEndPaths5D.congr_radius
end Poincare4DModern.Outer
