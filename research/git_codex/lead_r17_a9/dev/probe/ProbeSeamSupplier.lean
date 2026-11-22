import Nov18SmoothStageClosed
import SBA5R4Assembly
import SmoothStageReduction
import SSRimRounding

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option synthInstance.maxSize 4096
open Set Metric Topology
open scoped Manifold ContDiff

namespace Poincare4D.A9Y
open FiniteBranchingPlumbingTower (LevelTree Vertex PortIndex)
open GlobalSelfPlumbing (Ambient normalRadius portRadius)
open PlacementContractR3 (Stage blockIn SmoothStage)
open DifferentialGeometry.Topology (loopCircle)
open SmoothStageLead (SeamIndex childCoord smoothStageOf atlasChart atlas_cover atlas_compat AmbientPatch)
open ThreeStageSmoothAtlas (parentCoord collarReal jSide jTau jDisk jPolar cReg cdisk)
open ParentCollarLead (regDepth collarRealR toCollar jLocalR jLocalR2 jWeightR jPolarR2 ParentCollarR2)

abbrev FourSpace := Ambient

def crossingDomain (δ ε τ : ℝ) : Set FourSpace :=
  {q : FourSpace | |q.1.im| < ε ∧ ‖q.2‖ < δ ∧ |q.1.re - τ| < 1 / 4}

/-- Seam-chart read certificate for a smooth stage `S : SmoothStage T m`.
Applies to every seam `s : SeamIndex T m` (both kink signs, all depths and ports). -/
def SeamRead {T : LevelTree} {m : ℕ} (S : SmoothStage T m) : Prop :=
  letI := S.charts
  ∀ s : SeamIndex T m,
    ∃ (ε η₀ : ℝ) (Γ : FourSpace → Stage T m),
      0 < ε ∧ ε < s.delta ∧ 0 < η₀ ∧ η₀ ≤ 1 / 32 ∧
      (∀ q : FourSpace, |q.1.im| < ε → ‖q.2‖ < s.delta → Γ (q.1 + 1, q.2) = Γ q) ∧
      (∀ τ : ℝ, ∃ φ : PartialDiffeomorph 𝓘(ℝ, FourSpace) (𝓡∂ 4) FourSpace (Stage T m) ∞,
        φ.source = crossingDomain s.delta ε τ ∧ ∀ q ∈ φ.source, φ q = Γ q) ∧
      (∀ q : FourSpace, |q.1.im| < ε → ‖q.2‖ < s.delta → q.1.im = 0 →
        ∃ a : FiniteKinkPorts.OuterTorus s.count,
          a.1 = (FiniteOuterCoordinates.circleCoordinate s.count).symm (q.1.re : loopCircle) ∧
          (a.2 : ℂ) = (normalRadius / s.delta) • q.2 ∧ Γ q = s.childMark a) ∧
      (∀ q : FourSpace, |q.1.im| < ε → ‖q.2‖ < s.delta → 0 < q.1.im →
        ∃ o : FiniteKinkPorts.Outside s.count,
          ((o.1 : ℂ), (o.2 : ℂ)) = childCoord s.count s.twist s.delta q ∧
          Γ q = blockIn T m (s.d + 1) s.hd s.w (FiniteKinkPlumbing.outsideInclusion (T.sign (s.d + 1) s.w) o)) ∧
      (∀ q : FourSpace, |q.1.im| < ε → ‖q.2‖ < s.delta → q.1.im < 0 → 1 / 2 ≤ q.1.re → q.1.re ≤ 1 →
        ∃ o : FiniteKinkPorts.Outside (T.kinkCount s.d s.parent),
          ((o.1 : ℂ), (o.2 : ℂ)) = parentCoord (T.sign s.d s.parent) s.port q ∧
          Γ q = blockIn T m s.d (le_of_lt s.hd) s.parent
            (FiniteKinkPlumbing.outsideInclusion (T.sign s.d s.parent) o)) ∧
      (∀ q : FourSpace, |q.1.im| < ε → ‖q.2‖ < s.delta → q.1.im < 0 → η₀ ≤ q.1.re → q.1.re ≤ 1 / 2 - η₀ →
        ∃ h : collarReal (T.sign s.d s.parent s.port) ((q.1.re, q.2), -q.1.im) ∈
            KinkyPlumbing.closedCrossSet normalRadius portRadius,
          Γ q = blockIn T m s.d (le_of_lt s.hd) s.parent
            (FiniteKinkPlumbing.localInclusion (T.sign s.d s.parent) s.port
              ((KinkyPlumbing.closedPlumbingHomeomorph (T.sign s.d s.parent s.port)
                (by norm_num : normalRadius ≤ portRadius)).symm ⟨_, h⟩))) ∧
      (∀ (j : Bool) (q : FourSpace), |q.1.im| < ε → ‖q.2‖ < s.delta → q.1.im < 0 →
        0 ≤ jSide j * (q.1.re - jTau j) → jSide j * (q.1.re - jTau j) < η₀ →
        ∃ h : jDisk (T.sign s.d s.parent s.port) (FiniteKinkPorts.center (s.port, j))
            (jPolar (T.sign s.d s.parent s.port) j q) ∈
            cReg ((s.port, j) : FiniteKinkPorts.Label (T.kinkCount s.d s.parent)),
          Γ q = blockIn T m s.d (le_of_lt s.hd) s.parent
            (cdisk (T.sign s.d s.parent) (s.port, j) ⟨_, h⟩))

private theorem regDepth_of_lam_zero {lam : ℝ → ℝ} {D : ℝ} {ζ : ℂ}
    (hD : 0 < D) (hlam : lam ‖ζ‖ = 0) : regDepth lam D ζ = D := by
  unfold regDepth
  rw [hlam, zero_pow (by norm_num : 2 ≠ 0), add_zero, Real.sqrt_sq hD.le]

private theorem collarRealR_of_lam_zero (neg : Bool) {lam : ℝ → ℝ} {q : FourSpace}
    (hq : q.1.im < 0) (hlam : lam ‖q.2‖ = 0) :
    collarRealR neg lam (toCollar q) = collarReal neg ((q.1.re, q.2), -q.1.im) := by
  have hD : 0 < -q.1.im := neg_pos.mpr hq
  have hd : regDepth lam (-q.1.im) q.2 = -q.1.im := regDepth_of_lam_zero hD hlam
  unfold collarRealR ParentCollarLead.collarCoordR collarReal toCollar
  dsimp only
  rw [hd]

private theorem jPolarR2_of_lam_zero (neg j : Bool) {lam : ℝ → ℝ} {η₀ : ℝ} {q : FourSpace}
    (hq : q.1.im < 0) (hlam : lam ‖q.2‖ = 0) :
    jPolarR2 neg j lam η₀ q = jPolar neg j q := by
  have hD : 0 < -q.1.im := neg_pos.mpr hq
  have hd : regDepth lam (-q.1.im) q.2 = -q.1.im := regDepth_of_lam_zero hD hlam
  have hloc : jLocalR2 neg j lam η₀ q = ThreeStageSmoothAtlas.jLocal neg j q := by
    unfold jLocalR2 jLocalR ThreeStageSmoothAtlas.jLocal
    dsimp only
    rw [hd, sub_self, mul_zero, sub_zero]
  have hw : jWeightR j lam q = ThreeStageSmoothAtlas.jWeight j q := by
    unfold jWeightR ThreeStageSmoothAtlas.jWeight
    rw [hd, ite_eq_left hD]
  unfold jPolarR2 jPolar
  rw [hloc, hw]

/-- R2 supplier with exact binders of `SmoothStageLead.smoothStageTarget`, proved from the
same `smoothStage_of_A2certified` construction (`Nov18SmoothStageClosed` + `SBA5R4Close3`). -/
theorem smoothStageWithSeamRead (T : LevelTree) (m : ℕ) :
    ∃ S : SmoothStage T m, SeamRead S := by
  let B := SBA5.baseOfA1Certified T m SBase.a1_holds
  have hSeam : ∀ s : SeamIndex T m,
      ∃ (P : SBA5.R2.Parent s) (C : SmoothStageLead.SeamCollar B s),
        C.ε = P.ε ∧ C.Γ = SBA5.R2.glued s (SBA5.R3.concreteHalves s P) := by
    intro s
    obtain ⟨P, _, hP⟩ :=
      ParentCollarLead.pcollA2CertifiedTargetR2_holds_nov18 _ (T.sign s.d s.parent) s.port s.count 1 zero_lt_one
    let H := SBA5.R3.concreteHalves s P
    obtain ⟨Q, hQ⟩ := SBA5.R4.parentCompatibilityTargetR4_holds SBase.a1_holds T m s P hP
    let O := SBA5.R2.collarOpenness_holds s H
    let C := SBA5.assembleCollarR2 B s H Q O hQ
      (SBA5.R3.child_compat_certified_base s P SBase.a1_holds (SBA5.R2.collarEmbedding_of_open s H O))
    exact ⟨P, C, rfl, rfl⟩
  choose P C hCε hCΓ using hSeam
  let R : ∀ s : SeamIndex T m, SmoothStageLead.RoundedSeam B s := fun s => SSRimRounding.roundedSeam (C s)
  let S : SmoothStage T m := smoothStageOf B R
  refine ⟨S, ?_⟩
  let _ := S.charts
  intro s
  have hmodel : ∀ q : FourSpace, |q.1.im| < (P s).ε → ‖q.2‖ < s.delta →
      q ∈ SmoothStageLead.seamModel s.delta (P s).ε := fun q hi hz =>
    ⟨hi, by linarith [(P s).ε_pos], Or.inr hz.le⟩
  have hlam : ∀ q : FourSpace, ‖q.2‖ < s.delta → (P s).lam ‖q.2‖ = 0 := fun q hz =>
    (P s).lam_profile.2.1 ‖q.2‖ hz.le
  refine ⟨(P s).ε, (P s).η₀, (C s).Γ, (P s).ε_pos, (P s).ε_lt, (P s).η₀_pos, (P s).η₀_small,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro q hi hz
    exact (C s).periodic q (hCε s ▸ hmodel q hi hz)
  · intro τ
    let A := SSLeafCrossing.crossingPatch (C s) τ
    let idx : SmoothStageLead.AtlasIndex B R := Sum.inr (Sum.inr ⟨s, Sum.inl τ⟩)
    have hidx : atlasChart B R idx = A.half := rfl
    refine ⟨A.diffeoOf (atlasChart B R) (atlas_cover B R) (atlas_compat B R) idx hidx, ?_, ?_⟩
    · have hs := A.diffeoOf_source (atlasChart B R) (atlas_cover B R) (atlas_compat B R) idx hidx
      change (A.diffeoOf (atlasChart B R) (atlas_cover B R) (atlas_compat B R) idx hidx).toPartialEquiv.source = _
      rw [hs]
      change SSLeafCrossing.crossingSrc (C s) τ = crossingDomain s.delta (P s).ε τ
      simp [SSLeafCrossing.crossingSrc, crossingDomain, hCε s]
    · intro q hq
      have hq' : q ∈ A.src := by
        have hs := A.diffeoOf_source (atlasChart B R) (atlas_cover B R) (atlas_compat B R) idx hidx
        exact hs ▸ hq
      exact A.diffeoOf_apply (atlasChart B R) (atlas_cover B R) (atlas_compat B R) idx hidx q hq'
  · intro q hi hz him
    exact (C s).seam q (hCε s ▸ hmodel q hi hz) him hz.le
  · intro q hi hz him
    exact (C s).child q (hCε s ▸ hmodel q hi hz) him
  · intro q hi hz him hre1 hre2
    have hD : 0 < regDepth (P s).lam (-q.1.im) q.2 := by
      rw [regDepth_of_lam_zero (neg_pos.mpr him) (hlam q hz)]; exact neg_pos.mpr him
    obtain ⟨o, ho, hG⟩ := (P s).outside_formula q ⟨hmodel q hi hz, him.le⟩ hD hre1 hre2
    refine ⟨o, ho, ?_⟩
    rw [hCΓ s, SBA5.R2.glued_parent_eq s (SBA5.R3.concreteHalves s (P s)) him.le]
    exact congrArg (blockIn T m s.d (le_of_lt s.hd) s.parent) hG
  · intro q hi hz him hre1 hre2
    have hD : 0 < regDepth (P s).lam (-q.1.im) q.2 := by
      rw [regDepth_of_lam_zero (neg_pos.mpr him) (hlam q hz)]; exact neg_pos.mpr him
    obtain ⟨h, hG⟩ := (P s).local_formula q ⟨hmodel q hi hz, him.le⟩ hD hre1 hre2
    have hcr := collarRealR_of_lam_zero (T.sign s.d s.parent s.port) him (hlam q hz)
    refine ⟨hcr ▸ h, ?_⟩
    rw [hCΓ s, SBA5.R2.glued_parent_eq s (SBA5.R3.concreteHalves s (P s)) him.le]
    change blockIn T m s.d (le_of_lt s.hd) s.parent ((P s).G q) = _
    rw [hG]
    congr 3
    exact Subtype.ext hcr
  · intro j q hi hz him hs1 hs2
    have hD : 0 < regDepth (P s).lam (-q.1.im) q.2 := by
      rw [regDepth_of_lam_zero (neg_pos.mpr him) (hlam q hz)]; exact neg_pos.mpr him
    obtain ⟨h, hG⟩ := (P s).cone_formula j q ⟨hmodel q hi hz, him.le⟩ hD hs1 hs2
    have hjp := jPolarR2_of_lam_zero (T.sign s.d s.parent s.port) j (η₀ := (P s).η₀) him (hlam q hz)
    refine ⟨hjp ▸ h, ?_⟩
    rw [hCΓ s, SBA5.R2.glued_parent_eq s (SBA5.R3.concreteHalves s (P s)) him.le]
    change blockIn T m s.d (le_of_lt s.hd) s.parent ((P s).G q) = _
    rw [hG]
    congr 2
    exact Subtype.ext (congrArg (jDisk (T.sign s.d s.parent s.port) (FiniteKinkPorts.center (s.port, j))) hjp)

#print axioms smoothStageWithSeamRead

end Poincare4D.A9Y
