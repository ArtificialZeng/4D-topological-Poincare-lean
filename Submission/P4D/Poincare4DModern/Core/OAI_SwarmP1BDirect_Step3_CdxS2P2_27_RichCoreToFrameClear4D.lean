import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.OAI_SwarmP1BDirect_Step3_CdxS2P2_23_PatchDualRoom4D

set_option maxSynthPendingDepth 3


set_option autoImplicit false
set_option linter.unusedVariables true

noncomputable section
noncomputable section
namespace Poincare4DModern.Core
open Set Function Filter Topology Metric
open OAI OAI.DifferentialTopology OAI.DifferentialTopology.Handles
open Poincare4DModern.DiffTop
open scoped Topology ContDiff Manifold BigOperators Real

variable {ε : ControlRadius} {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {δ_geom : ControlRadius} {K : Set M} {ι : Type}
  {P : TwoScaleGenuineSmoothCInfDETInput r δ_geom K ι}
  {OG : TwoScaleProp16_1Output P (p1bDeltaOut ε) (p1bEtaFill ε)}
  {D : P1BDirectPreparedData ε P OG} {H5 : P1BDirectHeight5GropeFamily D}
  {C1 : P1BDirectOneStoreyCappedTowerV2 D H5}
  {S0 : P1BStep3Stage0Data C1} {P0 : P1BStep3Prop181Step0Data C1 S0}

set_option maxHeartbeats 1000000 in
/-- A locally finite family of inner caps whose core hits lie in the
interiors of the rich patches can be thinned so every full-frame base
hit lies in a strict inner patch. The radius is uniform over all caps
at each patch, with the exterior-dual center in the same inner disc. -/
theorem cdxS2P2_rich_core_to_frame_clear
    (P1 : P1BStep3P181S3_Step1Piece1RichData C1 S0 P0)
    (hCol : P1BStep3CollarAndLShrunk C1)
    {A : Type} (b : A → FramedDiskBoundary M OG.obstacleWExt)
    (I : ∀ a, SmoothCap4D (b a))
    (hInj : ∀ a, Injective (I a).disc.framing)
    (hLf : LocallyFinite fun a => range (I a).disc.framing)
    (hCore : ∀ a, range (I a).disc.core ∩ (⋃ k, (P1.T6₁ k).baseCarrier) ⊆
      ⋃ h : P181S3PlusHdl P1.T6₁ P1.dec₁, range (P1.F_patch h).core)
    (hInterior : ∀ (h : P181S3PlusHdl P1.T6₁ P1.dec₁) (u : ClosedD2),
      (P1.F_patch h).core u ∈ ⋃ a, range (I a).disc.core → ‖u.1‖ < 1) :
    ∃ (d : P181S3PlusHdl P1.T6₁ P1.dec₁ → ℝ)
      (ρ : A → ℝ) (b' : A → FramedDiskBoundary M OG.obstacleWExt)
      (I' : ∀ a, SmoothCap4D (b' a)),
      (∀ h, 0 < d h ∧ d h < 1 ∧ ‖P1.u₀ h‖ < d h) ∧
      (∀ a, 0 < ρ a ∧ ρ a ≤ 1) ∧
      (∀ a z, (I' a).disc.extMap z = (I a).disc.extMap
        (euc2ProdToEuc4 ((euc4ToEuc2Prod z).1,ρ a • (euc4ToEuc2Prod z).2))) ∧
      (∀ a u, (I' a).disc.core u = (I a).disc.core u) ∧
      (∀ a, discCoreMap4D (I' a).disc = discCoreMap4D (I a).disc) ∧
      (∀ a, range (I' a).disc.framing ⊆ range (I a).disc.framing) ∧
      (∀ a, Injective (I' a).disc.framing) ∧
      (∀ a, range (I' a).disc.framing ∩ (⋃ k, (P1.T6₁ k).baseCarrier) ⊆
        ⋃ h, (P1.F_patch h).core '' {u : ClosedD2 | ‖u.1‖ < d h}) := by
  classical
  let H := P181S3PlusHdl P1.T6₁ P1.dec₁
  let B := ⋃ k, (P1.T6₁ k).baseCarrier
  let J := ⋃ a, range (I a).disc.core
  have hJcl : IsClosed J :=
    (hLf.subset fun a => (I a).disc.range_core_subset).isClosed_iUnion
      (fun a => (isCompact_range (I a).disc.core.continuous).isClosed)
  have hRad (h : H) : ∃ d : ℝ, 0 < d ∧ d < 1 ∧ ‖P1.u₀ h‖ < d ∧
      ∀ u : ClosedD2, (P1.F_patch h).core u ∈ J → ‖u.1‖ < d := by
    let L : Set ClosedD2 := (P1.F_patch h).core ⁻¹' J
    have hLc : IsCompact L := (hJcl.preimage (P1.F_patch h).core.continuous).isCompact
    have hu₀ : ‖P1.u₀ h‖ < 1 := mem_ball_zero_iff.mp (P1.hu₀_open h)
    by_cases hne : L.Nonempty
    · obtain ⟨u,hu,hm⟩ := hLc.exists_isMaxOn hne continuous_subtype_val.norm.continuousOn
      have hu1 := hInterior h u hu
      let d := (max ‖u.1‖ ‖P1.u₀ h‖ + 1) / 2
      have hmax : max ‖u.1‖ ‖P1.u₀ h‖ < 1 := max_lt hu1 hu₀
      have hnn : 0 ≤ max ‖u.1‖ ‖P1.u₀ h‖ := (norm_nonneg _).trans (le_max_left _ _)
      refine ⟨d,by dsimp [d]; linarith,by dsimp [d]; linarith,?_,?_⟩
      · exact (le_max_right ‖u.1‖ ‖P1.u₀ h‖).trans_lt (by dsimp [d]; linarith)
      · intro v hv
        exact (hm hv).trans_lt ((le_max_left ‖u.1‖ ‖P1.u₀ h‖).trans_lt (by dsimp [d]; linarith))
    · let d := (‖P1.u₀ h‖ + 1) / 2
      exact ⟨d,by dsimp [d]; linarith [norm_nonneg (P1.u₀ h)],by dsimp [d]; linarith,
        by dsimp [d]; linarith,fun u hu => (hne ⟨u,hu⟩).elim⟩
  choose d hd0 hd1 hdU hdHit using hRad
  choose U hUo hUcore hUB hUD using (cdxS2P2_rich_patch_base_room P1 hCol)
  let Z (h : H) := (P1.F_patch h).core '' {u : ClosedD2 | d h ≤ ‖u.1‖}
  have hZc (h : H) : IsClosed (Z h) :=
    (((isClosed_le continuous_const continuous_subtype_val.norm).isCompact).image
      (P1.F_patch h).core.continuous).isClosed
  let V (h : H) := U h \ Z h
  have hVo (h : H) : IsOpen (V h) := (hUo h).sdiff (hZc h)
  have hVB (h : H) : V h ∩ B ⊆ (P1.F_patch h).core '' {u : ClosedD2 | ‖u.1‖ < d h} := by
    intro x ⟨hx,hB⟩
    obtain ⟨u,hu,he⟩ := hUB h ⟨hx.1,hB⟩
    exact ⟨u,show ‖u.1‖ < d h from lt_of_not_ge (fun hn => hx.2 ⟨u,hn,he⟩),he⟩
  have hBcl : IsClosed B :=
    (p1bStep3_mixedRad_locallyFinite P1.T6₁ (m_eps := 0) (m_del := 1) (by omega) (by omega) _
      (fun k _ hx => p1bStep3_mixedChain_of_mem_baseCarrier (P1.T6₁ k) hx)).isClosed_iUnion
      (fun k => (P1.T6₁ k).isCompact_baseCarrier.isClosed)
  let O := Bᶜ ∪ ⋃ h, V h
  have hOo : IsOpen O := hBcl.isOpen_compl.union (isOpen_iUnion hVo)
  have hJO : J ⊆ O := by
    intro x hx
    by_cases hB : x ∈ B
    · obtain ⟨a,ha⟩ := mem_iUnion.mp hx
      obtain ⟨h,hh⟩ := mem_iUnion.mp (hCore a ⟨ha,hB⟩)
      obtain ⟨u,rfl⟩ := hh
      refine Or.inr (mem_iUnion.mpr ⟨h,⟨hUcore h ⟨u,mem_ball_zero_iff.mpr (hInterior h u hx),rfl⟩,?_⟩⟩)
      rintro ⟨v,hv,he⟩
      have he' : v = u := congrArg Prod.fst (P1.hF_inj h he)
      exact (not_le_of_gt (hdHit h u hx)) (he' ▸ hv)
    · exact Or.inl hB
  have hTh (a : A) := cdxS2P2_shrink_cap_full_and_boundary (I a) hOo isOpen_univ
    ((subset_iUnion (fun a => range (I a).disc.core) a).trans hJO) (subset_univ _)
  choose ρ b' I' hρ0 hρ1 hExt hCore' hSub hO' hBdy' using hTh
  refine ⟨d,ρ,b',I',fun h => ⟨hd0 h,hd1 h,hdU h⟩,fun a => ⟨hρ0 a,hρ1 a⟩,
    hExt,hCore',?_,hSub,?_,?_⟩
  · intro a
    funext u
    unfold discCoreMap4D
    rw [hExt]
    simp
  · intro a p q he
    let sh (p : StandardHandle) : StandardHandle :=
      (p.1,⟨ρ a • p.2.1,mem_closedBall_zero_iff.mpr (by
        rw [norm_smul,Real.norm_of_nonneg (hρ0 a).le]
        calc
          ρ a * ‖p.2.1‖ ≤ ρ a * 1 := mul_le_mul_of_nonneg_left (mem_closedBall_zero_iff.mp p.2.2) (hρ0 a).le
          _ ≤ 1 := by simpa using hρ1 a)⟩)
    have hfr (p : StandardHandle) : (I' a).disc.framing p = (I a).disc.framing (sh p) := by
      rw [← (I' a).disc.extMap_eq,hExt,← (I a).disc.extMap_eq]
      simp [sh,handleToEuc4]
    rw [hfr,hfr] at he
    have he' := hInj a he
    have hp : (sh p).1 = (sh q).1 := congrArg Prod.fst he'
    exact Prod.ext hp
      (Subtype.ext (smul_right_injective Euc2 (hρ0 a).ne' (congrArg (fun z : StandardHandle => z.2.1) he')))
  · intro a x ⟨hx,hB⟩
    rcases hO' a hx with hn | hv
    · exact (hn hB).elim
    · obtain ⟨h,hh⟩ := mem_iUnion.mp hv
      exact mem_iUnion.mpr ⟨h,hVB h ⟨hh,hB⟩⟩

end Poincare4DModern.Core
#print axioms Poincare4DModern.Core.cdxS2P2_rich_core_to_frame_clear
