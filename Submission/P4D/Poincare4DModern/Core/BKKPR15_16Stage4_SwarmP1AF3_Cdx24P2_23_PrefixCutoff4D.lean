import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Cdx24P2_22_PrefixNeckSweep4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Sub24_06A_NarrowShellAndAudit4D

set_option maxSynthPendingDepth 3


set_option autoImplicit false

noncomputable section
noncomputable section
namespace Poincare4DModern.Core
open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical

/-- A cutoff exists at positive distance from both compact contact spectra.
The empty-spectrum branch requires no rearrangement of a filling. -/
theorem cdx24P2_compact_prefix_cutoff {A B : Set ℝ} {cap : ℝ}
    (hA : IsCompact A) (hB : IsCompact B)
    (hCap : ∀ a ∈ A, a < cap) (hOrder : ∀ a ∈ A, ∀ b ∈ B, a < b)
    (hBn : ∀ b ∈ B, 0 ≤ b) (hcap0 : 0 < cap) :
    ∃ β : ℝ, β ≤ cap ∧ (∀ a ∈ A, a < β) ∧ (∀ b ∈ B, β < b) := by
  by_cases hAn : A.Nonempty
  · obtain ⟨a, ha, hmax⟩ := hA.exists_isMaxOn hAn continuous_id.continuousOn
    by_cases hBn' : B.Nonempty
    · obtain ⟨b, hb, hmin⟩ := hB.exists_isMinOn hBn' continuous_id.continuousOn
      let β := (a + min b cap) / 2
      have hlt : a < min b cap := lt_min (hOrder a ha b hb) (hCap a ha)
      refine ⟨β, ?_, ?_, ?_⟩
      · dsimp [β]; linarith [min_le_right b cap]
      · intro x hx
        have hxle : x ≤ a := hmax hx
        dsimp [β]; linarith
      · intro x hx
        have hxge : b ≤ x := hmin hx
        dsimp [β]; linarith [min_le_left b cap]
    · refine ⟨(a + cap) / 2, by linarith [hCap a ha], ?_, ?_⟩
      · intro x hx
        have hxle : x ≤ a := hmax hx
        linarith [hCap a ha]
      · intro x hx
        exact (hBn' ⟨x,hx⟩).elim
  · refine ⟨-1, by linarith, ?_, ?_⟩
    · intro a ha
      exact (hAn ⟨a,ha⟩).elim
    · intro b hb
      linarith [hBn b hb]

section
variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ,Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type} {η : ControlRadius}
  {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
  {Qv : P1APreparedStage3Output_v5 η P} {hLift : SwarmCliffordModelLiftEq_v5 Qv}

def cdx24P2AngularEnergy (q : BoundaryS1 × BoundaryS1) : ℝ :=
  ‖q.1.1 - torusBaseE0‖ ^ 2 + ‖q.2.1 - torusBaseE0‖ ^ 2

def cdx24P2ContactSpectrum (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift)
    (l : Qv.Q.S.κ) (j : Fin (S1.C l).g) (X : Set M) : Set ℝ :=
  {a | ∃ (q : BoundaryS1 × BoundaryS1) (v : ClosedD2),
    q ∈ torusPunctured2D ∧ (S1.t l).torusMap j (torusThickMap q.1.1 q.2.1 v.1) ∈ X ∧
    a = cdx24P2AngularEnergy q}

theorem cdx24P2_contactSpectrum_compact (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift)
    (l : Qv.Q.S.κ) (j : Fin (S1.C l).g) {X : Set M} (hX : IsClosed X) :
    IsCompact (cdx24P2ContactSpectrum S1 l j X) := by
  have : CompactSpace BoundaryS1 := isCompact_iff_compactSpace.mp (isCompact_sphere (0 : Euc 2) 1)
  let D := torusPunctured2D ×ˢ Metric.closedBall (0 : Euc 2) 1
  let F : (BoundaryS1 × BoundaryS1) × Euc 2 → Euc4 :=
    fun p => torusThickMap p.1.1.1 p.1.2.1 p.2
  let G := (S1.t l).torusMap j
  have hDc : IsCompact D := v0_isCompact_torusPunctured2D.prod (isCompact_closedBall _ _)
  have hF : Continuous F := s32c_torusThickMap_continuous.comp
    ((((continuous_subtype_val.comp continuous_fst).prodMk
        (continuous_subtype_val.comp continuous_snd)).comp continuous_fst).prodMk continuous_snd)
  have hFdom : F '' D ⊆ modelPuncturedTorus4D := by
    rintro _ ⟨⟨q,v⟩,⟨hq,hv⟩,rfl⟩
    exact ⟨(q,⟨v,hv⟩),⟨hq,Set.mem_univ _⟩,rfl⟩
  have hGF : ContinuousOn (G ∘ F) D :=
    (((S1.t l).htor_cd j).continuousOn.mono (hFdom.trans ((S1.t l).htor_dom j))).comp
      hF.continuousOn (Set.mapsTo_image _ _)
  have hQ : Continuous cdx24P2AngularEnergy :=
    (((continuous_subtype_val.comp continuous_fst).sub continuous_const).norm.pow 2).add
      (((continuous_subtype_val.comp continuous_snd).sub continuous_const).norm.pow 2)
  have hEq : cdx24P2ContactSpectrum S1 l j X =
      (cdx24P2AngularEnergy ∘ Prod.fst) '' (D ∩ (G ∘ F) ⁻¹' X) := by
    ext a
    constructor
    · rintro ⟨q,v,hq,hX',rfl⟩
      exact ⟨(q,v.1),⟨⟨hq,v.2⟩,hX'⟩,rfl⟩
    · rintro ⟨⟨q,v⟩,⟨⟨hq,hv⟩,hX'⟩,rfl⟩
      exact ⟨q,⟨v,hv⟩,hq,hX',rfl⟩
  rw [hEq]
  exact (hDc.of_isClosed_subset (hGF.preimage_isClosed_of_isClosed hDc.isClosed hX)
    Set.inter_subset_left).image (hQ.comp continuous_fst)

/-- All contacts outside the narrow shell are in the strict neck, with
no assumption that the strict neck itself avoids the narrow shell. -/
theorem cdx24P2_narrowShell_parContact_neck516
    (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift) {Z_extra X : Set M}
    (hKind : SwarmV5.SwarmOblig2BStage1KindClear S1)
    (hSplit : V0Stage1NeckSplit516 Z_extra S1)
    (hX : Disjoint X (sub24NarrowClosedShellUnion Qv))
    (l : Qv.Q.S.κ) (j : Fin (S1.C l).g) (hp : S1.isParTorus l j)
    {z : Euc4} (hz : z ∈ modelPuncturedTorus4D)
    (hit : (S1.t l).torusMap j z ∈ X) :
    z ∈ cdx24Neck516Domain := by
  refine ⟨hz, ?_⟩
  have hS := hSplit l j
  have hK := hKind l j
  cases hk : S1.kind l j with
  | localFill => simp [SwarmV5.SwarmTorusStage1NeckHandoff.isParTorus, hk] at hp
  | parallelTorus m sgn α ρ hα hρ0 hρ hA hB =>
    rw [hk] at hS hK
    obtain ⟨Kn, _, _, hc⟩ := hS
    by_contra hnot
    exact Set.disjoint_left.mp hX hit
      (sub24_lifted_parTorus_subset_narrowClosedShellUnion Qv hLift m sgn
        hK.1 hK.2.1 hρ0 hK.2.2.1 ((hc z hz).2 hnot))

/-- The two-guard monotonicity criterion. If an inner guard contact forces
all later angular fibres into the outer guard, any closed filling missing
the outer guard has an actual safe prefix for the inner guard.
This does not require separation of the entire strict neck. -/
theorem cdx24P2_narrowShell_prefix_cutoff
    (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift) {Z_extra X G_inner : Set M}
    (hKind : SwarmV5.SwarmOblig2BStage1KindClear S1)
    (hSplit : V0Stage1NeckSplit516 Z_extra S1)
    (hXc : IsClosed X) (hGc : IsClosed G_inner)
    (hX : Disjoint X (sub24NarrowClosedShellUnion Qv))
    (l : Qv.Q.S.κ) (j : Fin (S1.C l).g) (hp : S1.isParTorus l j)
    (hMono : ∀ (a b : BoundaryS1 × BoundaryS1) (v w : ClosedD2),
      a ∈ torusPunctured2D → b ∈ torusPunctured2D →
      (S1.t l).torusMap j (torusThickMap a.1.1 a.2.1 v.1) ∈ G_inner →
      cdx24P2AngularEnergy a ≤ cdx24P2AngularEnergy b →
      (S1.t l).torusMap j (torusThickMap b.1.1 b.2.1 w.1) ∈ sub24NarrowClosedShellUnion Qv) :
    ∃ β : ℝ, β ≤ (5 / 16 : ℝ) ^ 2 ∧
      (∀ (θ φ : BoundaryS1) (v : ClosedD2), (θ,φ) ∈ torusPunctured2D →
        ‖θ.1 - torusBaseE0‖ ^ 2 + ‖φ.1 - torusBaseE0‖ ^ 2 ≤ β →
        (S1.t l).torusMap j (torusThickMap θ.1 φ.1 v.1) ∉ G_inner) ∧
      (∀ (θ φ : BoundaryS1) (v : ClosedD2), (θ,φ) ∈ torusPunctured2D →
        (S1.t l).torusMap j (torusThickMap θ.1 φ.1 v.1) ∈ X →
        ‖θ.1 - torusBaseE0‖ ^ 2 + ‖φ.1 - torusBaseE0‖ ^ 2 < β) := by
  let A := cdx24P2ContactSpectrum S1 l j X
  let B := cdx24P2ContactSpectrum S1 l j G_inner
  have hcap : ∀ a ∈ A, a < (5 / 16 : ℝ) ^ 2 := by
    rintro _ ⟨q,v,hq,hx,rfl⟩
    have hn := cdx24P2_narrowShell_parContact_neck516 S1 hKind hSplit hX l j hp
      ⟨(q,v),⟨hq,Set.mem_univ _⟩,rfl⟩ hx
    exact ((cdx24P2_neck516_iff_angular q.1 q.2 v).1 hn).2
  have hord : ∀ a ∈ A, ∀ b ∈ B, a < b := by
    rintro _ ⟨qa,va,hqa,hxa,rfl⟩ _ ⟨qb,vb,hqb,hxb,rfl⟩
    exact lt_of_not_ge fun h =>
      Set.disjoint_left.mp hX hxa (hMono qb qa vb va hqb hqa hxb h)
  have hBpos : ∀ b ∈ B, 0 ≤ b := by
    rintro _ ⟨q,v,hq,hx,rfl⟩
    unfold cdx24P2AngularEnergy
    positivity
  obtain ⟨β,hβ,hA,hB⟩ := cdx24P2_compact_prefix_cutoff
    (cdx24P2_contactSpectrum_compact S1 l j hXc)
    (cdx24P2_contactSpectrum_compact S1 l j hGc) hcap hord hBpos (by norm_num)
  refine ⟨β,hβ,?_,?_⟩
  · intro θ φ v hpq hle hg
    exact (not_lt_of_ge hle) (hB _ ⟨(θ,φ),v,hpq,hg,rfl⟩)
  · intro θ φ v hpq hx
    exact hA _ ⟨(θ,φ),v,hpq,hx,rfl⟩

end
#print axioms cdx24P2_compact_prefix_cutoff
#print axioms cdx24P2_contactSpectrum_compact
#print axioms cdx24P2_narrowShell_parContact_neck516
#print axioms cdx24P2_narrowShell_prefix_cutoff
end Poincare4DModern.Core
