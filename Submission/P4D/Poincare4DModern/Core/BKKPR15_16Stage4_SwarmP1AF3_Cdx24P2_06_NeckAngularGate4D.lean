import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Cdx24P2_05_LocalizedPushDown4D

set_option maxSynthPendingDepth 3


set_option autoImplicit false

noncomputable section
noncomputable section
namespace Poincare4DModern.Core
open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical

/-- Angular rather than inverse-chart formulation of the strict neck. -/
theorem cdx24P2_neck516_iff_angular (θ φ : BoundaryS1) (v : ClosedD2) :
    torusThickMap θ.1 φ.1 v.1 ∈ cdx24Neck516Domain ↔
      (θ, φ) ∈ torusPunctured2D ∧
      ‖θ.1 - torusBaseE0‖ ^ 2 + ‖φ.1 - torusBaseE0‖ ^ 2 < (5 / 16 : ℝ) ^ 2 := by
  have hv : ‖v.1‖ ≤ 1 := mem_closedBall_zero_iff.mp v.2
  obtain ⟨hθ, hφ, hv', hdom⟩ := torusThickInv_leftInverse_open
    (mem_sphere_zero_iff_norm.mp θ.2) (mem_sphere_zero_iff_norm.mp φ.2)
    (((Real.norm_eq_abs _ ▸ PiLp.norm_apply_le v.1 0).trans hv).trans_lt (by norm_num))
    (((Real.norm_eq_abs _ ▸ PiLp.norm_apply_le v.1 1).trans hv).trans_lt (by norm_num))
  constructor
  · intro hn
    have hsq := torusChordInv_fst_norm_sq hn.2.1
    rw [hθ,hφ] at hsq
    have hq : (1 / 4 : ℝ) ≤ ‖(euc4ToEuc2Prod (torusChordInv (torusThickMap θ.1 φ.1 v.1))).1‖ := by
      obtain ⟨⟨⟨θ',φ'⟩,v'⟩,⟨hP,_⟩,he⟩ := hn.1
      obtain ⟨ht',hp',_,_⟩ := torusThickInv_leftInverse_open
        (mem_sphere_zero_iff_norm.mp θ'.2) (mem_sphere_zero_iff_norm.mp φ'.2)
        (((Real.norm_eq_abs _ ▸ PiLp.norm_apply_le v'.1 0).trans (mem_closedBall_zero_iff.mp v'.2)).trans_lt (by norm_num))
        (((Real.norm_eq_abs _ ▸ PiLp.norm_apply_le v'.1 1).trans (mem_closedBall_zero_iff.mp v'.2)).trans_lt (by norm_num))
      have he' : torusThickMap θ'.1 φ'.1 v'.1 = torusThickMap θ.1 φ.1 v.1 := he
      rw [he',hθ] at ht'
      rw [he',hφ] at hp'
      change (1 / 16 : ℝ) ≤ ‖θ'.1 - torusBaseE0‖ ^ 2 + ‖φ'.1 - torusBaseE0‖ ^ 2 at hP
      rw [← ht', ← hp'] at hP
      nlinarith [hsq, norm_nonneg (euc4ToEuc2Prod (torusChordInv (torusThickMap θ.1 φ.1 v.1))).1]
    refine ⟨?_, ?_⟩
    · change (1 / 16 : ℝ) ≤ _
      nlinarith [hsq,hq]
    · nlinarith [hsq,hn.2.2,norm_nonneg (euc4ToEuc2Prod (torusChordInv (torusThickMap θ.1 φ.1 v.1))).1]
  · intro ⟨hp,hQ⟩
    have hc : torusThickMap θ.1 φ.1 v.1 ∈ torusChordOpenDom :=
      mem_torusChordOpenDom_of_dist_sq_lt_one hdom (by rw [hθ,hφ]; linarith)
    have hsq := torusChordInv_fst_norm_sq hc
    rw [hθ,hφ] at hsq
    refine ⟨⟨((θ,φ),v),⟨hp,Set.mem_univ _⟩,rfl⟩,hc,?_⟩
    by_contra h
    push Not at h
    nlinarith [hsq]

/-- Every angular point in the strict neck has chord parameters of the
same radius, with the exact original angles. -/
theorem cdx24P2_angular_to_strictChord (θ φ : BoundaryS1)
    (hp : (θ, φ) ∈ torusPunctured2D)
    (hhi : ‖θ.1 - torusBaseE0‖ ^ 2 + ‖φ.1 - torusBaseE0‖ ^ 2 < (5 / 16 : ℝ) ^ 2) :
    ∃ q : Euc 2, 1 / 4 ≤ ‖q‖ ∧ ‖q‖ < 5 / 16 ∧
      chordS1 (q 0) = θ.1 ∧ chordS1 (q 1) = φ.1 := by
  let z := torusThickMap θ.1 φ.1 0
  let q := (euc4ToEuc2Prod (torusChordInv z)).1
  have hN := (cdx24P2_neck516_iff_angular θ φ ⟨0,mem_closedBall_self zero_le_one⟩).2 ⟨hp,hhi⟩
  obtain ⟨hθ,hφ,_,_⟩ := torusThickInv_leftInverse_open
    (mem_sphere_zero_iff_norm.mp θ.2) (mem_sphere_zero_iff_norm.mp φ.2)
    (by simp : |(0 : Euc 2) 0| < 2) (by simp : |(0 : Euc 2) 1| < 2)
  have hc : z ∈ torusChordOpenDom := hN.2.1
  have hsq := torusChordInv_fst_norm_sq hc
  change ‖q‖ ^ 2 = _ at hsq
  rw [show torusThickInvTheta z = θ.1 from hθ, show torusThickInvPhi z = φ.1 from hφ] at hsq
  have hqeq : q = WithLp.toLp 2 ![chordInv θ.1, chordInv φ.1] := by
    dsimp [q, torusChordInv]
    rw [euc4ToEuc2Prod_euc2ProdToEuc4,hθ,hφ]
  refine ⟨q,?_,hN.2.2,?_,?_⟩
  · change (1 / 16 : ℝ) ≤ _ at hp
    by_contra h
    push Not at h
    nlinarith [hsq,norm_nonneg q]
  · rw [hqeq]
    exact chordS1_chordInv (mem_sphere_zero_iff_norm.mp θ.2) (by
      have hh := hc.2.1
      change -1 < torusThickInvTheta z 0 at hh
      rw [hθ] at hh
      exact hh)
  · rw [hqeq]
    exact chordS1_chordInv (mem_sphere_zero_iff_norm.mp φ.2) (by
      have hh := hc.2.2
      change -1 < torusThickInvPhi z 0 at hh
      rw [hφ] at hh
      exact hh)

section
variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type} {η : ControlRadius}
  {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
  {Qv : P1APreparedStage3Output_v5 η P} {hLift : SwarmCliffordModelLiftEq_v5 Qv}

/-- A closed set whose actual parallel-torus contacts lie only in the strict
neck and avoid the retained base has simultaneous positive margins from
both ends of the neck. This margin is selected after the actual fill. -/
theorem cdx24P2_neck_contact_margins
    (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift)
    (l : Qv.Q.S.κ) (j : Fin (S1.C l).g)
    {X : Set M} (hXc : IsClosed X)
    (hRet : Disjoint X (S1.B.swarmRetainedBase S1.ρ l))
    (hNeck : ∀ z ∈ modelPuncturedTorus4D,
      (S1.t l).torusMap j z ∈ X → z ∈ cdx24Neck516Domain) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ (θ φ : BoundaryS1) (v : ClosedD2),
      (θ,φ) ∈ torusPunctured2D →
      (S1.t l).torusMap j (torusThickMap θ.1 φ.1 v.1) ∈ X →
      1 / 16 + 2 * δ < ‖θ.1 - torusBaseE0‖ ^ 2 + ‖φ.1 - torusBaseE0‖ ^ 2 ∧
      ‖θ.1 - torusBaseE0‖ ^ 2 + ‖φ.1 - torusBaseE0‖ ^ 2 < (5 / 16 : ℝ) ^ 2 - 2 * δ := by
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
  let A := Prod.fst '' (D ∩ (G ∘ F) ⁻¹' X)
  have hAc : IsCompact A :=
    (hDc.of_isClosed_subset (hGF.preimage_isClosed_of_isClosed hDc.isClosed hXc) Set.inter_subset_left).image continuous_fst
  let Q : BoundaryS1 × BoundaryS1 → ℝ :=
    fun q => ‖q.1.1 - torusBaseE0‖ ^ 2 + ‖q.2.1 - torusBaseE0‖ ^ 2
  have hQ : Continuous Q :=
    (((continuous_subtype_val.comp continuous_fst).sub continuous_const).norm.pow 2).add
      (((continuous_subtype_val.comp continuous_snd).sub continuous_const).norm.pow 2)
  let m : BoundaryS1 × BoundaryS1 → ℝ := fun q => min (Q q - 1 / 16) ((5 / 16 : ℝ) ^ 2 - Q q)
  have hm : Continuous m := (hQ.sub continuous_const).min (continuous_const.sub hQ)
  have hmpos : ∀ q ∈ A, 0 < m q := by
    rintro _ ⟨⟨q,v⟩,⟨⟨hp,hv⟩,hX⟩,rfl⟩
    have hN := hNeck (F (q,v)) (hFdom ⟨(q,v),⟨hp,hv⟩,rfl⟩) hX
    have hU := ((cdx24P2_neck516_iff_angular q.1 q.2 ⟨v,hv⟩).1 hN).2
    have hlow : (1 / 16 : ℝ) < Q q := lt_of_le_of_ne hp fun he =>
      Set.disjoint_left.mp hRet hX (cdx24_torus_seam_in_retainedBase Qv hLift S1 l j he.symm ⟨v,hv⟩)
    exact lt_min (sub_pos.mpr hlow) (sub_pos.mpr hU)
  obtain ⟨δ,hδ,hd⟩ : ∃ δ : ℝ, 0 < δ ∧ ∀ q ∈ A, 2 * δ < m q := by
    by_cases hne : A.Nonempty
    · obtain ⟨q,hq,hmin⟩ := hAc.exists_isMinOn hne hm.continuousOn
      exact ⟨m q / 3, by linarith [hmpos q hq], fun w hw => by
        have he : m q ≤ m w := hmin hw
        linarith [hmpos q hq]⟩
    · exact ⟨1,zero_lt_one,fun q hq => (hne ⟨q,hq⟩).elim⟩
  refine ⟨δ,hδ,fun θ φ v hp hx => ?_⟩
  have ha : (θ,φ) ∈ A := ⟨((θ,φ),v.1),⟨⟨hp,v.2⟩,hx⟩,rfl⟩
  have hd' := hd (θ,φ) ha
  exact ⟨by linarith [hd'.trans_le (min_le_left _ _)],
    by linarith [hd'.trans_le (min_le_right _ _)]⟩

end
#print axioms cdx24P2_neck516_iff_angular
#print axioms cdx24P2_angular_to_strictChord
#print axioms cdx24P2_neck_contact_margins
end Poincare4DModern.Core
