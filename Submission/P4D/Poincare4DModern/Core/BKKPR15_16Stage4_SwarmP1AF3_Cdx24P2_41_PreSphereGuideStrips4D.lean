import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Cdx24P2_40_PreSphereAngularMargins4D

set_option maxSynthPendingDepth 3


set_option autoImplicit false

noncomputable section
noncomputable section
namespace Poincare4DModern.Core
open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical

section
variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ,Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type}
  {η_fill : ControlRadius}
  {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
  {Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P} {hLift : SwarmCliffordModelLiftEq_v5 Qv}
  {oc : Sub24OutwardCaps Qv hLift}

/-- The preselected sphere union has exactly one preimage in each Whitney
core, including uniqueness at the level of parameters, not just points. -/
theorem cdx24P2_preSphere_core_contact_iff
    (sph : ∀ m : Qv.Q.S.κ, Sub24ProtPreSphereOne Qv hLift oc m)
    (k : Qv.Q.S.κ) (x : ClosedD2) :
    (Qv.Q.S.whitney k).core x ∈ (⋃ m, Set.range (sph m).sphere.core) ↔ x = (sph k).x_hit := by
  constructor
  · intro h
    obtain ⟨m,y,hy⟩ := Set.mem_iUnion.mp h
    by_cases hmk : m = k
    · subst m
      have hyp := (sph k).hit_unique y ⟨x,hy.symm⟩
      have he : (Qv.Q.S.whitney k).core (sph k).x_hit = (Qv.Q.S.whitney k).core x := by
        rw [← (sph k).hit_eq,← hyp,hy]
      let C := SwarmV5.swarmS1Choice Qv k
      let δ : C.Sizes := ⟨C.radiusMax,fun j => ⟨C.radiusMax_pos j,le_rfl⟩⟩
      exact (congrArg Prod.snd (C.retained_core δ (sph k).x_hit k x
        (fun j => ((sph k).x_hit_radMax j).le) he)).symm
    · exact False.elim (Set.disjoint_left.mp ((sph m).clear_foreignWhit k hmk)
        ⟨y,hy⟩ ⟨x,rfl⟩)
  · rintro rfl
    exact Set.mem_iUnion.mpr ⟨k,swarmContractionHitPole,(sph k).hit_eq⟩

/-- Actual native source parameters and all full-parallel-torus hit
parameters avoid the preselected sphere hit. Thus the extra forbidden
point in the strip constructor is compatible with the native endpoints. -/
theorem cdx24P2_preSphere_native_endpoint_room
    (sph : ∀ m : Qv.Q.S.κ, Sub24ProtPreSphereOne Qv hLift oc m)
    (k : Qv.Q.S.κ) :
    (∀ j : Fin (SwarmV5.swarmS1Choice Qv k).g,
      (SwarmV5.swarmS1Choice Qv k).u j ≠ (sph k).x_hit.1) ∧
    (∀ x : ClosedD2, (Qv.Q.S.whitney k).core x ∈ sub24NarrowClosedShellUnion Qv →
      x.1 ≠ (sph k).x_hit.1) := by
  constructor
  · intro j he
    have h := (sph k).x_hit_radMax j
    rw [← he,sub_self,norm_zero] at h
    exact (not_lt_of_ge ((SwarmV5.swarmS1Choice Qv k).radiusMax_pos j).le) h
  · intro x hx he
    exact (sph k).x_hit_not_mem_narrowShell ((Subtype.ext he : x = (sph k).x_hit) ▸ hx)

/-- Choose genuine pairwise-disjoint native smooth guiding strips with
one additional forbidden point, the already selected contraction hit.
The entire central guide arc then has a positive-width ambient chart
neighborhood missing every sphere core. The normal width is chosen
after the finite strips but before the actual neck gluing. -/
theorem cdx24P2_exists_preSphere_clearGuideStrips
    (hFull : SwarmP1AStage3ExtraFull (stage4TwoRoundEta_v4 η_fill) P Qv hLift)
    (sph : ∀ m : Qv.Q.S.κ, Sub24ProtPreSphereOne Qv hLift oc m)
    (k : Qv.Q.S.κ) {R : ℝ} (hR : 0 < R) (hR1 : R ≤ 1)
    (n : ℕ) (a b : Fin n → Euc 2) {Z : Set (Euc 2)} (hZ : Z.Finite)
    (hab_in : ∀ i, a i ∈ Metric.ball 0 R ∧ b i ∈ Metric.ball 0 R)
    (hab_Z : ∀ i, a i ∉ Z ∧ b i ∉ Z)
    (hab_hit : ∀ i, a i ≠ (sph k).x_hit.1 ∧ b i ≠ (sph k).x_hit.1)
    (hab_ne : ∀ i j, a i ≠ b j)
    (hab_inj : ∀ i j, i ≠ j → a i ≠ a j ∧ b i ≠ b j) :
    ∃ (Φ : Fin n → (Euc 2 ≃ₜ Euc 2)) (ε : ℝ) (w : Fin n → ℝ),
      0 < ε ∧ (∀ i, 0 < w i) ∧
      (∀ i, ContDiff ℝ ∞ (Φ i) ∧ ContDiff ℝ ∞ (Φ i).symm) ∧
      (∀ i s, Function.Bijective (fderiv ℝ (Φ i) s)) ∧
      (∀ i, Φ i 0 = a i ∧ Φ i (WithLp.toLp 2 ![(1 : ℝ),0]) = b i) ∧
      (∀ i (s : Euc 2), s 0 ∈ Icc (-ε) (1 + ε) → |s 1| ≤ ε →
        Φ i s ∈ Metric.ball 0 R ∧ Φ i s ∉ Z ∧ Φ i s ≠ (sph k).x_hit.1) ∧
      (Pairwise fun i j => Disjoint
        (Φ i '' {s : Euc 2 | s 0 ∈ Icc (-ε) (1 + ε) ∧ |s 1| ≤ ε})
        (Φ j '' {s : Euc 2 | s 0 ∈ Icc (-ε) (1 + ε) ∧ |s 1| ≤ ε})) ∧
      (∀ i, Disjoint
        ((Qv.Q.S.whitney k).extMap '' Metric.thickening (w i)
          ((fun t : ℝ => euc2ProdToEuc4 (Φ i (WithLp.toLp 2 ![t,0]),0)) '' Icc 0 1))
        (⋃ m, Set.range (sph m).sphere.core)) := by
  classical
  let Z' := Z ∪ {(sph k).x_hit.1}
  have hZ' : Z'.Finite := hZ.union (Set.finite_singleton _)
  have habZ' (i : Fin n) : a i ∉ Z' ∧ b i ∉ Z' := by
    constructor
    · rintro (hz | hh)
      · exact (hab_Z i).1 hz
      · exact (hab_hit i).1 (Set.mem_singleton_iff.mp hh)
    · rintro (hz | hh)
      · exact (hab_Z i).2 hz
      · exact (hab_hit i).2 (Set.mem_singleton_iff.mp hh)
  obtain ⟨Φ,ε,hε,hCd,hBij,hEnd,hIn,hPw⟩ :=
    SwarmV5.swarmNeckGlue_exists_disjoint_2d_strips_in_ball hR n a b hZ' hab_in habZ' hab_ne hab_inj
  let S : Set M := ⋃ m, Set.range (sph m).sphere.core
  have hS : IsClosed S := sub24Prot_preSphereCoreUnion_isClosed Qv hLift hFull oc sph
  let g (i : Fin n) (t : ℝ) : Euc4 := euc2ProdToEuc4 (Φ i (WithLp.toLp 2 ![t,0]),0)
  have hg (i : Fin n) : Continuous (g i) := by
    refine euc2ProdToEuc4CLM.continuous.comp (((Φ i).continuous.comp ?_).prodMk continuous_const)
    exact (EuclideanSpace.equiv (Fin 2) ℝ).symm.continuous.comp (continuous_pi fun j => by
      fin_cases j
      · exact continuous_id
      · exact continuous_const)
  have hG (i : Fin n) : g i '' Icc (0 : ℝ) 1 ⊆ (Qv.Q.S.whitney k).extMap ⁻¹' Sᶜ := by
    rintro _ ⟨t,ht,rfl⟩
    have hs : (WithLp.toLp 2 ![t,(0 : ℝ)] : Euc 2) 0 ∈ Icc (-ε) (1 + ε) := by
      change t ∈ Icc (-ε) (1 + ε)
      exact ⟨by linarith [ht.1],by linarith [ht.2]⟩
    have hv : |(WithLp.toLp 2 ![t,(0 : ℝ)] : Euc 2) 1| ≤ ε := by
      change |(0 : ℝ)| ≤ ε
      simpa only [abs_zero] using hε.le
    obtain ⟨hInR,hNot⟩ := hIn i _ hs hv
    let x : ClosedD2 := ⟨Φ i (WithLp.toLp 2 ![t,0]),
      mem_closedBall_zero_iff.mpr ((mem_ball_zero_iff.mp hInR).le.trans hR1)⟩
    have hEq : (Qv.Q.S.whitney k).extMap (g i t) = (Qv.Q.S.whitney k).core x :=
      (Qv.Q.S.whitney k).extMap_eq (x,⟨0,mem_closedBall_self zero_le_one⟩)
    intro h
    have hx : (Qv.Q.S.whitney k).core x ∈ S := hEq ▸ h
    have hh := (cdx24P2_preSphere_core_contact_iff sph k x).1 hx
    exact hNot (Or.inr (Set.mem_singleton_iff.mpr (congrArg Subtype.val hh)))
  have hRoom (i : Fin n) := (isCompact_Icc.image (hg i)).exists_thickening_subset_open
    (hS.isOpen_compl.preimage (Qv.Q.S.whitney k).contMDiff_extMap.continuous) (hG i)
  choose w hw hwG using hRoom
  refine ⟨Φ,ε,w,hε,hw,hCd,hBij,hEnd,?_,hPw,?_⟩
  · intro i s hs hv
    obtain ⟨hball,hn⟩ := hIn i s hs hv
    exact ⟨hball,fun hz => hn (Or.inl hz),fun he => hn (Or.inr (Set.mem_singleton_iff.mpr he))⟩
  · intro i
    rw [Set.disjoint_left]
    rintro _ ⟨z,hz,rfl⟩ h
    exact (hwG i hz) h

end
#print axioms cdx24P2_preSphere_core_contact_iff
#print axioms cdx24P2_preSphere_native_endpoint_room
#print axioms cdx24P2_exists_preSphere_clearGuideStrips
end Poincare4DModern.Core
