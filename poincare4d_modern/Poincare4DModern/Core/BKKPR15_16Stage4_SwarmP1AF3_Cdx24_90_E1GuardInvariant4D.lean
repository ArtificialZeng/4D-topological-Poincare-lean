import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Cdx24_88_CompactSlopeShadow4D

set_option autoImplicit false
noncomputable section
namespace Poincare4DModern.Core
open Set Metric Topology Filter Function
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical

section
variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type} {η_fill : ControlRadius}
  {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
  {Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P}
  {hLift : SwarmCliffordModelLiftEq_v5 Qv}
  {oc : Sub24OutwardCaps Qv hLift} {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}
  {Z_slab : Set M} {C0 : Sub24Stage0CleanFamily η_fill Qv hLift oc S1 Z_slab}
  {B : S24CStepBRawCollars η_fill Qv hLift oc S1 Z_slab C0}
  {K_par : Set M}

/-- Every base-cap framing contact with the closed guard is on the
attaching wall, already contained in the native Stage-1 obstacle. This
holds for A as well as B, and for the closed guard, not just full tori. -/
theorem cdx24_baseCap0_framing_guardContact_wall
    (α : Sub24BaseCapIdx Qv) {y : M}
    (hOld : y ∈ Set.range (sub24_baseCap0 oc α).disc.framing)
    (hGuard : y ∈ cdx24ExactClosedParGuardUnion Qv) :
    y ∈ v0Stage4Obs Qv := by
  obtain ⟨p,rfl⟩ := hOld
  obtain ⟨l,z,hz,hzeq⟩ := Set.mem_iUnion.mp hGuard
  have hBody := s24cParTorusShell_sub_carrier Qv hLift l
    ⟨z,(cdx24_modelExactClosedParGuard_sub_narrow hz).1,hzeq⟩
  have hp : ¬ (p.1 : Euc 2) ∈ OpenD2 := fun hp =>
    Set.disjoint_left.mp (s24c_baseCap0_open_disj_bodyPunc oc α l) ⟨p,hp,rfl⟩ hBody
  have hnorm : ‖(p.1 : Euc 2)‖ = 1 :=
    le_antisymm (mem_closedBall_zero_iff.mp p.1.2)
      (le_of_not_gt fun h => hp (mem_ball_zero_iff.mpr h))
  let pb : attachingRegion := ⟨p,mem_sphere_zero_iff_norm.mpr hnorm⟩
  have hEq := (sub24_baseCap0 oc α).disc.agrees_boundary pb |>.symm
  refine Or.inl (Or.inr (Set.mem_iUnion.mpr ⟨α.1,?_⟩))
  rcases α with ⟨k,b⟩
  cases b
  · exact Or.inl ⟨pb,hEq⟩
  · exact Or.inr ⟨pb,hEq⟩

/-- The parallel cap cleanup keeps its framing inside a base-cap framing,
so it obeys exactly the same guard-contact wall test. -/
theorem cdx24_cleanParCap_framing_guardContact_wall
    (c : Sub24ParCapIdx S1) {y : M}
    (hC : y ∈ Set.range (C0.C_par c).disc.framing)
    (hGuard : y ∈ cdx24ExactClosedParGuardUnion Qv) :
    y ∈ v0Stage4Obs Qv := by
  rcases c with ⟨xp,b⟩
  let l := S1.parTorusLabel xp.1 xp.2.1 xp.2.2
  have h := C0.hCpar_sub_orig (xp,b) hC
  rw [sub24_parCap0_framing_eq] at h
  have hho : |(if b then -(8 * S1.parTorusAlpha xp.1 xp.2.1 xp.2.2)
      else 8 * S1.parTorusAlpha xp.1 xp.2.1 xp.2.2)| ≤ 1 / 2 := by
    cases b
    · exact extra05E_abs_eight_le_half (S1.parTorus_bounds xp.1 xp.2.1 xp.2.2).1
    · exact extra05E_abs_neg_eight_le_half (S1.parTorus_bounds xp.1 xp.2.1 xp.2.2).1
  have hsub := (sub24_baseCap0 oc (l,b)).swarmParSubCap_range_subset
    (S1.parTorusSgn xp.1 xp.2.1 xp.2.2) hho
    (S1.parTorus_bounds xp.1 xp.2.1 xp.2.2).2.1
    (S1.parTorus_bounds xp.1 xp.2.1 xp.2.2).2.2
  exact cdx24_baseCap0_framing_guardContact_wall (l,b) (hsub h) hGuard

/-- Every support satisfying the native E.1 support conditions
(hCd_range and hCd_Ud in Sub24_05A) necessarily misses the closed
all-parameter guard. In particular E.1 need not enlarge its obstacles. -/
theorem cdx24_e1_native_support_disj_guard
    (d : Qv.Q.S.κ ⊕ Sub24ParCapIdx S1)
    {C_d : Set M}
    (hRange : C_d ⊆ Sum.elim
      (fun k => Set.range (sub24_baseCap0 oc (k,false)).disc.framing)
      (fun c => Set.range (C0.C_par c).disc.framing) d)
    (hObs : Disjoint C_d (s24cStage1Obs Qv hLift S1 K_par)) :
    Disjoint C_d (cdx24ExactClosedParGuardUnion Qv) := by
  rw [Set.disjoint_left]
  intro y hy hg
  have hwall : y ∈ v0Stage4Obs Qv := by
    cases d with
    | inl k => exact cdx24_baseCap0_framing_guardContact_wall (k,false) (hRange hy) hg
    | inr c => exact cdx24_cleanParCap_framing_guardContact_wall (C0 := C0) c (hRange hy) hg
  exact Set.disjoint_left.mp hObs hy
    (Or.inl (Or.inl (Or.inl (Or.inl hwall))))

/-- A pasted E.1 diffeomorphism with these native support bounds fixes
every guard point, hence preserves each Step-D Whitney parameter's
guard-contact status under postcomposition. -/
theorem cdx24_e1_native_postcompose_guardContact_iff
    (C_d : (Qv.Q.S.κ ⊕ Sub24ParCapIdx S1) → Set M)
    (hRange : ∀ d, C_d d ⊆ Sum.elim
      (fun k => Set.range (sub24_baseCap0 oc (k,false)).disc.framing)
      (fun c => Set.range (C0.C_par c).disc.framing) d)
    (hObs : ∀ d, Disjoint (C_d d) (s24cStage1Obs Qv hLift S1 K_par))
    (Ψ : SmoothDiffeo4D M)
    (hFix : ∀ x, x ∉ ⋃ d, C_d d → Ψ x = x) (x : M) :
    Ψ x ∈ cdx24ExactClosedParGuardUnion Qv ↔ x ∈ cdx24ExactClosedParGuardUnion Qv := by
  have hFixG : ∀ y ∈ cdx24ExactClosedParGuardUnion Qv, Ψ y = y := by
    intro y hy
    apply hFix
    intro h
    obtain ⟨d,hd⟩ := Set.mem_iUnion.mp h
    exact Set.disjoint_left.mp (cdx24_e1_native_support_disj_guard (C0 := C0) d
      (hRange d) (hObs d)) hd hy
  constructor
  · intro h
    have he : Ψ (Ψ x) = Ψ x := hFixG _ h
    have hx : Ψ x = x := Ψ.injective he
    rwa [hx] at h
  · intro h
    rwa [hFixG x h]

end
#print axioms cdx24_baseCap0_framing_guardContact_wall
#print axioms cdx24_cleanParCap_framing_guardContact_wall
#print axioms cdx24_e1_native_support_disj_guard
#print axioms cdx24_e1_native_postcompose_guardContact_iff
end Poincare4DModern.Core
