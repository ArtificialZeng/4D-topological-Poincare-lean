import Batteries.Tactic.OpenPrivate
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmWhitney09C_Part6D_FinalM3AndV5Seal4D

/-! Joint injectivity of the two prepared caps after piping their Whitney
intersections into embedded disjoint transverse spheres. -/
set_option autoImplicit false
set_option maxHeartbeats 1800000
noncomputable section
namespace Poincare4DModern.Core
open Set Metric Topology Function
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical

open private SwarmW09CM3CapDodgeDataA1 SwarmW09CM3GlobalTolerancesA1
  p6d_exists_cap_dodge_data_A1 p6d_exists_global_tolerances_A1 p6d_vOff_lt_ε
  p6dIsOuter p6dIsInner p6dInnerPt p6d_inner_pt_inj p6d_zone_cases
  p6d_tube_no_hit p6d_sigma_ne_of_ne p6d_thinned28_A1
  p6d_distinct_pair_fill_A1 p6d_self_pair_fill_A1
  SwarmW09CM3CapDodgeDataA1.dodge
  SwarmW09CM3GlobalTolerancesA1.stab_U_sym
  SwarmW09CM3GlobalTolerancesA1.stab_sym_ne
  SwarmW09CM3GlobalTolerancesA1.stab_sym_same_eq
  SwarmW09CM3GlobalTolerancesA1.stab_sym_same_ne
  SwarmW09CM3GlobalTolerancesA1.δ_pt
  SwarmW09CM3GlobalTolerancesA1.δ_pt_pos
  SwarmW09CM3GlobalTolerancesA1.ε_tol
  SwarmW09CM3GlobalTolerancesA1.ε_tol_pos from
  Poincare4DModern.Core.BKKPR15_16Stage4_SwarmWhitney09C_Part6D_FinalM3AndV5Seal4D

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ,Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type} {η : ControlRadius}
  {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
  {A : Stage3CassonGeometricData P (p1aPreparedCassonRadius (stage4PieceRadius_A3 η))}
  {fb : SwarmV5FinalBase η P A} {pre : SwarmV5FinalM1Pre fb} {m2 : SwarmV5FinalM2_A1 fb pre}
  {dd : SwarmW09CM3CapDodgeDataA1 fb pre m2} {tol : SwarmW09CM3GlobalTolerancesA1 fb pre m2 dd}
  {plan : SwarmW09CM3GlobalArcPlanA1 fb pre m2
    (SwarmW09CM3GlobalTolerancesA1.ε_tol tol) (SwarmW09CM3GlobalTolerancesA1.δ_pt tol)}

private theorem sphere_sheets
    (ss : Injective (fun i : fb.B.S3.S.κ × SphereS2 => (m2.sym i.1).sphere.core i.2))
    {l m : fb.B.S3.S.κ} (h : swarmW09CM3HitsOnW'A1 m2 l) (j : swarmW09CM3HitsOnW'A1 m2 m)
    {u v : SphereS2}
    (eqn : (m2.sym l).sphere.parallelPushoff (plan.vOff l h) u =
      (m2.sym m).sphere.parallelPushoff (plan.vOff m j) v) :
    (⟨l,h⟩ : Σ k, swarmW09CM3HitsOnW'A1 m2 k) = ⟨m,j⟩ ∧ u = v := by
  have a := p6d_vOff_lt_ε plan l h
  have b := p6d_vOff_lt_ε plan m j
  by_cases hl : l = m
  · subst m
    by_cases hj : h = j
    · subst j
      refine ⟨rfl,?_⟩
      by_contra ne
      obtain ⟨e,_,_⟩ := (SwarmW09CM3GlobalTolerancesA1.stab_sym_same_eq tol) l _ a
      obtain ⟨p,n,hp⟩ := e.symm ⟨(u,v),ne,eqn⟩
      exact n (congrArg Prod.snd (ss (a₁ := (l,p.1)) (a₂ := (l,p.2)) hp))
    · obtain ⟨e,_,_⟩ := (SwarmW09CM3GlobalTolerancesA1.stab_sym_same_ne tol) l _ _ a b (fun he => hj (plan.vOff_inj l he))
      obtain ⟨p,n,hp⟩ := e.symm ⟨(u,v),eqn⟩
      exact False.elim (n (congrArg Prod.snd (ss (a₁ := (l,p.1)) (a₂ := (l,p.2)) hp)))
  · obtain ⟨e,_,_⟩ := (SwarmW09CM3GlobalTolerancesA1.stab_sym_ne tol) l m hl _ _ a b
    obtain ⟨p,hp⟩ := e.symm ⟨(u,v),eqn⟩
    exact False.elim (hl (congrArg Prod.fst (ss (a₁ := (l,p.1)) (a₂ := (m,p.2)) hp)))

private theorem no_mixed
    (pc : SwarmW09CM3PipedCapsA1 fb pre m2 plan (SwarmW09CM3CapDodgeDataA1.dodge dd)
    (SwarmW09CM3GlobalTolerancesA1.δ_pt tol))
    (su : ∀ l k b u v, (m2.sym l).sphere.core u ≠ swarmV5FinalUCore fb k b v)
    {k l : fb.B.S3.S.κ} {b c : Bool} {x y : ClosedD2} {h : swarmW09CM3HitsOnUA1 m2 l c}
    (hx : p6dIsOuter pc k b x) (hy : p6dIsInner pc l c h y) :
    (pc.D_cap k b).core x ≠ (pc.D_cap l c).core y := by
  intro eqn
  rw [pc.core_outer k b x hx, pc.core_inner l c h y hy] at eqn
  obtain ⟨e,_,_⟩ := (SwarmW09CM3GlobalTolerancesA1.stab_U_sym tol) h.1.1 k b _ (p6d_vOff_lt_ε plan _ (swarmW09CM3HitUToW'A1 h))
  obtain ⟨p,hp⟩ := e.symm ⟨(_, _),eqn⟩
  exact su _ _ _ _ _ hp.symm

/-- Choose the completed piping package with jointly embedded cap cores.
The original meridians may meet the repaired Whitney disks arbitrarily
often as permitted by the upstream piping data. -/
theorem cdxAstra25_piping_preserves_embedded_caps (m2 : SwarmV5FinalM2_A1 fb pre)
    (uu : Injective (fun i : fb.B.S3.S.κ × Bool × ClosedD2 => swarmV5FinalUCore fb i.1 i.2.1 i.2.2))
    (su : ∀ l k b u v, (m2.sym l).sphere.core u ≠ swarmV5FinalUCore fb k b v)
    (ss : Injective (fun i : fb.B.S3.S.κ × SphereS2 => (m2.sym i.1).sphere.core i.2)) :
    ∃ caps : SwarmV5TubedCapsPackage m2.S3',
      Injective (fun i : fb.B.S3.S.κ × Bool × ClosedD2 =>
        (if i.2.1 then (caps.capB i.1).disc.core else (caps.capA i.1).disc.core) i.2.2) ∧
      ∀ k b, Disjoint ((swarmW09CUDisc fb k b).framing '' {p : StandardHandle | ‖p.1.1‖ ≤ 1/2})
        (fb.B.S3.pkg.lift k).model.toThickened.thickening →
        Disjoint ((if b then (caps.capB k).disc.framing else (caps.capA k).disc.framing) ''
          {p : StandardHandle | ‖p.1.1‖ ≤ 1/2}) (m2.S3'.pkg.lift k).model.toThickened.thickening := by
  obtain ⟨dd⟩ := p6d_exists_cap_dodge_data_A1 fb pre m2
  obtain ⟨tol⟩ := p6d_exists_global_tolerances_A1 fb pre m2 dd
  obtain ⟨plan⟩ := swarmW09C_exists_global_arc_plan_A1 fb pre m2
    (SwarmW09CM3GlobalTolerancesA1.ε_tol tol) (SwarmW09CM3GlobalTolerancesA1.δ_pt tol)
    (SwarmW09CM3GlobalTolerancesA1.ε_tol_pos tol) (SwarmW09CM3GlobalTolerancesA1.δ_pt_pos tol)
  obtain ⟨pc⟩ := swarmW09C_exists_piped_caps_A1 fb pre m2 plan (SwarmW09CM3CapDodgeDataA1.dodge dd)
    (SwarmW09CM3GlobalTolerancesA1.δ_pt tol) (SwarmW09CM3GlobalTolerancesA1.δ_pt_pos tol)
  let caps := swarmV5FinalM3_A1_build_tubedCapsPackage_thinned (p6d_thinned28_A1 pc)
    (p6d_distinct_pair_fill_A1 pc) (p6d_self_pair_fill_A1 pc)
  refine ⟨caps,?_,?_⟩
  swap
  · intro k b hu
    apply disjoint_left.mpr
    rintro _ ⟨p,hp,rfl⟩ hit
    have hn : ‖p.1.1‖ ≤ 1/2 := hp
    have h : (pc.D_cap k b).framing p ∈ (fb.B.S3.pkg.lift k).model.toThickened.thickening := by
      cases b <;> exact hit
    rcases lt_or_eq_of_le hn with hi | he
    · rcases pc.inner_sub k b p hi with (⟨q,hq,hv⟩ | ht) | hs
      · have hqle : ‖q.1.1‖ ≤ 1/2 := le_of_lt (show ‖q.1.1‖ < 1/2 from hq)
        exact disjoint_left.mp hu ⟨q,hqle,hv⟩ h
      · obtain ⟨j,hj⟩ := mem_iUnion.mp ht
        exact disjoint_left.mp (pc.imgBall_avoid_bodyPunc k b j k) hj (Or.inl h)
      · obtain ⟨j,hj⟩ := mem_iUnion.mp hs
        exact disjoint_left.mp (swarmV5FinalM3_A1_sym_avoid_orig_body_punc m2 j.1.1 k) hj (Or.inl h)
    · rw [pc.outer_eq k b p he.ge] at h
      exact disjoint_left.mp hu ⟨p,hp,rfl⟩ h
  rintro ⟨k,b,x⟩ ⟨l,c,y⟩ eqn
  have eqCore (k : fb.B.S3.S.κ) (b : Bool) (x : ClosedD2) :
      (if b then (caps.capB k).disc.core else (caps.capA k).disc.core) x = (pc.D_cap k b).core x := by
    cases b <;> rfl
  change (if b then (caps.capB k).disc.core else (caps.capA k).disc.core) x =
    (if c then (caps.capB l).disc.core else (caps.capA l).disc.core) y at eqn
  rw [eqCore,eqCore] at eqn
  by_contra ne
  rcases p6d_zone_cases pc k b x with hx | ⟨_,ht⟩ | ⟨h,hx⟩
  · rcases p6d_zone_cases pc l c y with hy | ⟨_,ht⟩ | ⟨_,hy⟩
    · rw [pc.core_outer k b x hx,pc.core_outer l c y hy] at eqn
      obtain ⟨hk,hrest⟩ := Prod.mk.inj (uu (a₁ := (k,b,_)) (a₂ := (l,c,_)) eqn)
      obtain ⟨hb,hp⟩ := Prod.mk.inj hrest
      subst l
      subst c
      have hxy : x = y := Subtype.ext (((SwarmW09CM3CapDodgeDataA1.dodge dd).ψ k b).injective (congrArg Subtype.val hp))
      exact ne (by subst y; rfl)
    · exact p6d_tube_no_hit pc ht (Ne.symm ne) eqn.symm
    · exact no_mixed pc su hx hy eqn
  · exact p6d_tube_no_hit pc ht ne eqn
  · rcases p6d_zone_cases pc l c y with hy | ⟨_,ht⟩ | ⟨j,hy⟩
    · exact no_mixed pc su hy hx eqn.symm
    · exact p6d_tube_no_hit pc ht (Ne.symm ne) eqn.symm
    · rw [pc.core_inner k b h x hx,pc.core_inner l c j y hy] at eqn
      obtain ⟨he,hp⟩ := sphere_sheets ss (swarmW09CM3HitUToW'A1 h) (swarmW09CM3HitUToW'A1 j) eqn
      have heq : (k,b,h.1.1,h.1.2) = (l,c,j.1.1,j.1.2) := by
        by_contra hh
        exact p6d_sigma_ne_of_ne h j hh he
      obtain ⟨hk,er⟩ := Prod.mk.inj heq
      obtain ⟨hb,er⟩ := Prod.mk.inj er
      obtain ⟨hl,hv⟩ := Prod.mk.inj er
      subst l
      subst c
      have hj : h = j := Subtype.ext (Prod.ext hl hv)
      subst j
      have hxy := p6d_inner_pt_inj pc h (show p6dInnerPt pc k b h x = p6dInnerPt pc k b h y from hp)
      exact ne (by subst y; rfl)

#print axioms cdxAstra25_piping_preserves_embedded_caps
end Poincare4DModern.Core
