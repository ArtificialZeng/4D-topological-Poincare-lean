import Poincare4DModern.Core.BKKPR17_18CapToParentCore4D

/-! The native transport band from an offset basis to its parent
zero longitude misses every other *old* attaching seam. On the
same torus, the two offset bases have opposite strict signs in
normal coordinate zero, while each transport band retains its sign
up to the common zero-section endpoint. Thus every proper cap on
another old basis is disjoint from this entire transport band. -/

set_option autoImplicit false
noncomputable section
namespace Poincare4DModern.Core
open Set Metric Topology Function
open scoped Manifold ContDiff Topology
open Poincare4DModern.DiffTop

def oldBasisModel (side : Bool) (p : attachingRegion) : Euc4 :=
  if side then torusBasisBMap p else torusBasisAMap p

private lemma capTransport_T_nonneg {z : Euc4} (hz : z ∈ capToCoreBand) :
    0 ≤ basisFramedT (affDisc4D 0 (3/4) z) := by
  rw [basisFramedT,affDisc4D,euc4ToEuc2Prod_euc2ProdToEuc4,zero_add,
    norm_smul,Real.norm_eq_abs,abs_of_pos (by norm_num : (0:ℝ) < 3/4)]
  linarith [hz.2.1]

theorem capToCoreBand_normal_sign (side : Bool) {z : Euc4} (hz : z ∈ capToCoreBand) :
    0 ≤ basisFramedSign side * torusThickInvV (capExitModel4D side z) 0 := by
  let a := affDisc4D 0 (3/4) z
  have ha : a ∈ basisFramedTransportDom := capToCoreBand_subset_dom hz
  have he := (basisFramedTransport_inverseCoords side ha).2.2.2
  change 0 ≤ basisFramedSign side * torusThickInvV (basisFramedTransport4D side a) 0
  rw [he]
  have hp : 0 ≤ basisFramedT a * Real.cos ((euc4ToEuc2Prod a).2 1/8) :=
    mul_nonneg (capTransport_T_nonneg hz) (basisNormalRect_cos_pos ha.2.2.2).le
  change 0 ≤ basisFramedSign side * (basisFramedSign side *
    (basisFramedT a * Real.cos ((euc4ToEuc2Prod a).2 1/8)))
  cases side <;> simpa [basisFramedSign] using hp

private lemma oldBasisEndpoint_dom_T (p : attachingRegion) :
    basisFramedTransportEndpoint p ∈ basisFramedTransportDom ∧
    basisFramedT (basisFramedTransportEndpoint p) = 1 := by
  let a := basisFramedTransportEndpoint p
  have hn : ‖p.1.1.1‖ = 1 := mem_sphere_zero_iff_norm.mp p.2
  have hw (i : Fin 2) : |p.1.2.1 i| ≤ 1 :=
    (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le p.1.2.1 i).trans
      (mem_closedBall_zero_iff.mp p.1.2.2)
  have hu : ‖(euc4ToEuc2Prod a).1‖ = 3/4 := by
    rw [show a = euc2ProdToEuc4 ((3/4:ℝ) • p.1.1.1,p.1.2.1) by rfl,
      euc4ToEuc2Prod_euc2ProdToEuc4,norm_smul,Real.norm_eq_abs,
      abs_of_pos (by norm_num : (0:ℝ)<3/4),hn,mul_one]
  have ht : basisFramedT a = 1 := by rw [basisFramedT,hu]; norm_num
  have hv : (euc4ToEuc2Prod a).2 = p.1.2.1 := euc4ToEuc2Prod_euc2ProdToEuc4 _
  refine ⟨?_,ht⟩
  unfold basisFramedTransportDom
  rw [mem_ofPred_eq,hu,ht,hv,abs_one]
  exact ⟨by norm_num,by norm_num,(hw 0).trans_lt (by norm_num),(hw 1).trans_lt (by norm_num)⟩

theorem oldBasisModel_normal_sign (side : Bool) (p : attachingRegion) :
    0 < basisFramedSign side * torusThickInvV (oldBasisModel side p) 0 := by
  let a := basisFramedTransportEndpoint p
  obtain ⟨ha,ht⟩ := oldBasisEndpoint_dom_T p
  have he : oldBasisModel side p = basisFramedTransport4D side a := by
    cases side
    · exact (basisFramedTransport_A_at_offset p).symm
    · exact (basisFramedTransport_B_at_offset p).symm
  rw [he,(basisFramedTransport_inverseCoords side ha).2.2.2]
  change 0 < basisFramedSign side * (basisFramedSign side *
    (basisFramedT a * Real.cos ((euc4ToEuc2Prod a).2 1/8)))
  rw [ht,one_mul]
  have hc := basisNormalRect_cos_pos ha.2.2.2
  cases side <;> simpa [basisFramedSign] using hc

theorem capToCoreModel_ne_oldOtherBasis {side side' : Bool} (hne : side ≠ side')
    {z : Euc4} (hz : z ∈ capToCoreBand) (p : attachingRegion) :
    capExitModel4D side z ≠ oldBasisModel side' p := by
  intro he
  have h1 := capToCoreBand_normal_sign side hz
  have h2 := oldBasisModel_normal_sign side' p
  rw [he] at h1
  cases side <;> cases side' <;> simp [basisFramedSign] at hne h1 h2 <;> linarith

section Ambient
variable {M : Type} [MetricSpace M] [ChartedSpace Euc4 M]
  [IsManifold (𝓘(ℝ,Euc4)) ∞ M] {K : Set M} {b : FramedDiskBoundary M K}

def oldModelBasisBoundary (S : SmoothModelSurfaceStage4D b)
    (j : Fin S.toThickened.genus) (side : Bool) : FramedDiskBoundary M K :=
  if side then S.toThickened.basisB j else S.toThickened.basisA j

lemma oldModelBasisBoundary_eq (S : SmoothModelSurfaceStage4D b)
    (j : Fin S.toThickened.genus) (side : Bool) (p : attachingRegion) :
    (oldModelBasisBoundary S j side).map p = S.torusMap j (oldBasisModel side p) := by
  cases side
  · exact S.basisA_eq j p
  · exact S.basisB_eq j p

private lemma oldModelBasisBoundary_range (S : SmoothModelSurfaceStage4D b)
    (j : Fin S.toThickened.genus) (side : Bool) :
    range (oldModelBasisBoundary S j side).map ⊆ S.torusMap j '' modelPuncturedTorus4D := by
  cases side
  · exact (S.basisA_subset_bdry j).trans sdiff_subset
  · exact (S.basisB_subset_bdry j).trans sdiff_subset

private lemma oldBasisModel_mem_torus (side : Bool) (p : attachingRegion) :
    oldBasisModel side p ∈ modelPuncturedTorus4D := by
  let a := basisFramedTransportEndpoint p
  obtain ⟨ha,ht⟩ := oldBasisEndpoint_dom_T p
  have he : oldBasisModel side p = basisFramedTransport4D side a := by
    cases side
    · exact (basisFramedTransport_A_at_offset p).symm
    · exact (basisFramedTransport_B_at_offset p).symm
  rw [he]
  exact basisFramedTransport4D_mem_torus side ha (by rw [ht]; norm_num)

theorem capToCoreOut_disjoint_other_oldBasis (S : SmoothModelSurfaceStage4D b)
    (j l : Fin S.toThickened.genus) (side side' : Bool) (hne : j ≠ l ∨ side ≠ side') :
    Disjoint (capToCoreOut S j side '' capToCoreBand)
      (range (oldModelBasisBoundary S l side').map) := by
  by_cases hjs : j = l
  · subst l
    have hs : side ≠ side' := hne.resolve_left (fun h => h rfl)
    rw [Set.disjoint_left]
    rintro _ ⟨z,hz,rfl⟩ ⟨p,hp⟩
    have he : S.torusMap j (oldBasisModel side' p) =
        S.torusMap j (capExitModel4D side z) := by
      rw [← oldModelBasisBoundary_eq]
      exact hp
    exact capToCoreModel_ne_oldOtherBasis hs hz p
      (S.injOn_torus j (oldBasisModel_mem_torus side' p) (capToCoreBand_mem_torus side hz) he).symm
  · exact (S.torus_pw_disjoint hjs).mono
      (by rintro _ ⟨z,hz,rfl⟩; exact ⟨_,capToCoreBand_mem_torus side hz,rfl⟩)
      (oldModelBasisBoundary_range S l side')

/-- The complete transported collar misses a different proper cap,
including its original attaching seam. This supplies the closed-set
avoidance needed by the relative crossing-preserving extension. -/
theorem capToCoreOut_disjoint_other_properCap (S : SmoothModelSurfaceStage4D b)
    (j l : Fin S.toThickened.genus) (side side' : Bool) (hne : j ≠ l ∨ side ≠ side')
    (C : SmoothCap4D (oldModelBasisBoundary S l side'))
    (hC : Disjoint (C.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2})
      S.toThickened.thickening) :
    Disjoint (capToCoreOut S j side '' capToCoreBand) (range C.disc.framing) := by
  rw [Set.disjoint_left]
  rintro _ ⟨z,hz,rfl⟩ ⟨p,hp⟩
  by_cases hi : (p.1 : Euc2) ∈ OpenD2
  · exact Set.disjoint_left.mp hC ⟨p,hi,hp⟩ (capToCoreOut_mem_thickening S j side hz)
  · have hb : ‖(p.1 : Euc2)‖ = 1 :=
      le_antisymm (mem_closedBall_zero_iff.mp p.1.2) (le_of_not_gt (fun h => hi (mem_ball_zero_iff.mpr h)))
    let p' : attachingRegion := ⟨p,mem_sphere_zero_iff_norm.mpr hb⟩
    exact Set.disjoint_left.mp (capToCoreOut_disjoint_other_oldBasis S j l side side' hne)
      ⟨z,hz,rfl⟩ ⟨p',(C.disc.agrees_boundary p').symm.trans hp⟩

end Ambient

#print axioms capToCoreOut_disjoint_other_oldBasis
#print axioms capToCoreOut_disjoint_other_properCap

end Poincare4DModern.Core
