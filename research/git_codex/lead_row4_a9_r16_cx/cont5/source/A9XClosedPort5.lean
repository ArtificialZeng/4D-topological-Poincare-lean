import A9XNegativeSeamRead4
import A9XRawCoreStage4

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 700000
open Set Metric Topology
namespace Poincare4D.A9X
open Thm51Rows34.R2 (FourSpace)
open GlobalSelfPlumbing (normalRadius portRadius)
open FiniteKinkPorts (Label center)
open ThreeStageSmoothAtlas (diskSource diskChart patchCoord homeo outside_mem patchCoord_mem_le)

variable {n : ℕ}

/-- A port disk with the normal boundary retained. This allows a track to
have a continuous limit at both ends of the compact cylinder. -/
def closedPortSource (a : Label n) : Set FourSpace :=
  {p | dist p.1 (center a) ≤ 3/8 ∧ ‖p.2‖ ≤ normalRadius}

private def portPieces (a : Label n) : Bool → Set (closedPortSource a)
  | false => {p | dist p.val.1 (center a) ≤ portRadius}
  | true => {p | portRadius ≤ dist p.val.1 (center a)}

private theorem portPieces_closed (a : Label n) (b : Bool) : IsClosed (portPieces a b) := by
  have h : Continuous (fun p : closedPortSource a => dist p.val.1 (center a)) :=
    (continuous_fst.comp continuous_subtype_val).dist continuous_const
  cases b
  · exact isClosed_le h continuous_const
  · exact isClosed_le continuous_const h

private theorem portPieces_cover (a : Label n) : ⋃ b, portPieces a b = univ := by
  apply eq_univ_of_forall
  intro p
  rcases le_total (dist p.val.1 (center a)) portRadius with h | h
  · exact mem_iUnion.mpr ⟨false,h⟩
  · exact mem_iUnion.mpr ⟨true,h⟩

def closedPortOutside {a : Label n} (p : closedPortSource a) (h : portRadius ≤ dist p.val.1 (center a)) :
    FiniteKinkPorts.Outside n :=
  (⟨p.val.1,outside_mem h (p.property.1.trans_lt (by norm_num))⟩,
   ⟨p.val.2,mem_closedBall_zero_iff.mpr p.property.2⟩)

def closedPortPatch (sign : Fin n → Bool) {a : Label n} (p : closedPortSource a)
    (h : dist p.val.1 (center a) ≤ portRadius) : GlobalSelfPlumbing.LocalPatch (sign a.1) :=
  (homeo sign a.1).symm ⟨patchCoord sign a p.val,patchCoord_mem_le sign a p.property.2 h⟩

private def portPieceMap (sign : Fin n → Bool) (a : Label n) :
    ∀ b, C(portPieces a b,FiniteKinkPlumbing.Space sign)
  | false => ⟨fun p => FiniteKinkPlumbing.localInclusion sign a.1
        (closedPortPatch sign p.val p.property), by
      have h : Continuous (fun p : portPieces a false => patchCoord sign a p.val.val) := by
        unfold patchCoord
        fun_prop
      exact (FiniteKinkPlumbing.isClosedEmbedding_localInclusion sign a.1).continuous.comp
        ((homeo sign a.1).symm.continuous.comp (h.subtype_mk _))⟩
  | true => ⟨fun p => FiniteKinkPlumbing.outsideInclusion sign (closedPortOutside p.val p.property), by
      have h : Continuous (fun p : portPieces a true => p.val.val) :=
        continuous_subtype_val.comp continuous_subtype_val
      exact (FiniteKinkPlumbing.isClosedEmbedding_outsideInclusion sign).continuous.comp
        (((continuous_fst.comp h).subtype_mk _).prodMk ((continuous_snd.comp h).subtype_mk _))⟩

private theorem closedPort_coherence (sign : Fin n → Bool) (a : Label n) (p : closedPortSource a)
    (hi : dist p.val.1 (center a) ≤ portRadius) (ho : portRadius ≤ dist p.val.1 (center a)) :
    FiniteKinkPlumbing.localInclusion sign a.1 (closedPortPatch sign p hi) =
      FiniteKinkPlumbing.outsideInclusion sign (closedPortOutside p ho) := by
  have he := le_antisymm hi ho
  let t : GlobalSelfPlumbing.Torus :=
    (⟨p.val.1-center a,mem_sphere_zero_iff_norm.mpr (by rw [← dist_eq_norm]; exact he)⟩,
     ⟨p.val.2,mem_closedBall_zero_iff.mpr p.property.2⟩)
  have hout : closedPortOutside p ho = FiniteKinkPorts.outsidePort ⟨a,t⟩ := by
    refine Prod.ext (Subtype.ext ?_) rfl
    change p.val.1 = center a + (p.val.1-center a)
    rw [add_sub_cancel]
  rw [hout,← FiniteKinkPlumbing.port_coherence sign ⟨a,t⟩]
  congr 1
  apply (homeo sign a.1).injective
  change (homeo sign a.1) ((homeo sign a.1).symm _) = _
  rw [Homeomorph.apply_symm_apply]
  apply Subtype.ext
  change patchCoord sign a p.val = KinkyPlumbing.closedRealization _ _ _
  rw [ThreeStageSmoothAtlas.realization_localPorts]
  unfold patchCoord ThreeStageSmoothAtlas.portMap
  split_ifs <;> rfl

private theorem portPieces_agree (sign : Fin n → Bool) (a : Label n) :
    ∀ i j p (hi : p ∈ portPieces a i) (hj : p ∈ portPieces a j),
      portPieceMap sign a i ⟨p,hi⟩ = portPieceMap sign a j ⟨p,hj⟩ := by
  intro i j p hi hj
  cases i <;> cases j
  · rfl
  · exact closedPort_coherence sign a p hi hj
  · exact (closedPort_coherence sign a p hj hi).symm
  · rfl

def closedPortMap (sign : Fin n → Bool) (a : Label n) :
    C(closedPortSource a,FiniteKinkPlumbing.Space sign) :=
  ContinuousMap.liftClosedCover (portPieces a) (portPieceMap sign a) (portPieces_agree sign a)
    (portPieces_cover a) (portPieces_closed a) (locallyFinite_of_finite _)

theorem closedPortMap_local (sign : Fin n → Bool) (a : Label n) (p : closedPortSource a)
    (h : dist p.val.1 (center a) ≤ portRadius) :
    closedPortMap sign a p = FiniteKinkPlumbing.localInclusion sign a.1 (closedPortPatch sign p h) :=
  ContinuousMap.liftClosedCover_coe (S := portPieces a) (φ := portPieceMap sign a)
    (hφ := portPieces_agree sign a) (hcov := portPieces_cover a) (hclosed := portPieces_closed a)
    (hfinite := locallyFinite_of_finite _) (i := false) ⟨p,h⟩

theorem closedPortMap_outside (sign : Fin n → Bool) (a : Label n) (p : closedPortSource a)
    (h : portRadius ≤ dist p.val.1 (center a)) :
    closedPortMap sign a p = FiniteKinkPlumbing.outsideInclusion sign (closedPortOutside p h) :=
  ContinuousMap.liftClosedCover_coe (S := portPieces a) (φ := portPieceMap sign a)
    (hφ := portPieces_agree sign a) (hcov := portPieces_cover a) (hclosed := portPieces_closed a)
    (hfinite := locallyFinite_of_finite _) (i := true) ⟨p,h⟩

theorem closedPortMem_open {a : Label n} (p : closedPortSource a) (h : ‖p.val.2‖ < normalRadius) :
    p.val ∈ diskSource a := ⟨p.property.1.trans_lt (by norm_num),h⟩

theorem closedPortMap_open (sign : Fin n → Bool) (a : Label n) (p : closedPortSource a)
    (h : ‖p.val.2‖ < normalRadius) :
    closedPortMap sign a p = diskChart sign a ⟨p.val,closedPortMem_open p h⟩ := by
  rcases le_total (dist p.val.1 (center a)) portRadius with h' | h'
  · rw [closedPortMap_local sign a p h',ThreeStageSmoothAtlas.diskChart_le sign a _ h']
    rfl
  · rw [closedPortMap_outside sign a p h',ThreeStageSmoothAtlas.diskChart_out sign a _ h']
    rfl

end Poincare4D.A9X
