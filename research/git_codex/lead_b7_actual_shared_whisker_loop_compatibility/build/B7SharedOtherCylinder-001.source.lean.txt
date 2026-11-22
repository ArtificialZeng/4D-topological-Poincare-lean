import B7SharedConjugacy

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false

open Set Topology unitInterval
open scoped ContinuousMap
namespace Poincare4D.B7Shared

open B7PositiveRoot B7PositiveFaceCover B7Based
open B7Roof (sign)
open FiniteBranchingPlumbingTower (LevelTree)

variable (Q : LevelTree) (j : Kinks Q)

/-- Only the geometric support of the marked paths for j. -/
def markedSupport : Set (spaceX Q) :=
  range (sharedPoint Q) ∪ range (fun z : TorusPhases × I => H Q (atCylinder (sign Q) j z))

theorem markedSupport_subset_otherU (k : Kinks Q) (h : j ≠ k) :
    markedSupport Q j ⊆ roofU Q k := by
  rintro _ (⟨p,rfl⟩ | ⟨⟨z,t⟩,rfl⟩)
  · exact (outsideInU Q k p).property
  · exact (roofUHomeo Q k (inCylinderU (sign Q) k j z t (Or.inl h))).property

private theorem path_stays_trans {Y : Type} [TopologicalSpace Y] {x y z : Y} {S : Set Y}
    {p : Path x y} {q : Path y z} (hp : ∀ u, p u ∈ S) (hq : ∀ u, q u ∈ S) :
    ∀ u, p.trans q u ∈ S := by
  intro u
  rw [Path.trans_apply]
  split_ifs
  · exact hp _
  · exact hq _

private theorem path_stays_symm {Y : Type} [TopologicalSpace Y] {x y : Y} {S : Set Y}
    {p : Path x y} (hp : ∀ u, p u ∈ S) : ∀ u, p.symm u ∈ S :=
  fun u => hp (unitInterval.symm u)

private theorem mapped_nativePortTrack_stays (e : Bool) (u : I) :
    (roofUHomeo Q j (nativePortTrack (sign Q) j e u)).val ∈ markedSupport Q j :=
  Or.inr ⟨(markPhase Q j e,blend u (endTime e) (objectTime e)),rfl⟩

theorem sharedWhisker_stays (p : OutsidePoint Q) (u : I) :
    sharedWhisker Q j p u ∈ markedSupport Q j := by
  unfold sharedWhisker sharedWhiskerU
  rw [Path.map_trans]
  apply path_stays_trans _ _ u
  · intro t
    exact Or.inl ⟨outsideProductPath Q j p t,rfl⟩
  · exact mapped_nativePortTrack_stays Q j false

theorem nativeLeft_stays (u : I) :
    nativeLeftInFace Q j u ∈ markedSupport Q j := by
  unfold nativeLeftInFace roofNativeUWhisker nativeUWhisker
  rw [Path.map_trans,Path.map_trans]
  apply path_stays_trans _ _ u
  · intro t
    exact mapped_nativePortTrack_stays Q j false (unitInterval.symm t)
  · intro t
    rw [Path.map_trans,Path.map_trans]
    apply path_stays_trans _ _ t
    · intro v
      exact Or.inl ⟨nativeOutsideWhisker j v,rfl⟩
    · exact mapped_nativePortTrack_stays Q j true

theorem nativeRight_stays (u : I) :
    nativeRightInFace Q j u ∈ markedSupport Q j := by
  let y := verticalVPath Q j u
  let z := (roofVRead Q j).symm y
  refine Or.inr ⟨(z.1,z.2.val),?_⟩
  have h := congrArg Subtype.val ((roofVRead Q j).apply_symm_apply y)
  exact h

theorem otherReturn_stays (p : OutsidePoint Q) (u : I) :
    sharedReturnPath Q j p u ∈ markedSupport Q j := by
  rw [sharedReturnPath,native_return_formula]
  exact path_stays_trans (sharedWhisker_stays Q j p)
    (path_stays_trans (path_stays_trans (nativeRight_stays Q j) (path_stays_symm (nativeLeft_stays Q j)))
      (path_stays_symm (sharedWhisker_stays Q j p))) u

theorem endLoop_stays (e : Bool) (l : PhaseLoop Q j e) (u : I) :
    endLoopInFace Q j e l u ∈ markedSupport Q j := by
  change (phaseLoopU Q j e l u).val ∈ _
  rw [phaseLoopU_apply,leftSlice_coord]
  exact Or.inr ⟨(l u,objectTime e),rfl⟩

theorem otherPhase_stays (p : OutsidePoint Q) (e : Bool) (l : PhaseLoop Q j e) (u : I) :
    sharedPhaseLoop Q j p e l u ∈ markedSupport Q j := by
  have ht : ∀ t, endWhisker Q j p e t ∈ markedSupport Q j := by
    cases e
    · exact sharedWhisker_stays Q j p
    · rw [endWhisker_true]
      exact path_stays_trans (sharedWhisker_stays Q j p) (nativeLeft_stays Q j)
  unfold sharedPhaseLoop sharedPhaseLoopU
  rw [Path.map_trans,Path.map_trans,← Path.map_symm]
  exact path_stays_trans ht (path_stays_trans (endLoop_stays Q j e l) (path_stays_symm ht)) u

variable (k : Kinks Q) (p : OutsidePoint Q)

def liftLoopToU (l : Path (sharedPoint Q p) (sharedPoint Q p))
    (h : ∀ u, l u ∈ roofU Q k) :
    Path (outsideInU Q k p) (outsideInU Q k p) where
  toFun u := ⟨l u,h u⟩
  continuous_toFun := l.continuous.subtype_mk _
  source' := Subtype.ext l.source
  target' := Subtype.ext l.target

def loopCoefficient (l : Path (sharedPoint Q p) (sharedPoint Q p))
    (h : ∀ u, l u ∈ roofU Q k) : A Q k :=
  (forgetVertex (pL Q k false)).symm
    (pull (sharedWhiskerU Q k p).symm (loopClass (liftLoopToU Q k p l h)))

theorem loopInU_word (l : Path (sharedPoint Q p) (sharedPoint Q p))
    (h : ∀ u, l u ∈ roofU Q k) :
    commonPresentation Q k p (loopClass l) =
      leftWord (leftEndMap Q k true) (rightRelator Q k) (loopCoefficient Q k p l h) := by
  let c := loopCoefficient Q k p l h
  have hc : forgetVertex (pL Q k false) c =
      pull (sharedWhiskerU Q k p).symm (loopClass (liftLoopToU Q k p l h)) :=
    (forgetVertex (pL Q k false)).apply_symm_apply _
  have hu : loopClass (liftLoopToU Q k p l h) =
      pull (sharedWhiskerU Q k p) (forgetVertex (pL Q k false) c) := by
    rw [hc,pull_symm']
  have hv := congrArg (FundamentalGroup.map (includeU Q k) (outsideInU Q k p)) hu
  have hm : FundamentalGroup.map (includeU Q k) (outsideInU Q k p)
      (loopClass (liftLoopToU Q k p l h)) = loopClass l := by
    change loopClass ((liftLoopToU Q k p l h).map (includeU Q k).continuous) = _
    congr 1
  rw [hm,pull_map] at hv
  change loopClass l = pull (sharedWhisker Q k p)
    (forgetVertex (pX Q k false) (ambientLeft Q k c)) at hv
  rw [hv,commonPresentation_pull]
  change wordsRead Q k
    ((forgetVertex (pX Q k false)).symm (forgetVertex (pX Q k false) (ambientLeft Q k c))) = _
  rw [MulEquiv.symm_apply_apply]
  exact DFunLike.congr_fun (wordsRead_left Q k) c

theorem otherStable_is_leftWord (hne : j ≠ k) :
    crossPortWords Q k p j (stableWord (leftEndMap Q j true) (rightRelator Q j)) =
      leftWord (leftEndMap Q k true) (rightRelator Q k)
        (loopCoefficient Q k p (sharedReturnPath Q j p)
          (fun u => markedSupport_subset_otherU Q j k hne (otherReturn_stays Q j p u))) := by
  rw [← crossPort_stable_word]
  exact loopInU_word Q k p _ _

theorem otherPhase_is_leftWord (hne : j ≠ k) (e : Bool) (l : PhaseLoop Q j e) :
    crossPortWords Q k p j (phaseLeftWord Q j e l) =
      leftWord (leftEndMap Q k true) (rightRelator Q k)
        (loopCoefficient Q k p (sharedPhaseLoop Q j p e l)
          (fun u => markedSupport_subset_otherU Q j k hne (otherPhase_stays Q j p e l u))) := by
  rw [← crossPort_phase_word]
  exact loopInU_word Q k p _ _

end Poincare4D.B7Shared
