import ConnellyPeakedCutoffs
import ConnellyFiberPush

noncomputable section
set_option autoImplicit false
open Set Function Topology Finset

namespace Poincare4D.ConnellyFiniteCoverLowering
open ConnellyFiberPush

variable {B ι : Type*} [TopologicalSpace B]

/-- The actual sequence used by finite collar pushing: initial depth is zero
and each step uses the SAME affine bottom `lowered` as `epigraphHomeomorph`. -/
def depth (l : ℕ→C(B,ℝ)) : ℕ→C(B,ℝ) :=
  Nat.rec 0 (fun k previous=>(1-l k)*previous-l k)

@[simp] theorem depth_zero (l : ℕ→C(B,ℝ)) (b : B) : depth l 0 b=0 := rfl

theorem depth_succ (l : ℕ→C(B,ℝ)) (k : ℕ) (b : B) :
    depth l (k+1) b=lowered (depth l k b) (l k b) := rfl

theorem continuous_depth (l : ℕ→C(B,ℝ)) (k : ℕ) :
    Continuous (depth l k : B→ℝ) := (depth l k).continuous

theorem depth_mem (l : ℕ→C(B,ℝ))
    (hl : ∀k b,l k b∈Icc (0:ℝ) 1) (k : ℕ) (b : B) :
    depth l k b∈Icc (-1:ℝ) 0 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [depth_succ]
    exact lowered_mem _ _ ih (hl k b)

theorem depth_succ_le (l : ℕ→C(B,ℝ))
    (hl : ∀k b,l k b∈Icc (0:ℝ) 1) (k : ℕ) (b : B) :
    depth l (k+1) b≤depth l k b := by
  rw [depth_succ]
  exact lowered_le _ _ (depth_mem l hl k b).1 (hl k b).1

theorem depth_antitone (l : ℕ→C(B,ℝ))
    (hl : ∀k b,l k b∈Icc (0:ℝ) 1) (b : B) :
    Antitone (fun k=>depth l k b) := by
  exact antitone_nat_of_succ_le (fun k=>depth_succ_le l hl k b)

/-- Hitting depth -1 is absorbing; later cutoffs cannot undo an earlier patch.
This assertion does not require any positivity or range assumption. -/
theorem depth_bottom_persists (l : ℕ→C(B,ℝ)) (b : B) (k m : ℕ)
    (hk : depth l k b= -1) (hkm : k≤m) : depth l m b= -1 := by
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le hkm
  clear hkm
  induction d with
  | zero => simpa using hk
  | succ d ih =>
    rw [Nat.add_succ,depth_succ,ih,lowered_bottom]

theorem depth_bottom_of_hit (l : ℕ→C(B,ℝ)) (b : B) (k n : ℕ)
    (hk : k<n) (hhit : l k b=1) : depth l n b= -1 := by
  apply depth_bottom_persists l b (k+1) n
  · rw [depth_succ,hhit,lowered_one]
  · exact Nat.succ_le_of_lt hk

/-- An independent exact polynomial identity for the REAL recursive depth,
not a replacement definition assuming the terminal value. -/
theorem depth_add_one_eq_prod (l : ℕ→C(B,ℝ)) (n : ℕ) (b : B) :
    depth l n b+1=∏k∈range n,(1-l k b) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [prod_range_succ,←ih,depth_succ]
    dsimp [lowered]
    ring

/-- Every recursive depth is an actual continuous map to the closed interval
[-1,0], so it is immediately usable as an expanded-region record's depth. -/
def boundedDepth (l : ℕ→C(B,ℝ))
    (hl : ∀k b,l k b∈Icc (0:ℝ) 1) (k : ℕ) : C(B,Icc (-1:ℝ) 0) where
  toFun b := ⟨depth l k b,depth_mem l hl k b⟩
  continuous_toFun := (continuous_depth l k).subtype_mk _

/-- Extend the actual finite patch list by zero, without choosing any further
patch or changing the order. Subsequent zero pushes are the identity. -/
def extendCutoffs {n : ℕ} (l : Fin n→C(B,ℝ)) (k : ℕ) : C(B,ℝ) :=
  if h : k<n then l ⟨k,h⟩ else 0

@[simp] theorem extendCutoffs_of_lt {n : ℕ} (l : Fin n→C(B,ℝ))
    (k : ℕ) (hk : k<n) : extendCutoffs l k=l ⟨k,hk⟩ := by
  simp [extendCutoffs,hk]

theorem extendCutoffs_of_ge {n : ℕ} (l : Fin n→C(B,ℝ))
    (k : ℕ) (hk : n≤k) : extendCutoffs l k=0 := by
  simp [extendCutoffs,not_lt.mpr hk]

theorem extendCutoffs_mem {n : ℕ} (l : Fin n→C(B,ℝ))
    (hl : ∀i b,l i b∈Icc (0:ℝ) 1) (k : ℕ) (b : B) :
    extendCutoffs l k b∈Icc (0:ℝ) 1 := by
  by_cases hk : k<n
  · rw [extendCutoffs_of_lt l k hk]
    exact hl _ b
  · rw [extendCutoffs_of_ge l k (Nat.le_of_not_gt hk)]
    simp

def finiteDepth {n : ℕ} (l : Fin n→C(B,ℝ)) (k : ℕ) : C(B,ℝ) :=
  depth (extendCutoffs l) k

@[simp] theorem finiteDepth_zero {n : ℕ} (l : Fin n→C(B,ℝ)) (b : B) :
    finiteDepth l 0 b=0 := rfl

theorem finiteDepth_succ_of_lt {n : ℕ} (l : Fin n→C(B,ℝ))
    (k : ℕ) (hk : k<n) (b : B) :
    finiteDepth l (k+1) b=lowered (finiteDepth l k b) (l ⟨k,hk⟩ b) := by
  rw [finiteDepth,depth_succ,extendCutoffs_of_lt l k hk]
  rfl

theorem finiteDepth_succ_of_ge {n : ℕ} (l : Fin n→C(B,ℝ))
    (k : ℕ) (hk : n≤k) (b : B) : finiteDepth l (k+1) b=finiteDepth l k b := by
  change lowered (depth (extendCutoffs l) k b) (extendCutoffs l k b)=_
  rw [extendCutoffs_of_ge l k hk]
  exact lowered_zero _

theorem finiteDepth_mem {n : ℕ} (l : Fin n→C(B,ℝ))
    (hl : ∀i b,l i b∈Icc (0:ℝ) 1) (k : ℕ) (b : B) :
    finiteDepth l k b∈Icc (-1:ℝ) 0 := depth_mem _ (extendCutoffs_mem l hl) k b

theorem finiteDepth_antitone {n : ℕ} (l : Fin n→C(B,ℝ))
    (hl : ∀i b,l i b∈Icc (0:ℝ) 1) (b : B) :
    Antitone (fun k=>finiteDepth l k b) := depth_antitone _ (extendCutoffs_mem l hl) b

theorem finiteDepth_terminal {n : ℕ} (l : Fin n→C(B,ℝ))
    (hp : ∀b,∃i,l i b=1) (b : B) : finiteDepth l n b= -1 := by
  obtain ⟨i,hi⟩ := hp b
  apply depth_bottom_of_hit (extendCutoffs l) b i.val n i.isLt
  rw [extendCutoffs_of_lt l i.val i.isLt]
  exact hi

theorem finiteDepth_after_terminal {n : ℕ} (l : Fin n→C(B,ℝ))
    (hp : ∀b,∃i,l i b=1) (k : ℕ) (hk : n≤k) (b : B) :
    finiteDepth l k b= -1 :=
  depth_bottom_persists (extendCutoffs l) b n k (finiteDepth_terminal l hp b) hk

/-- Interval-valued version for the actual expanded-region induction record. -/
def finiteBoundedDepth {n : ℕ} (l : Fin n→C(B,ℝ))
    (hl : ∀i b,l i b∈Icc (0:ℝ) 1) (k : ℕ) : C(B,Icc (-1:ℝ) 0) :=
  boundedDepth (extendCutoffs l) (extendCutoffs_mem l hl) k

@[simp] theorem finiteBoundedDepth_val {n : ℕ} (l : Fin n→C(B,ℝ))
    (hl : ∀i b,l i b∈Icc (0:ℝ) 1) (k : ℕ) (b : B) :
    (finiteBoundedDepth l hl k b : ℝ)=finiteDepth l k b := rfl

def bottomDepth : C(B,Icc (-1:ℝ) 0) :=
  ContinuousMap.const B ⟨-1,by constructor <;> norm_num⟩

theorem finiteBoundedDepth_terminal {n : ℕ} (l : Fin n→C(B,ℝ))
    (hl : ∀i b,l i b∈Icc (0:ℝ) 1) (hp : ∀b,∃i,l i b=1) :
    finiteBoundedDepth l hl n=bottomDepth := by
  ext b
  exact finiteDepth_terminal l hp b

/-- Final producer: an actual compact open cover supplies actual finite
cutoffs and their continuous, bounded, descending recursive depths, whose
terminal value is DERIVED to be -1. No terminal-height hypothesis is added. -/
theorem exists_compact_cover_lowering [CompactSpace B] [T2Space B]
    (U : ι→Set B) (ho : ∀i,IsOpen (U i)) (hc : ∀b,∃i,b∈U i) :
    ∃n : ℕ, ∃idx : Fin n→ι, ∃l : Fin n→C(B,ℝ),
      (∀i,tsupport (l i) ⊆ U (idx i)) ∧
      (∀i b,l i b∈Icc (0:ℝ) 1) ∧
      (∀b,∃i,l i b=1) ∧
      (∀k b,finiteDepth l k b∈Icc (-1:ℝ) 0) ∧
      (∀b,Antitone (fun k=>finiteDepth l k b)) ∧
      (∀b,finiteDepth l n b= -1) := by
  obtain ⟨n,idx,l,hs,hr,hp,hn⟩ := exists_finite_peaked_cutoffs U ho hc
  exact ⟨n,idx,l,hs,hr,hp,finiteDepth_mem l hr,finiteDepth_antitone l hr,
    finiteDepth_terminal l hp⟩

end Poincare4D.ConnellyFiniteCoverLowering
