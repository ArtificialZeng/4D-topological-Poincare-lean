import Submission.P4D.Port436
import Submission.P4D.ParameterBaseChange
import Submission.P4D.ClosedCoverLocalHomeomorph
import Mathlib.Topology.Order.ProjIcc
import Mathlib.Topology.UnitInterval

set_option autoImplicit true
set_option maxHeartbeats 8000000

noncomputable section


noncomputable section
set_option autoImplicit false
open Set Topology Function
open scoped ContinuousMap

namespace LashofRegularTimePasting

abbrev I := unitInterval

/-- The two clamped time maps are continuous on the whole interval, including
the seam. Their restrictions below are the literal affine time changes. -/
def leftTime (c : ℝ) : C(I,I) :=
  ⟨fun t => Set.projIcc 0 1 zero_le_one ((t : ℝ) / c),
    continuous_projIcc.comp (continuous_subtype_val.div_const c)⟩

def rightTime (c : ℝ) : C(I,I) :=
  ⟨fun t => Set.projIcc 0 1 zero_le_one (((t : ℝ) - c) / (1-c)),
    continuous_projIcc.comp ((continuous_subtype_val.sub continuous_const).div_const (1-c))⟩

theorem leftTime_coe_of_le {c : ℝ} (hc : 0 < c) (t : I) (ht : (t : ℝ) ≤ c) :
    (leftTime c t : ℝ) = (t : ℝ) / c := by
  change (Set.projIcc 0 1 zero_le_one ((t : ℝ) / c) : ℝ) = _
  rw [Set.projIcc_of_mem zero_le_one
    ⟨div_nonneg t.property.1 hc.le,(div_le_one hc).mpr ht⟩]

theorem rightTime_coe_of_ge {c : ℝ} (hc : c < 1) (t : I) (ht : c ≤ (t : ℝ)) :
    (rightTime c t : ℝ) = ((t : ℝ)-c)/(1-c) := by
  change (Set.projIcc 0 1 zero_le_one (((t : ℝ)-c)/(1-c)) : ℝ) = _
  rw [Set.projIcc_of_mem zero_le_one
    ⟨div_nonneg (sub_nonneg.mpr ht) (sub_pos.mpr hc).le,
      (div_le_one (sub_pos.mpr hc)).mpr (sub_le_sub_right t.property.2 c)⟩]

private theorem times_at_cut {c : ℝ} (hc0 : 0 < c) (hc1 : c < 1)
    (t : I) (ht : (t : ℝ) = c) : leftTime c t = 1 ∧ rightTime c t = 0 := by
  constructor <;> apply Subtype.ext
  · rw [leftTime_coe_of_le hc0 t ht.le,ht,div_self hc0.ne']
    rfl
  · rw [rightTime_coe_of_ge hc1 t ht.ge,ht,sub_self,zero_div]
    rfl

variable {P M Q : Type*} [TopologicalSpace P] [TopologicalSpace M] [TopologicalSpace Q]

private def timeCarrier (S : Set I) (X : Type*) : Set ((P × I) × X) :=
  {z | z.1.2 ∈ S}

private def timeSubsetHomeomorph (S : Set I) (X : Type*) [TopologicalSpace X] :
    timeCarrier (P := P) S X ≃ₜ ((P × S) × X) where
  toFun z := ((z.val.1.1,⟨z.val.1.2,z.property⟩),z.val.2)
  invFun z := ⟨((z.1.1,z.1.2.val),z.2),z.1.2.property⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun :=
    ((continuous_subtype_val.fst.fst).prodMk
      (continuous_subtype_val.fst.snd.subtype_mk _)).prodMk continuous_subtype_val.snd
  continuous_invFun :=
    (((continuous_fst.fst).prodMk continuous_fst.snd.subtype_val).prodMk
      continuous_snd).subtype_mk _

private theorem regular_time_piece (f : LashofHandleContract.RegularFamily (P × I) M Q)
    (S : Set I) (r : C(I,I)) :
    IsLocalHomeomorph (fun z : timeCarrier (P := P) S M =>
      (⟨(z.val.1,f.eval ((z.val.1.1,r z.val.1.2),z.val.2)),z.property⟩ :
        timeCarrier (P := P) S Q)) := by
  let a : C(P × S,P × I) :=
    ⟨fun z => (z.1,r z.2.val),continuous_fst.prodMk
      (r.continuous.comp continuous_snd.subtype_val)⟩
  have h := (timeSubsetHomeomorph (P := P) S Q).symm.isLocalHomeomorph.comp
    ((f.reparam a).regular.comp (timeSubsetHomeomorph (P := P) S M).isLocalHomeomorph)
  exact h

private def pastedEval (f g : LashofHandleContract.RegularFamily (P × I) M Q)
    (c : ℝ) (hc0 : 0 < c) (hc1 : c < 1)
    (hjoin : ∀ p x, f.eval ((p,1),x) = g.eval ((p,0),x)) : C((P × I) × M,Q) := by
  let F : C((P × I) × M,Q) :=
    ⟨fun z => f.eval ((z.1.1,leftTime c z.1.2),z.2),
      f.eval.continuous.comp ((continuous_fst.fst.prodMk
        ((leftTime c).continuous.comp continuous_fst.snd)).prodMk continuous_snd)⟩
  let G : C((P × I) × M,Q) :=
    ⟨fun z => g.eval ((z.1.1,rightTime c z.1.2),z.2),
      g.eval.continuous.comp ((continuous_fst.fst.prodMk
        ((rightTime c).continuous.comp continuous_fst.snd)).prodMk continuous_snd)⟩
  refine ⟨fun z => if (z.1.2 : ℝ) ≤ c then F z else G z,?_⟩
  apply F.continuous.if_le G.continuous continuous_fst.snd.subtype_val continuous_const
  intro z hz
  obtain ⟨hl,hr⟩ := times_at_cut hc0 hc1 z.1.2 hz
  change f.eval ((z.1.1,leftTime c z.1.2),z.2) =
    g.eval ((z.1.1,rightTime c z.1.2),z.2)
  rw [hl,hr,hjoin]

private theorem pastedEval_of_le
    (f g : LashofHandleContract.RegularFamily (P × I) M Q)
    (c : ℝ) (hc0 : 0 < c) (hc1 : c < 1) (hjoin) (p : P) (t : I) (x : M)
    (ht : (t : ℝ) ≤ c) :
    pastedEval f g c hc0 hc1 hjoin ((p,t),x) = f.eval ((p,leftTime c t),x) := by
  exact ite_eq_left ht

private theorem pastedEval_of_ge
    (f g : LashofHandleContract.RegularFamily (P × I) M Q)
    (c : ℝ) (hc0 : 0 < c) (hc1 : c < 1) (hjoin) (p : P) (t : I) (x : M)
    (ht : c ≤ (t : ℝ)) :
    pastedEval f g c hc0 hc1 hjoin ((p,t),x) = g.eval ((p,rightTime c t),x) := by
  by_cases htc : (t : ℝ) ≤ c
  · obtain ⟨hl,hr⟩ := times_at_cut hc0 hc1 t (le_antisymm htc ht)
    rw [pastedEval_of_le f g c hc0 hc1 hjoin p t x htc,hl,hr,hjoin]
  · exact ite_eq_right htc

private theorem pastedEval_regular
    (f g : LashofHandleContract.RegularFamily (P × I) M Q)
    (c : ℝ) (hc0 : 0 < c) (hc1 : c < 1) (hjoin) :
    IsLocalHomeomorph (fun z : (P × I) × M =>
      (z.1,pastedEval f g c hc0 hc1 hjoin z)) := by
  let F : (P × I) × M → (P × I) × Q :=
    fun z => (z.1,pastedEval f g c hc0 hc1 hjoin z)
  let S : Set I := {t | (t : ℝ) ≤ c}
  let T : Set I := {t | c ≤ (t : ℝ)}
  let K := timeCarrier (P := P) S Q
  let L := timeCarrier (P := P) T Q
  have hK : IsClosed K := isClosed_le continuous_fst.snd.subtype_val continuous_const
  have hL : IsClosed L := isClosed_le continuous_const continuous_fst.snd.subtype_val
  apply localHomeomorph_of_closed_cover F
    (continuous_fst.prodMk (pastedEval f g c hc0 hc1 hjoin).continuous) K L hK hL
    (fun z => le_total (z.1.2 : ℝ) c)
  · have he : preimageRestriction F K =
        (fun z : timeCarrier (P := P) S M =>
          (⟨(z.val.1,f.eval ((z.val.1.1,leftTime c z.val.1.2),z.val.2)),z.property⟩ : K)) := by
      funext z
      apply Subtype.ext
      exact Prod.ext rfl (pastedEval_of_le f g c hc0 hc1 hjoin _ _ _ z.property)
    rw [he]
    exact regular_time_piece f S (leftTime c)
  · have he : preimageRestriction F L =
        (fun z : timeCarrier (P := P) T M =>
          (⟨(z.val.1,g.eval ((z.val.1.1,rightTime c z.val.1.2),z.val.2)),z.property⟩ : L)) := by
      funext z
      apply Subtype.ext
      exact Prod.ext rfl (pastedEval_of_ge f g c hc0 hc1 hjoin _ _ _ z.property)
    rw [he]
    exact regular_time_piece g T (rightTime c)

end LashofRegularTimePasting

namespace LashofHandleContract.RegularFamily

open LashofRegularTimePasting
variable {P M Q : Type*} [TopologicalSpace P] [TopologicalSpace M] [TopologicalSpace Q]

/-- Time concatenation at any genuine interior cut. Total regularity across the
joining face is proved by actual closed-target-cover descent. -/
def concatAt (f g : LashofHandleContract.RegularFamily (P × unitInterval) M Q)
    (c : ℝ) (hc0 : 0 < c) (hc1 : c < 1)
    (hjoin : ∀ p x, f.eval ((p,1),x) = g.eval ((p,0),x)) :
    LashofHandleContract.RegularFamily (P × unitInterval) M Q where
  eval := pastedEval f g c hc0 hc1 hjoin
  regular := pastedEval_regular f g c hc0 hc1 hjoin

theorem concatAt_eval_of_le (f g : LashofHandleContract.RegularFamily (P × unitInterval) M Q)
    (c : ℝ) (hc0 : 0 < c) (hc1 : c < 1) (hjoin) (p : P) (t : unitInterval) (x : M)
    (ht : (t : ℝ) ≤ c) :
    (f.concatAt g c hc0 hc1 hjoin).eval ((p,t),x) =
      f.eval ((p,leftTime c t),x) := pastedEval_of_le f g c hc0 hc1 hjoin p t x ht

theorem concatAt_eval_of_ge (f g : LashofHandleContract.RegularFamily (P × unitInterval) M Q)
    (c : ℝ) (hc0 : 0 < c) (hc1 : c < 1) (hjoin) (p : P) (t : unitInterval) (x : M)
    (ht : c ≤ (t : ℝ)) :
    (f.concatAt g c hc0 hc1 hjoin).eval ((p,t),x) =
      g.eval ((p,rightTime c t),x) := pastedEval_of_ge f g c hc0 hc1 hjoin p t x ht

@[simp] theorem concatAt_zero (f g : LashofHandleContract.RegularFamily (P × unitInterval) M Q)
    (c : ℝ) (hc0 : 0 < c) (hc1 : c < 1) (hjoin) (p : P) (x : M) :
    (f.concatAt g c hc0 hc1 hjoin).eval ((p,0),x) = f.eval ((p,0),x) := by
  rw [concatAt_eval_of_le f g c hc0 hc1 hjoin p 0 x (by exact hc0.le)]
  have hl : leftTime c 0 = 0 := by
    apply Subtype.ext
    rw [leftTime_coe_of_le hc0 0 (by exact hc0.le)]
    simp
  rw [hl]

@[simp] theorem concatAt_one (f g : LashofHandleContract.RegularFamily (P × unitInterval) M Q)
    (c : ℝ) (hc0 : 0 < c) (hc1 : c < 1) (hjoin) (p : P) (x : M) :
    (f.concatAt g c hc0 hc1 hjoin).eval ((p,1),x) = g.eval ((p,1),x) := by
  rw [concatAt_eval_of_ge f g c hc0 hc1 hjoin p 1 x (by exact hc1.le)]
  have hr : rightTime c 1 = 1 := by
    apply Subtype.ext
    rw [rightTime_coe_of_ge hc1 1 (by exact hc1.le)]
    change (1-c)/(1-c) = 1
    exact div_self (sub_pos.mpr hc1).ne'
  rw [hr]

end LashofHandleContract.RegularFamily
