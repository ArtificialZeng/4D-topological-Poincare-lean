import Poincare4D.GlobalPlumbingBoundaryDefs
import Poincare4D.GlobalPlumbingCollar

/-! An actual continuous radial height on the compact plumbing quotient.
Its zero set is the actual global core; off the retained outer collar its
unit level is the actual lateral boundary. These are height and homotopy
identities, not an assumed collar or inverse theorem. -/

noncomputable section

namespace Poincare4D.GlobalPlumbingInwardHeight

open Set Metric Topology ContinuousMap unitInterval
open DifferentialGeometry.Topology
open GlobalSelfPlumbing GlobalPlumbingBoundaryDefs

def localHeight (negative : Bool) (p : LocalPatch negative) : ℝ :=
  min ‖(KinkyPlumbing.closedRealization negative (by norm_num : normalRadius ≤ portRadius) p).1‖
    ‖(KinkyPlumbing.closedRealization negative (by norm_num : normalRadius ≤ portRadius) p).2‖ / normalRadius

def outsideHeight (p : Outside) : ℝ := ‖(p.2:Plane)‖ / normalRadius

theorem continuous_localHeight (negative : Bool) : Continuous (localHeight negative) := by
  have hc : Continuous (KinkyPlumbing.closedRealization negative
      (by norm_num : normalRadius ≤ portRadius)) :=
    continuous_subtype_val.comp
      (KinkyPlumbing.closedPlumbingHomeomorph negative (by norm_num)).continuous
  exact ((continuous_fst.comp hc).norm.min (continuous_snd.comp hc).norm).div_const normalRadius

theorem continuous_outsideHeight : Continuous outsideHeight :=
  (continuous_subtype_val.comp continuous_snd).norm.div_const normalRadius

theorem localHeight_port (negative : Bool) (a : Ports) :
    localHeight negative (localPorts negative a) = outsideHeight (outsidePorts a) := by
  have hn := mem_closedBall_zero_iff.mp a.2.2.2
  have hR : ‖(a.2.2:Plane)‖ ≤ portRadius := hn.trans (by norm_num [normalRadius,portRadius])
  unfold localHeight
  rw [GlobalPlumbingCore.localPorts_realization]
  rcases a with ⟨b,z,w⟩
  cases b
  · change min ‖(z:Plane)‖ ‖(w:Plane)‖ / normalRadius = _
    rw [mem_sphere_zero_iff_norm.mp z.2,min_eq_right hR]
    rfl
  · simp only [ite_true,KinkyPlumbing.signedSwap_apply,KinkyPlumbing.norm_planeTwist]
    rw [mem_sphere_zero_iff_norm.mp z.2,min_eq_left hR]
    rfl

def heightRep (negative : Bool) : LocalPatch negative ⊕ Outside → ℝ :=
  Sum.elim (localHeight negative) outsideHeight

theorem heightRep_rel (negative : Bool) (x y : LocalPatch negative ⊕ Outside)
    (h : adjunctionRel (localPorts negative) outsidePorts x y) :
    heightRep negative x = heightRep negative y := by
  rcases h with ⟨a,⟨rfl,rfl⟩ | ⟨rfl,rfl⟩⟩
  · exact localHeight_port negative a
  · exact (localHeight_port negative a).symm

def height (negative : Bool) : Space negative → ℝ :=
  Quot.lift (heightRep negative) (heightRep_rel negative)

theorem continuous_height (negative : Bool) : Continuous (height negative) :=
  continuous_adjunction_lift (localPorts negative) outsidePorts (heightRep_rel negative)
    ((continuous_localHeight negative).sumElim continuous_outsideHeight)

@[simp] theorem height_local (negative : Bool) (p : LocalPatch negative) :
    height negative (localInclusion negative p) = localHeight negative p := rfl

@[simp] theorem height_outside (negative : Bool) (p : Outside) :
    height negative (outsideInclusion negative p) = outsideHeight p := rfl

theorem localHeight_nonneg (negative : Bool) (p : LocalPatch negative) : 0 ≤ localHeight negative p :=
  div_nonneg (le_min (norm_nonneg _) (norm_nonneg _)) (by norm_num [normalRadius])

theorem localHeight_le_one (negative : Bool) (p : LocalPatch negative) : localHeight negative p ≤ 1 := by
  apply (div_le_one (by norm_num [normalRadius] : 0 < normalRadius)).mpr
  have hp := (KinkyPlumbing.closedPlumbingHomeomorph negative
    (by norm_num : normalRadius ≤ portRadius) p).2
  rcases hp with hp | hp
  · exact (min_le_right _ _).trans hp.2
  · exact (min_le_left _ _).trans hp.1

theorem height_nonneg (negative : Bool) (p : Space negative) : 0 ≤ height negative p := by
  induction p using Quot.ind with
  | mk p =>
    cases p with
    | inl p => exact localHeight_nonneg negative p
    | inr p => exact div_nonneg (norm_nonneg _) (by norm_num [normalRadius])

theorem height_le_one (negative : Bool) (p : Space negative) : height negative p ≤ 1 := by
  induction p using Quot.ind with
  | mk p =>
    cases p with
    | inl p => exact localHeight_le_one negative p
    | inr p =>
      exact (div_le_one (by norm_num [normalRadius] : 0 < normalRadius)).mpr
        (mem_closedBall_zero_iff.mp p.2.2)

theorem localHeight_eq_zero_iff (negative : Bool) (p : LocalPatch negative) :
    localHeight negative p = 0 ↔ p ∈ GlobalPlumbingCore.localAxes negative := by
  let q := KinkyPlumbing.closedRealization negative (by norm_num : normalRadius ≤ portRadius) p
  change min ‖q.1‖ ‖q.2‖ / normalRadius = 0 ↔ q.1 = 0 ∨ q.2 = 0
  rw [div_eq_zero_iff]
  simp only [show normalRadius ≠ 0 by norm_num [normalRadius],or_false]
  constructor
  · intro h
    rcases le_total ‖q.1‖ ‖q.2‖ with hq | hq
    · exact Or.inl (norm_eq_zero.mp ((min_eq_left hq).symm.trans h))
    · exact Or.inr (norm_eq_zero.mp ((min_eq_right hq).symm.trans h))
  · rintro (h | h)
    · rw [h,norm_zero,min_eq_left (norm_nonneg _)]
    · rw [h,norm_zero,min_eq_right (norm_nonneg _)]

theorem outsideHeight_eq_zero_iff (p : Outside) :
    outsideHeight p = 0 ↔ p ∈ GlobalPlumbingCore.outsideZero := by
  change ‖(p.2:Plane)‖ / normalRadius = 0 ↔ (p.2:Plane) = 0
  simp

/-- The zero level is exactly the image of the actual global singular disk. -/
theorem height_eq_zero_iff (negative : Bool) (p : Space negative) :
    height negative p = 0 ↔ p ∈ range (GlobalPlumbingCore.core negative) := by
  rw [GlobalPlumbingCore.range_core]
  constructor
  · intro h
    induction p using Quot.ind with
    | mk p =>
      cases p with
      | inl p => exact Or.inr ⟨p,(localHeight_eq_zero_iff negative p).mp h,rfl⟩
      | inr p => exact Or.inl ⟨p,(outsideHeight_eq_zero_iff p).mp h,rfl⟩
  · rintro (⟨p,hp,rfl⟩ | ⟨p,hp,rfl⟩)
    · exact (outsideHeight_eq_zero_iff p).mpr hp
    · exact (localHeight_eq_zero_iff negative p).mpr hp

theorem height_pos_iff (negative : Bool) (p : Space negative) :
    0 < height negative p ↔ p ∉ range (GlobalPlumbingCore.core negative) := by
  constructor
  · intro h hp
    have hz := (height_eq_zero_iff negative p).mpr hp
    linarith
  · intro hp
    exact lt_of_le_of_ne (height_nonneg negative p)
      (Ne.symm (fun h => hp ((height_eq_zero_iff negative p).mp h)))

theorem local_not_mem_collar (negative : Bool) (p : LocalPatch negative) :
    localInclusion negative p ∉ range (GlobalPlumbingCollar.collar negative) := by
  intro h
  exact Set.disjoint_left.mp (GlobalPlumbingCollar.disjoint_collar_localInclusion negative) h ⟨p,rfl⟩

/-- The retained compact collar is recognized exactly by the outside base
radius, including its inner face of radius 2. -/
theorem outside_mem_collar_iff (negative : Bool) (p : Outside) :
    outsideInclusion negative p ∈ range (GlobalPlumbingCollar.collar negative) ↔ 2 ≤ ‖(p.1:Plane)‖ := by
  constructor
  · rintro ⟨⟨q,t⟩,h⟩
    have he := (isClosedEmbedding_outsideInclusion negative).injective h
    have hn := congrArg (fun p : Outside => ‖(p.1:Plane)‖) he
    change ‖GlobalPlumbingCollar.collarBase q.1 t‖ = ‖(p.1:Plane)‖ at hn
    rw [GlobalPlumbingCollar.norm_collarBase] at hn
    linarith [t.2.2]
  · intro hlo
    let n := ‖(p.1:Plane)‖
    have hhi : n ≤ 3 := mem_closedBall_zero_iff.mp p.1.2.1
    have hn : 0 < n := by dsimp [n]; linarith
    let z : sphere (0:Plane) 3 := ⟨(3/n) • (p.1:Plane),by
      rw [mem_sphere_zero_iff_norm,norm_smul,Real.norm_eq_abs,abs_of_pos (div_pos (by norm_num) hn)]
      exact div_mul_cancel₀ 3 hn.ne'⟩
    let t : I := ⟨3-n,by constructor <;> dsimp [n] at * <;> linarith⟩
    refine ⟨((z,p.2),t),congrArg (outsideInclusion negative) ?_⟩
    apply Prod.ext
    · apply Subtype.ext
      change (1-(3-n)/3) • ((3/n) • (p.1:Plane)) = (p.1:Plane)
      rw [smul_smul]
      have hs : (1-(3-n)/3)*(3/n) = 1 := by field_simp; ring
      rw [hs,one_smul]
    · rfl

def sideBoundary (negative : Bool) : Set (Space negative) :=
  boundarySet negative \ range (GlobalPlumbingCollar.collar negative)

def offCoreAndCollar (negative : Bool) : Set (Space negative) :=
  (range (GlobalPlumbingCore.core negative) ∪ range (GlobalPlumbingCollar.collar negative))ᶜ

theorem isOpen_offCoreAndCollar (negative : Bool) : IsOpen (offCoreAndCollar negative) :=
  ((GlobalPlumbingCore.isCompact_core_image negative).isClosed.union
    (GlobalPlumbingCollar.isClosedEmbedding_collar negative).isClosed_range).isOpen_compl

theorem height_sideBoundary (negative : Bool) (p : Space negative) (hp : p ∈ sideBoundary negative) :
    height negative p = 1 := by
  induction p using Quot.ind with
  | mk p =>
    cases p with
    | inl p =>
      have hb := (localInclusion_mem_iff negative p).mp hp.1
      change ¬ (_ < normalRadius ∨ _ < normalRadius) at hb
      have hn : normalRadius ≤ min
          ‖(KinkyPlumbing.closedRealization negative (by norm_num : normalRadius ≤ portRadius) p).1‖
          ‖(KinkyPlumbing.closedRealization negative (by norm_num : normalRadius ≤ portRadius) p).2‖ :=
        le_min (le_of_not_gt (fun h => hb (Or.inl h))) (le_of_not_gt (fun h => hb (Or.inr h)))
      apply le_antisymm (height_le_one negative _)
      exact (one_le_div (by norm_num [normalRadius] : 0 < normalRadius)).mpr hn
    | inr p =>
      have hbase : ‖(p.1:Plane)‖ < 2 := lt_of_not_ge
        (fun h => hp.2 ((outside_mem_collar_iff negative p).mpr h))
      have hb := (outsideInclusion_mem_iff negative p).mp hp.1
      change ¬ (‖(p.1:Plane)‖ < 3 ∧ ‖(p.2:Plane)‖ < normalRadius) at hb
      have hn : normalRadius ≤ ‖(p.2:Plane)‖ := le_of_not_gt
        (fun h => hb ⟨hbase.trans (by norm_num),h⟩)
      apply le_antisymm (height_le_one negative _)
      exact (one_le_div (by norm_num [normalRadius] : 0 < normalRadius)).mpr hn

theorem height_mem_offCoreAndCollar (negative : Bool) (p : Space negative)
    (hp : p ∈ offCoreAndCollar negative) : height negative p ∈ Ioc 0 1 :=
  ⟨(height_pos_iff negative p).mpr (fun h => hp (Or.inl h)),height_le_one negative p⟩

def inverseTime (negative : Bool) (p : Space negative) : ℝ := 1-height negative p

theorem continuous_inverseTime (negative : Bool) : Continuous (inverseTime negative) :=
  continuous_const.sub (continuous_height negative)

theorem inverseTime_mem (negative : Bool) (p : Space negative) (hp : p ∈ offCoreAndCollar negative) :
    inverseTime negative p ∈ Ico 0 1 := by
  have h := height_mem_offCoreAndCollar negative p hp
  exact ⟨sub_nonneg.mpr h.2,sub_lt_self 1 h.1⟩

theorem norm_homotopy_first (C : ℝ) (t : I) (p : Ambient) :
    ‖(LocalPlumbingRetraction.homotopyAmbient C (t,p)).1‖ =
      ((1-(t:ℝ))+(t:ℝ)*LocalPlumbingRetraction.coefficient C ‖p.1‖ ‖p.2‖)*‖p.1‖ := by
  have hs : 0 ≤ (1-(t:ℝ))+(t:ℝ)*LocalPlumbingRetraction.coefficient C ‖p.1‖ ‖p.2‖ :=
    add_nonneg (sub_nonneg.mpr t.2.2)
      (mul_nonneg t.2.1 (LocalPlumbingRetraction.coefficient_nonneg _ _ _))
  rw [LocalPlumbingRetraction.homotopyAmbient,AffineMap.lineMap_apply_module]
  change ‖(1-(t:ℝ)) • p.1+(t:ℝ) • (LocalPlumbingRetraction.coefficient C ‖p.1‖ ‖p.2‖ • p.1)‖ = _
  rw [smul_smul,← add_smul,norm_smul,Real.norm_eq_abs,abs_of_nonneg hs]

theorem norm_homotopy_second (C : ℝ) (t : I) (p : Ambient) :
    ‖(LocalPlumbingRetraction.homotopyAmbient C (t,p)).2‖ =
      ((1-(t:ℝ))+(t:ℝ)*LocalPlumbingRetraction.coefficient C ‖p.2‖ ‖p.1‖)*‖p.2‖ :=
  norm_homotopy_first C t p.swap

/-- The smaller radial coordinate contracts by exactly 1-t; the other
coordinate can contract at a different rate. -/
theorem min_norm_homotopy (C : ℝ) (hC : 0 ≤ C) (t : I) (p : Ambient) :
    min ‖(LocalPlumbingRetraction.homotopyAmbient C (t,p)).1‖
      ‖(LocalPlumbingRetraction.homotopyAmbient C (t,p)).2‖ =
        (1-(t:ℝ))*min ‖p.1‖ ‖p.2‖ := by
  rw [norm_homotopy_first,norm_homotopy_second]
  rcases le_total ‖p.1‖ ‖p.2‖ with h | h
  · rw [LocalPlumbingRetraction.coefficient_eq_zero hC (norm_nonneg _) h]
    simp only [mul_zero,add_zero]
    have hs : 0 ≤ (t:ℝ)*LocalPlumbingRetraction.coefficient C ‖p.2‖ ‖p.1‖ :=
      mul_nonneg t.2.1 (LocalPlumbingRetraction.coefficient_nonneg _ _ _)
    have hh : (1-(t:ℝ))*‖p.1‖ ≤
        ((1-(t:ℝ))+(t:ℝ)*LocalPlumbingRetraction.coefficient C ‖p.2‖ ‖p.1‖)*‖p.2‖ := by
      have hl := mul_le_mul_of_nonneg_left h (sub_nonneg.mpr t.2.2)
      nlinarith [norm_nonneg p.2]
    rw [min_eq_left hh,min_eq_left h]
  · rw [LocalPlumbingRetraction.coefficient_eq_zero hC (norm_nonneg _) h]
    simp only [mul_zero,add_zero]
    have hs : 0 ≤ (t:ℝ)*LocalPlumbingRetraction.coefficient C ‖p.1‖ ‖p.2‖ :=
      mul_nonneg t.2.1 (LocalPlumbingRetraction.coefficient_nonneg _ _ _)
    have hh : (1-(t:ℝ))*‖p.2‖ ≤
        ((1-(t:ℝ))+(t:ℝ)*LocalPlumbingRetraction.coefficient C ‖p.1‖ ‖p.2‖)*‖p.1‖ := by
      have hl := mul_le_mul_of_nonneg_left h (sub_nonneg.mpr t.2.2)
      nlinarith [norm_nonneg p.1]
    rw [min_eq_right hh,min_eq_right h]

theorem localHeight_homotopy (negative : Bool) (t : I) (p : LocalPatch negative) :
    localHeight negative (GlobalPlumbingRetraction.localHomotopy negative (t,p)) =
      (1-(t:ℝ))*localHeight negative p := by
  unfold localHeight
  rw [GlobalPlumbingInterior.localHomotopy_realization]
  rw [min_norm_homotopy _ (by norm_num [portRadius,normalRadius])]
  ring

theorem outsideHeight_homotopy (t : I) (p : Outside) :
    outsideHeight (GlobalPlumbingRetraction.outsideHomotopy (t,p)) = (1-(t:ℝ))*outsideHeight p := by
  change ‖(1-(t:ℝ)) • (p.2:Plane)‖ / normalRadius = _
  rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr t.2.2)]
  unfold outsideHeight
  ring

/-- An identity for the original actual descended global homotopy. -/
theorem height_homotopy (negative : Bool) (t : I) (p : Space negative) :
    height negative (GlobalPlumbingRetraction.homotopyFun negative (t,p)) =
      (1-(t:ℝ))*height negative p := by
  induction p using Quot.ind with
  | mk p =>
    cases p with
    | inl p => exact localHeight_homotopy negative t p
    | inr p => exact outsideHeight_homotopy t p

/-- Retained-collar membership is preserved in both directions; this uses
the exact outside base radius, not merely forward invariance of a set. -/
theorem homotopy_mem_collar_iff (negative : Bool) (t : I) (p : Space negative) :
    GlobalPlumbingRetraction.homotopyFun negative (t,p) ∈ range (GlobalPlumbingCollar.collar negative) ↔
      p ∈ range (GlobalPlumbingCollar.collar negative) := by
  induction p using Quot.ind with
  | mk p =>
    cases p with
    | inl p =>
      exact iff_of_false
        (local_not_mem_collar negative (GlobalPlumbingRetraction.localHomotopy negative (t,p)))
        (local_not_mem_collar negative p)
    | inr p =>
      change outsideInclusion negative (GlobalPlumbingRetraction.outsideHomotopy (t,p)) ∈ _ ↔
        outsideInclusion negative p ∈ _
      rw [outside_mem_collar_iff,outside_mem_collar_iff]
      rfl

theorem sideBoundary_subset_offCoreAndCollar (negative : Bool) :
    sideBoundary negative ⊆ offCoreAndCollar negative := by
  intro p hp h
  rcases h with h | h
  · have hz := (height_eq_zero_iff negative p).mpr h
    have ho := height_sideBoundary negative p hp
    linarith
  · exact hp.2 h

theorem homotopy_mem_offCoreAndCollar (negative : Bool) (t : I) (ht : (t:ℝ) < 1)
    (p : Space negative) (hp : p ∈ offCoreAndCollar negative) :
    GlobalPlumbingRetraction.homotopyFun negative (t,p) ∈ offCoreAndCollar negative := by
  intro h
  rcases h with hcore | hcollar
  · have hz := (height_eq_zero_iff negative _).mpr hcore
    have hm := height_homotopy negative t p
    have hpos := mul_pos (sub_pos.mpr ht) (height_mem_offCoreAndCollar negative p hp).1
    linarith
  · exact hp (Or.inr ((homotopy_mem_collar_iff negative t p).mp hcollar))

theorem inverseTime_homotopy_sideBoundary (negative : Bool) (t : I) (p : Space negative)
    (hp : p ∈ sideBoundary negative) :
    inverseTime negative (GlobalPlumbingRetraction.homotopyFun negative (t,p)) = (t:ℝ) := by
  rw [inverseTime,height_homotopy,height_sideBoundary negative p hp]
  ring

end Poincare4D.GlobalPlumbingInwardHeight
