import Poincare4D.GlobalSelfPlumbing
import Poincare4D.LocalPlumbingRetraction
import Poincare4D.GlobalPlumbingCore
import Mathlib.Topology.CompactOpen

/-!
The actual global plumbing quotient strongly retracts onto the union of its
outside zero section and its two local axes. The two actual port formulas
make the local and outside homotopies descend through the quotient.
-/

noncomputable section

namespace Poincare4D.GlobalPlumbingRetraction

open Set Metric Topology ContinuousMap unitInterval
open DifferentialGeometry.Topology
open GlobalSelfPlumbing
open KinkyPlumbing (closedPlumbingHomeomorph closedRealization signedSwap)

abbrev C : ℝ := portRadius / (portRadius - normalRadius)

def normalContraction (t : I) (v : closedBall (0 : Plane) normalRadius) :
    closedBall (0 : Plane) normalRadius :=
  ⟨(1 - (t : ℝ)) • (v : Plane), mem_closedBall_zero_iff.mpr (by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by have := t.2.2; linarith)]
    exact (mul_le_of_le_one_left (norm_nonneg _) (by have := t.2.1; linarith)).trans
      (mem_closedBall_zero_iff.mp v.2))⟩

theorem continuous_normalContraction :
    Continuous (fun p : I × closedBall (0 : Plane) normalRadius => normalContraction p.1 p.2) :=
  (((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).smul
    (continuous_subtype_val.comp continuous_snd)).subtype_mk _)

def portContraction (t : I) (p : Torus) : Torus := (p.1, normalContraction t p.2)

def outsideHomotopy (p : I × Outside) : Outside := (p.2.1, normalContraction p.1 p.2.2)

theorem continuous_outsideHomotopy : Continuous outsideHomotopy :=
  (continuous_fst.comp continuous_snd).prodMk
    (continuous_normalContraction.comp (continuous_fst.prodMk (continuous_snd.comp continuous_snd)))

@[simp] theorem outsideHomotopy_zero (p : Outside) : outsideHomotopy (0, p) = p := by
  apply Prod.ext
  · rfl
  · apply Subtype.ext
    simp [outsideHomotopy, normalContraction]

theorem outsideHomotopy_port (t : I) (p : Ports) :
    outsideHomotopy (t, outsidePorts p) = outsidePorts (p.1, portContraction t p.2) := rfl

private def localSDR := LocalPlumbingRetraction.strongDeformationRetractAxes
  (by norm_num : 0 ≤ normalRadius) (by norm_num : normalRadius < portRadius)

def localHomotopy (negative : Bool) (p : I × LocalPatch negative) : LocalPatch negative :=
  (closedPlumbingHomeomorph negative (by norm_num : normalRadius ≤ portRadius)).symm
    ((localSDR.homotopy) (p.1,
      closedPlumbingHomeomorph negative (by norm_num : normalRadius ≤ portRadius) p.2))

theorem continuous_localHomotopy (negative : Bool) : Continuous (localHomotopy negative) :=
  (closedPlumbingHomeomorph negative (by norm_num : normalRadius ≤ portRadius)).symm.continuous.comp
    (localSDR.homotopy.continuous.comp (continuous_fst.prodMk
      ((closedPlumbingHomeomorph negative (by norm_num : normalRadius ≤ portRadius)).continuous.comp
        continuous_snd)))

@[simp] theorem localHomotopy_zero (negative : Bool) (p : LocalPatch negative) :
    localHomotopy negative (0, p) = p := by
  simp [localHomotopy, localSDR.homotopy.apply_zero]

theorem localHomotopy_left (negative : Bool) (t : I) (p : Torus) :
    localHomotopy negative (t, leftOuter negative p) = leftOuter negative (portContraction t p) := by
  apply (closedPlumbingHomeomorph negative (by norm_num : normalRadius ≤ portRadius)).injective
  rw [localHomotopy, Homeomorph.apply_symm_apply]
  apply Subtype.ext
  change LocalPlumbingRetraction.homotopyAmbient C (t, ((p.1 : Plane), (p.2 : Plane))) =
    ((p.1 : Plane), (1 - (t : ℝ)) • (p.2 : Plane))
  exact LocalPlumbingRetraction.homotopy_outer (by norm_num) (by norm_num) _ _
    (mem_sphere_zero_iff_norm.mp p.1.2) (mem_closedBall_zero_iff.mp p.2.2) t

theorem localHomotopy_right (negative : Bool) (t : I) (p : Torus) :
    localHomotopy negative (t, rightOuter negative p) = rightOuter negative (portContraction t p) := by
  apply (closedPlumbingHomeomorph negative (by norm_num : normalRadius ≤ portRadius)).injective
  rw [localHomotopy, Homeomorph.apply_symm_apply]
  apply Subtype.ext
  change LocalPlumbingRetraction.homotopyAmbient C
    (t, signedSwap negative ((p.1 : Plane), (p.2 : Plane))) =
      signedSwap negative ((p.1 : Plane), (1 - (t : ℝ)) • (p.2 : Plane))
  exact LocalPlumbingRetraction.homotopy_signed_outer (by norm_num) (by norm_num) negative _ _
    (mem_sphere_zero_iff_norm.mp p.1.2) (mem_closedBall_zero_iff.mp p.2.2) t

theorem localHomotopy_port (negative : Bool) (t : I) (p : Ports) :
    localHomotopy negative (t, localPorts negative p) =
      localPorts negative (p.1, portContraction t p.2) := by
  rcases p with ⟨b, p⟩
  cases b
  · exact localHomotopy_left negative t p
  · exact localHomotopy_right negative t p

def outsideZero : Set Outside := {p | (p.2 : Plane) = 0}

def localAxes (negative : Bool) : Set (LocalPatch negative) :=
  {p | (closedRealization negative (by norm_num : normalRadius ≤ portRadius) p).1 = 0 ∨
    (closedRealization negative (by norm_num : normalRadius ≤ portRadius) p).2 = 0}

def coreSet (negative : Bool) : Set (Space negative) :=
  outsideInclusion negative '' outsideZero ∪ localInclusion negative '' localAxes negative

theorem localHomotopy_one_mem_axes (negative : Bool) (p : LocalPatch negative) :
    localHomotopy negative (1, p) ∈ localAxes negative := by
  change (closedPlumbingHomeomorph negative (by norm_num : normalRadius ≤ portRadius)
      (localHomotopy negative (1, p))) ∈ LocalPlumbingRetraction.axisSet normalRadius portRadius
  rw [localHomotopy, Homeomorph.apply_symm_apply, localSDR.homotopy.apply_one]
  exact (localSDR.retraction _).2

theorem localHomotopy_fixed (negative : Bool) (t : I) (p : LocalPatch negative)
    (hp : p ∈ localAxes negative) : localHomotopy negative (t, p) = p := by
  apply (closedPlumbingHomeomorph negative (by norm_num : normalRadius ≤ portRadius)).injective
  rw [localHomotopy, Homeomorph.apply_symm_apply]
  exact localSDR.homotopy.eq_fst t hp

theorem outsideHomotopy_fixed (t : I) (p : Outside) (hp : p ∈ outsideZero) :
    outsideHomotopy (t, p) = p := by
  apply Prod.ext
  · rfl
  · apply Subtype.ext
    change (1 - (t : ℝ)) • (p.2 : Plane) = (p.2 : Plane)
    rw [hp, smul_zero]

private def homotopyRep (negative : Bool) (t : I) : LocalPatch negative ⊕ Outside → Space negative :=
  Sum.elim (fun x => localInclusion negative (localHomotopy negative (t, x)))
    (fun x => outsideInclusion negative (outsideHomotopy (t, x)))

private theorem homotopyRep_rel (negative : Bool) (t : I)
    (x y : LocalPatch negative ⊕ Outside)
    (h : adjunctionRel (localPorts negative) outsidePorts x y) :
    homotopyRep negative t x = homotopyRep negative t y := by
  rcases h with ⟨p, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
  · change localInclusion negative (localHomotopy negative (t, localPorts negative p)) =
      outsideInclusion negative (outsideHomotopy (t, outsidePorts p))
    rw [localHomotopy_port, outsideHomotopy_port]
    exact innerPort_coherence negative (p.1, portContraction t p.2)
  · change outsideInclusion negative (outsideHomotopy (t, outsidePorts p)) =
      localInclusion negative (localHomotopy negative (t, localPorts negative p))
    rw [localHomotopy_port, outsideHomotopy_port]
    exact (innerPort_coherence negative (p.1, portContraction t p.2)).symm

def homotopyFun (negative : Bool) (p : I × Space negative) : Space negative :=
  Quot.lift (homotopyRep negative p.1) (homotopyRep_rel negative p.1) p.2

theorem homotopyFun_continuous (negative : Bool) : Continuous (homotopyFun negative) := by
  apply (isQuotientMap_adjunctionMk (localPorts negative) outsidePorts).continuous_lift_prod_right
  have heq : (fun p : I × (LocalPatch negative ⊕ Outside) => homotopyFun negative
      (p.1, adjunctionMk (localPorts negative) outsidePorts p.2)) =
      (Sum.elim (fun p : I × LocalPatch negative => localInclusion negative (localHomotopy negative p))
        (fun p : I × Outside => outsideInclusion negative (outsideHomotopy p))) ∘
        (Homeomorph.prodSumDistrib (X := I) (Y := LocalPatch negative) (Z := Outside)) := by
    funext p
    rcases p with ⟨t, x | x⟩ <;> rfl
  rw [heq]
  exact (Continuous.sumElim
    ((isClosedEmbedding_localInclusion negative).continuous.comp (continuous_localHomotopy negative))
    ((isClosedEmbedding_outsideInclusion negative).continuous.comp continuous_outsideHomotopy)).comp
      Homeomorph.prodSumDistrib.continuous

@[simp] theorem homotopyFun_local (negative : Bool) (t : I) (p : LocalPatch negative) :
    homotopyFun negative (t, localInclusion negative p) =
      localInclusion negative (localHomotopy negative (t, p)) := rfl

@[simp] theorem homotopyFun_outside (negative : Bool) (t : I) (p : Outside) :
    homotopyFun negative (t, outsideInclusion negative p) =
      outsideInclusion negative (outsideHomotopy (t, p)) := rfl

/-- The retained outer marking has exactly its original base coordinate and
the prescribed normal contraction throughout the actual global homotopy. -/
theorem homotopyFun_outerMark (negative : Bool) (t : I) (p : OuterTorus) :
    homotopyFun negative (t, outerMark negative p) =
      outerMark negative (p.1, normalContraction t p.2) := rfl

@[simp] theorem homotopyFun_zero (negative : Bool) (p : Space negative) :
    homotopyFun negative (0, p) = p := by
  induction p using Quot.ind with
  | mk p =>
    cases p with
    | inl x =>
      change localInclusion negative (localHomotopy negative (0, x)) = localInclusion negative x
      rw [localHomotopy_zero]
    | inr x =>
      change outsideInclusion negative (outsideHomotopy (0, x)) = outsideInclusion negative x
      rw [outsideHomotopy_zero]

theorem homotopyFun_one_mem_core (negative : Bool) (p : Space negative) :
    homotopyFun negative (1, p) ∈ coreSet negative := by
  induction p using Quot.ind with
  | mk p =>
    cases p with
    | inl x => exact Or.inr ⟨_, localHomotopy_one_mem_axes negative x, rfl⟩
    | inr x =>
      refine Or.inl ⟨outsideHomotopy (1, x), ?_, rfl⟩
      change (1 - (1 : ℝ)) • (x.2 : Plane) = 0
      simp

theorem homotopyFun_fixed (negative : Bool) (t : I) (p : Space negative)
    (hp : p ∈ coreSet negative) : homotopyFun negative (t, p) = p := by
  rcases hp with ⟨x, hx, rfl⟩ | ⟨x, hx, rfl⟩
  · rw [homotopyFun_outside, outsideHomotopy_fixed t x hx]
  · rw [homotopyFun_local, localHomotopy_fixed negative t x hx]

/-- The actual global quotient strongly retracts onto its actual zero-section
and axis union, with no supplied global deformation or framing conclusion. -/
def strongDeformationRetractCore (negative : Bool) :
    DifferentialGeometry.Topology.Homotopy.StrongDeformationRetract (coreSet negative) where
  retraction := ⟨fun p => ⟨homotopyFun negative (1, p), homotopyFun_one_mem_core negative p⟩,
    ((homotopyFun_continuous negative).comp (continuous_const.prodMk continuous_id)).subtype_mk _⟩
  homotopy := {
    toHomotopy := {
      toFun := homotopyFun negative
      continuous_toFun := homotopyFun_continuous negative
      map_zero_left := homotopyFun_zero negative
      map_one_left := fun _ => rfl
    }
    prop' := homotopyFun_fixed negative
  }

/-- The geometric zero-section/axes union is exactly the image of the actual
global disk map, so the same actual homotopy retracts onto that marked image. -/
def strongDeformationRetractActualCore (negative : Bool) :
    DifferentialGeometry.Topology.Homotopy.StrongDeformationRetract
      (range (GlobalPlumbingCore.core negative)) := by
  rw [GlobalPlumbingCore.range_core]
  exact strongDeformationRetractCore negative

theorem homotopyFun_actualCore (negative : Bool) (t : I)
    (x : GlobalPlumbingCore.SourceDisk) :
    homotopyFun negative (t, GlobalPlumbingCore.core negative x) = GlobalPlumbingCore.core negative x := by
  apply homotopyFun_fixed negative t
  change GlobalPlumbingCore.core negative x ∈
    outsideInclusion negative '' GlobalPlumbingCore.outsideZero ∪
      localInclusion negative '' GlobalPlumbingCore.localAxes negative
  rw [← GlobalPlumbingCore.range_core]
  exact mem_range_self x

def homotopyEquivActualCore (negative : Bool) :
    Space negative ≃ₕ range (GlobalPlumbingCore.core negative) :=
  (strongDeformationRetractActualCore negative).toHomotopyEquiv

end Poincare4D.GlobalPlumbingRetraction
