import Poincare4D.AdmissibleDiagram

/-!
Actual transposition of an admissible diagram, including the inverse common
homeomorphism. This implements the symmetry used by alternating shrinking.
-/

noncomputable section

namespace Poincare4D.AdmissibleDiagram

open Set Metric Topology

variable {X Y Z : Type*} [MetricSpace X] [MetricSpace Y] [MetricSpace Z]

/-- The common homeomorphism with the sides exchanged. The intersection order
is changed by actual subtype homeomorphisms, not by an extra identification. -/
def transposeCommon (d : AdmissibleDiagram X Y Z) :
    (d.s ⁻¹' (SingularValues d.s ∩ SingularValues d.r)) ≃ₜ
      (d.r ⁻¹' (SingularValues d.s ∩ SingularValues d.r)) :=
  ((Homeomorph.setCongr (by rw [inter_comm])).trans d.commonHomeomorph.symm).trans
    (Homeomorph.setCongr (by rw [inter_comm]))

/-- Exchange both sphere spaces and base maps, invert the actual relation,
and use the inverse common-part homeomorphism. -/
def transpose (d : AdmissibleDiagram X Y Z) : AdmissibleDiagram Y X Z where
  sourceSphere := d.targetSphere
  targetSphere := d.sourceSphere
  baseSphere := d.baseSphere
  r := d.s
  s := d.r
  r_continuous := d.s_continuous
  s_continuous := d.r_continuous
  r_surjective := d.s_surjective
  s_surjective := d.r_surjective
  relation := {p | (p.2, p.1) ∈ d.relation}
  relation_closed := d.relation_closed.preimage continuous_swap
  relation_left_full := d.relation_right_full
  relation_right_full := d.relation_left_full
  relation_base p hp := (d.relation_base (p.2, p.1) hp).symm
  left_regular := d.right_regular
  right_regular := d.left_regular
  common_regular := by simpa only [inter_comm] using d.common_regular
  left_right_separated := d.left_right_separated.symm
  left_common_separated := by simpa only [inter_comm] using d.right_common_separated
  right_common_separated := by simpa only [inter_comm] using d.left_common_separated
  commonHomeomorph := transposeCommon d
  common_graph x y := by
    let xOld : d.s ⁻¹' (SingularValues d.r ∩ SingularValues d.s) :=
      ⟨x.1, by simpa only [mem_preimage, inter_comm] using x.2⟩
    let yOld : d.r ⁻¹' (SingularValues d.r ∩ SingularValues d.s) :=
      ⟨y.1, by simpa only [mem_preimage, inter_comm] using y.2⟩
    change (y.1, x.1) ∈ d.relation ↔
      (d.commonHomeomorph.symm xOld).1 = y.1
    rw [d.common_graph yOld xOld]
    constructor
    · intro h
      have heq : d.commonHomeomorph yOld = xOld := Subtype.ext h
      have hh := congrArg d.commonHomeomorph.symm heq
      simpa only [d.commonHomeomorph.symm_apply_apply] using
        (congrArg Subtype.val hh).symm
    · intro h
      have heq : d.commonHomeomorph.symm xOld = yOld := Subtype.ext h
      have hh := congrArg d.commonHomeomorph heq
      simpa only [d.commonHomeomorph.apply_symm_apply] using
        (congrArg Subtype.val hh).symm

@[simp] theorem transpose_r (d : AdmissibleDiagram X Y Z) : d.transpose.r = d.s := rfl

@[simp] theorem transpose_s (d : AdmissibleDiagram X Y Z) : d.transpose.s = d.r := rfl

@[simp] theorem mem_transpose_relation (d : AdmissibleDiagram X Y Z) (y : Y) (x : X) :
    (y, x) ∈ d.transpose.relation ↔ (x, y) ∈ d.relation := Iff.rfl

@[simp] theorem leftFiber_transpose (d : AdmissibleDiagram X Y Z) (y : Y) :
    leftFiber d.transpose.relation y = rightFiber d.relation y := rfl

@[simp] theorem rightFiber_transpose (d : AdmissibleDiagram X Y Z) (x : X) :
    rightFiber d.transpose.relation x = leftFiber d.relation x := rfl

end Poincare4D.AdmissibleDiagram
