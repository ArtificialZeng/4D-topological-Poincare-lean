import ParametricPortSeamTarget
import FiberedCollapseMark
import ExteriorPortRays

/-!
# CL-ACTUAL-PARAMETRIC-PORT-SEAM: proof

Pointwise radial seam formulas on the WHOLE attaching rim, with every angular parameter and every time kept. Here
`radialMark t a = (a.1, normalContraction (symm t) a.2)`, i.e. the original normal vector scaled by `t`.

- **Parent** (`parent_seam`). `explicitAttachMap = tube ∘ torusCoordinates`, whose normal part is
  `(r_k / normalRadius) • a.2`; on `torusBoundary` it has norm `r_k`. Let `q` be its unit direction (`seamDirection`).
  - The base point is root's `annularBase k (z,(q,0))` on the inner edge `u = 0`. Its block value is the SAME explicit
    tube point (`annularBase_val`: my `annulusHomeomorph_apply` and root's `widePositiveChart_restrict`).
  - The ray: root's `globalRay_param`, then `portRay_inner` (`tube k (z, (r_k t) • q)`), which equals
    `tube k (torusCoordinates (radialMark t a))`.
- **Child, block ray** (`child_block_seam`).
  - Membership in the positive boundary comes from the original block corner `actualKinkyCornerTarget_holds`.
  - `blockRay (b,t) = homotopyFun (symm t, b)`, then the canonical `homotopyFun_outerMark` and root's
    `markingTwist_contraction` (`50123c16d`, all parameters).
- **Child, global ray** (`child_global_seam`). The rim point is negative, hence exterior (my `negative_mem_exterior`)
  and in `cut` (`cut_eq`); root's `globalRay_exterior` then gives the block ray.

No seam-compatibility, marking-equality, MC or embedding input; every subtype membership is produced. NOT claimed: the
Stage global pasting (root's), the all-height MC, infinite Casson, DET, the original theorem.
-/

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false
namespace Poincare4D.ActualParametricPortSeamProof
open Set Metric Topology Function DifferentialGeometry.Topology
open GlobalSelfPlumbing (Plane normalRadius)
open ActualParametricPortSeamNext (radialMark)
open ActualStageSpineRelativeCollapse (widePositiveChart originalOpenCoordinates widePositiveChart_restrict)
open ActualOriginalPortRay (NormalDirection seamNormal portRay_inner)

/-- `radialMark` scales the ORIGINAL normal vector by `t`, base unchanged. -/
theorem radialMark_normal {c : ℕ} (t : unitInterval) (a : FiniteKinkPorts.OuterTorus c) :
    ((radialMark t a).2 : Plane) = (t : ℝ) • (a.2 : Plane) := by
  change (1 - (1 - (t : ℝ))) • (a.2 : Plane) = _
  rw [sub_sub_cancel]

/-- The explicit attaching coordinates scale the ORIGINAL normal by `r / normalRadius` (definitional). -/
theorem torusCoordinates_normal (c : ℕ) (r : ℝ) (hr : 0 < r) (a : FiniteKinkPorts.OuterTorus c) :
    ((FiniteOuterCoordinates.torusCoordinates c r hr a).2 : Plane) = (r / normalRadius) • (a.2 : Plane) := rfl

section Parent
variable {n : ℕ} (sign : Fin n → Bool) (count : Fin n → ℕ) (W R : Fin n → ℝ)
variable (hscope : ∀ k, univ ×ˢ closedBall (0:Plane) (W k) ⊆ originalOpenCoordinates sign k)
variable (hr : ∀ k, ExplicitFiniteGeneratorTubes.radius sign k < R k) (hRW : ∀ k, R k < W k)

/-- The parent seam direction: the unit normal direction of the explicit attaching point. -/
def seamDirection (k : Fin n) (a : FiniteKinkPorts.OuterTorus (count k))
    (ha : a ∈ FiniteCorrectedOuterMark.torusBoundary (count k)) : NormalDirection :=
  ⟨(ExplicitFiniteGeneratorTubes.radius sign k)⁻¹ •
      ((FiniteOuterCoordinates.torusCoordinates (count k) (ExplicitFiniteGeneratorTubes.radius sign k)
        (ExplicitFiniteGeneratorTubes.radius_pos sign k) a).2 : Plane), by
    have hr0 := ExplicitFiniteGeneratorTubes.radius_pos sign k
    have ha' : ‖(a.2 : Plane)‖ = normalRadius := ha
    have hs : (ExplicitFiniteGeneratorTubes.radius sign k)⁻¹ * (ExplicitFiniteGeneratorTubes.radius sign k / normalRadius) =
        normalRadius⁻¹ := by
      field_simp
    rw [mem_sphere_zero_iff_norm, torusCoordinates_normal, smul_smul, norm_smul, ha', Real.norm_eq_abs, hs,
      abs_of_pos (by norm_num : (0:ℝ) < normalRadius⁻¹), inv_mul_cancel₀ (by norm_num : (normalRadius:ℝ) ≠ 0)]⟩

theorem seamDirection_smul (k : Fin n) (a : FiniteKinkPorts.OuterTorus (count k))
    (ha : a ∈ FiniteCorrectedOuterMark.torusBoundary (count k)) (s : ℝ) :
    (ExplicitFiniteGeneratorTubes.radius sign k * s) • ((seamDirection sign count k a ha : NormalDirection) : Plane) =
      s • ((FiniteOuterCoordinates.torusCoordinates (count k) (ExplicitFiniteGeneratorTubes.radius sign k)
        (ExplicitFiniteGeneratorTubes.radius_pos sign k) a).2 : Plane) := by
  change _ • ((ExplicitFiniteGeneratorTubes.radius sign k)⁻¹ • _) = _
  rw [smul_smul, mul_comm (ExplicitFiniteGeneratorTubes.radius sign k) s, mul_assoc,
    mul_inv_cancel₀ (ExplicitFiniteGeneratorTubes.radius_pos sign k).ne', mul_one]

/-- The annular base point's block value is the ORIGINAL explicit tube at the same normal vector. -/
theorem annularBase_val (k : Fin n) (z : loopCircle) (q : NormalDirection) (u : unitInterval)
    (w : closedBall (0:Plane) (ExplicitFiniteGeneratorTubes.radius sign k))
    (hw : (w : Plane) = ActualMultiportAnnularProof.annRadius sign R k u • (q : Plane)) :
    (ActualGlobalPortRay.annularBase sign W R hscope hr hRW k (z,(q,u))).val.val =
      ExplicitFiniteGeneratorTubes.tube sign k (z,w) := by
  have hrW : ExplicitFiniteGeneratorTubes.radius sign k < W k := (hr k).trans (hRW k)
  have h1 : ActualMultiportAnnularProof.annRadius sign R k u • (q : Plane) ∈ ball (0:Plane) (W k) := by
    rw [← hw]
    exact mem_ball_zero_iff.mpr ((mem_closedBall_zero_iff.mp w.2).trans_lt hrW)
  have e1 : (ActualGlobalPortRay.annularBase sign W R hscope hr hRW k (z,(q,u))).val =
      widePositiveChart sign k (W k) (hscope k) (z,⟨_,h1⟩) :=
    ActualMultiportAnnularProof.annulusHomeomorph_apply sign W R hscope hr hRW k z q u h1
  rw [e1, ← widePositiveChart_restrict sign k (W k) (hscope k) hrW z w]
  exact congrArg (fun p => (widePositiveChart sign k (W k) (hscope k) p).val) (Prod.ext rfl (Subtype.ext hw.symm))

/-- **Parent seam formula**, every parameter and time kept. -/
theorem parent_seam (k : Fin n) (a : FiniteKinkPorts.OuterTorus (count k))
    (ha : a ∈ FiniteCorrectedOuterMark.torusBoundary (count k)) :
    ∃ b : ActualGlobalPortRay.Cut sign,
      b.val.val = CoreFramedTubeBridge.explicitAttachMap sign count k a ∧
      ∀ t : unitInterval,
        ActualGlobalPortRay.globalRay sign W R hscope hr hRW (b,t) =
          CoreFramedTubeBridge.explicitAttachMap sign count k (radialMark t a) := by
  set e := FiniteOuterCoordinates.torusCoordinates (count k) (ExplicitFiniteGeneratorTubes.radius sign k)
    (ExplicitFiniteGeneratorTubes.radius_pos sign k) with he
  set q := seamDirection sign count k a ha with hq
  refine ⟨ActualGlobalPortRay.annularBase sign W R hscope hr hRW k ((e a).1,(q,0)),?_,?_⟩
  · rw [annularBase_val sign W R hscope hr hRW k (e a).1 q 0 (e a).2]
    · rfl
    · have h0 : ActualMultiportAnnularProof.annRadius sign R k 0 = ExplicitFiniteGeneratorTubes.radius sign k * 1 := by
        change ExplicitFiniteGeneratorTubes.radius sign k + (R k - ExplicitFiniteGeneratorTubes.radius sign k) * (0:ℝ) = _
        ring
      rw [h0, hq, seamDirection_smul, one_smul]
  · intro t
    rw [ActualGlobalPortRay.globalRay_param, portRay_inner]
    change ExplicitFiniteGeneratorTubes.tube sign k ((e a).1,seamNormal sign k q t) =
      ExplicitFiniteGeneratorTubes.tube sign k (e (radialMark t a))
    refine congrArg (ExplicitFiniteGeneratorTubes.tube sign k) (Prod.ext rfl (Subtype.ext ?_))
    change (ExplicitFiniteGeneratorTubes.radius sign k * (t:ℝ)) • (q : Plane) = ((e (radialMark t a)).2 : Plane)
    rw [hq, seamDirection_smul, he, torusCoordinates_normal, torusCoordinates_normal, radialMark_normal, smul_comm]

end Parent

section Child
variable {c : ℕ} (sign : Fin c → Bool)

/-- **Child seam formula for the original block ray**, every parameter and time kept. -/
theorem child_block_seam (a : FiniteKinkPorts.OuterTorus c) (ha : a ∈ FiniteCorrectedOuterMark.torusBoundary c) :
    ∃ b : ActualReembeddingContract.PositiveBoundary sign,
      b.val = FiniteCorrectedOuterMark.correctedMark sign a ∧
      ∀ t : unitInterval,
        ActualKinkyBlockMappingCylinder.blockRay sign (b,t) =
          FiniteCorrectedOuterMark.correctedMark sign (radialMark t a) := by
  have hmem : FiniteCorrectedOuterMark.correctedMark sign a ∈ ActualReembeddingContract.positiveBoundary sign := by
    have hc : FiniteCorrectedOuterMark.correctedMark sign a ∈
        ActualReembeddingContract.positiveBoundary sign ∩ ActualReembeddingContract.negativeFace sign := by
      rw [ActualKinkyBlockCorner.actualKinkyCornerTarget_holds c sign]
      exact ⟨a,ha,rfl⟩
    exact hc.1
  refine ⟨⟨_,hmem⟩,rfl,fun t => ?_⟩
  change FiniteKinkRetraction.homotopyFun sign (unitInterval.symm t,
      FiniteKinkPlumbing.outerMark sign (FiniteCorrectedOuterMark.markingTwist sign a)) =
    FiniteKinkPlumbing.outerMark sign (FiniteCorrectedOuterMark.markingTwist sign (radialMark t a))
  rw [FiniteKinkRetraction.homotopyFun_outerMark, radialMark,
    ActualKinkyBlockFiberedCollapse.markingTwist_contraction]

variable (W R : Fin c → ℝ)
variable (hscope : ∀ k, univ ×ˢ closedBall (0:Plane) (W k) ⊆ originalOpenCoordinates sign k)
variable (hr : ∀ k, ExplicitFiniteGeneratorTubes.radius sign k < R k) (hRW : ∀ k, R k < W k)

/-- **Child seam formula for the actual glued ray**, every admissible child radii. -/
theorem child_global_seam (a : FiniteKinkPorts.OuterTorus c) (ha : a ∈ FiniteCorrectedOuterMark.torusBoundary c) :
    ∃ b : ActualGlobalPortRay.Cut sign,
      b.val.val = FiniteCorrectedOuterMark.correctedMark sign a ∧
      ∀ t : unitInterval,
        ActualGlobalPortRay.globalRay sign W R hscope hr hRW (b,t) =
          FiniteCorrectedOuterMark.correctedMark sign (radialMark t a) := by
  obtain ⟨b,hb,hray⟩ := child_block_seam sign a ha
  have hneg : b.val ∈ ActualReembeddingContract.negativeFace sign := by
    rw [hb]
    exact ⟨a,rfl⟩
  have hext := ActualExteriorPortRaysProof.negative_mem_exterior sign W R hscope b hneg
  have hcut : b ∈ ActualMultiportAnnularNext.cut sign := by
    rw [ActualMultiportAnnularProof.cut_eq sign W R hscope hr hRW]
    exact Or.inl hext
  refine ⟨⟨b,hcut⟩,hb,fun t => ?_⟩
  rw [ActualGlobalPortRay.globalRay_exterior sign W R hscope hr hRW ⟨b,hcut⟩ hext t]
  exact hray t

end Child

/-- **The frozen target.** -/
theorem parametricPortSeamTarget_holds : ActualParametricPortSeamNext.parametricPortSeamTarget :=
  ⟨fun _ sign count W R hscope hr hRW k a ha => parent_seam sign count W R hscope hr hRW k a ha,
   fun _ sign a ha => child_block_seam sign a ha,
   fun _ sign W R hscope hr hRW a ha => child_global_seam sign W R hscope hr hRW a ha⟩

end Poincare4D.ActualParametricPortSeamProof

#print axioms Poincare4D.ActualParametricPortSeamProof.parametricPortSeamTarget_holds
