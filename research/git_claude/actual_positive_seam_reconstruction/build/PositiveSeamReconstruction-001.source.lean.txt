import PositiveSeamReconstructionTarget
import ParametricPortSeam
import GlobalPortCylinder

/-!
# CL-ACTUAL-POSITIVE-SEAM-RECONSTRUCTION: proof

The inverse half of my committed radial rim formulas (`29618909f`, same `radialMark`). At strictly positive time, an
ACTUAL hit of the original solid torus by an original ray comes from a rim base, with the SAME time and every angular
parameter. The only hypotheses are the point equality and `t ≠ 0`.

- **Normalization** (internal). For a point `a` with nonzero normal:
  - `clock a := ‖a.2‖ / normalRadius ≠ 0` (`clock_ne_zero`);
  - `rimBase a := (a.1, (normalRadius/‖a.2‖) • a.2)` lies on the rim (`rimBase_mem`);
  - `radialMark (clock a) (rimBase a) = a` (`radialMark_rimBase`).
- **Nonzero normal.** Apply the FORWARD formula (`parent_seam`, `child_block_seam` or `child_global_seam`) at
  `(rimBase a, clock a)`, then actual positive-time injectivity:
  - root's `globalRay_injOn_positive` (sealed `GlobalPortCylinder`);
  - or the block MC's `positiveRay_injective` through `blockRay_positive` (`blockRay_inj_positive`).

  This gives `b = b'` and `t = clock a`.
- **Zero normal** (impossible). The hit point is an actual spine point:
  - the corrected mark: the core boundary circle ⊆ core (`correctedMark_zero_mem_core`);
  - the explicit attaching map: the tube's zero-normal circle `center = 0` is the port ray at time `1`
    (`attach_zero_mem_spine`).

  This contradicts root's `globalRay_time_zero_of_core` or the block `positiveRay_away`.
- **Clock uniqueness** (`clock_unique`). Normal norms give `s·normalRadius = t·normalRadius`, so `s = t`; then cancel the
  nonzero scalar `t`. The hypothesis `s ≠ 0` is not needed, since `s = t` is derived.

No replacement marking, abstract MC, saturation, reconstruction or success input. NOT claimed: the Stage positive-time
injectivity (root's), the full Stage MC, framing, infinite Casson/DET/product, the original theorem.
-/

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false
namespace Poincare4D.ActualPositiveSeamReconstructionProof
open Set Metric Topology Function DifferentialGeometry.Topology
open GlobalSelfPlumbing (Plane normalRadius)
open ActualParametricPortSeamNext (radialMark)
open ActualParametricPortSeamProof (radialMark_normal torusCoordinates_normal parent_seam child_block_seam
  child_global_seam)

section Normalize
variable {m : ℕ}

theorem normalRadius_pos : (0:ℝ) < normalRadius := by norm_num

/-- The radial clock of a point: `‖a.2‖ / normalRadius ∈ [0,1]`. -/
def clock (a : FiniteKinkPorts.OuterTorus m) : unitInterval :=
  ⟨‖(a.2 : Plane)‖ / normalRadius, div_nonneg (norm_nonneg _) normalRadius_pos.le,
    (div_le_one normalRadius_pos).mpr (mem_closedBall_zero_iff.mp a.2.property)⟩

/-- The rim base point of a point with nonzero normal: same base, normal rescaled to norm `normalRadius`. -/
def rimBase (a : FiniteKinkPorts.OuterTorus m) (ha : (a.2 : Plane) ≠ 0) : FiniteKinkPorts.OuterTorus m :=
  (a.1, ⟨(normalRadius / ‖(a.2 : Plane)‖) • (a.2 : Plane), by
    rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs,
      abs_of_pos (div_pos normalRadius_pos (norm_pos_iff.mpr ha)),
      div_mul_cancel₀ _ (norm_pos_iff.mpr ha).ne']⟩)

theorem rimBase_mem (a : FiniteKinkPorts.OuterTorus m) (ha : (a.2 : Plane) ≠ 0) :
    rimBase a ha ∈ FiniteCorrectedOuterMark.torusBoundary m := by
  change ‖(normalRadius / ‖(a.2 : Plane)‖) • (a.2 : Plane)‖ = normalRadius
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (div_pos normalRadius_pos (norm_pos_iff.mpr ha)),
    div_mul_cancel₀ _ (norm_pos_iff.mpr ha).ne']

theorem clock_ne_zero (a : FiniteKinkPorts.OuterTorus m) (ha : (a.2 : Plane) ≠ 0) : clock a ≠ 0 := by
  intro h
  have h' : ‖(a.2 : Plane)‖ / normalRadius = 0 := congrArg Subtype.val h
  rcases div_eq_zero_iff.mp h' with h' | h'
  · exact ha (norm_eq_zero.mp h')
  · exact normalRadius_pos.ne' h'

/-- Every point with nonzero normal is the radial mark of its rim base at its own clock. -/
theorem radialMark_rimBase (a : FiniteKinkPorts.OuterTorus m) (ha : (a.2 : Plane) ≠ 0) :
    radialMark (clock a) (rimBase a ha) = a := by
  refine Prod.ext rfl (Subtype.ext ?_)
  rw [radialMark_normal]
  change (‖(a.2 : Plane)‖ / normalRadius) • ((normalRadius / ‖(a.2 : Plane)‖) • (a.2 : Plane)) = (a.2 : Plane)
  have hx := (norm_pos_iff.mpr ha).ne'
  have hN := normalRadius_pos.ne'
  rw [smul_smul, show ‖(a.2 : Plane)‖ / normalRadius * (normalRadius / ‖(a.2 : Plane)‖) = 1 by field_simp, one_smul]

/-- **Clause 4**: radial clock uniqueness on the rim at positive times. -/
theorem clock_unique (u v : FiniteKinkPorts.OuterTorus m) (s t : unitInterval)
    (hu : u ∈ FiniteCorrectedOuterMark.torusBoundary m) (hv : v ∈ FiniteCorrectedOuterMark.torusBoundary m)
    (_hs : s ≠ 0) (ht : t ≠ 0) (h : radialMark s u = radialMark t v) : s = t ∧ u = v := by
  have h1' := congrArg Prod.fst h
  have h1 : u.1 = v.1 := h1'
  have h2 : (s:ℝ) • (u.2 : Plane) = (t:ℝ) • (v.2 : Plane) := by
    have h3 := congrArg (fun x : FiniteKinkPorts.OuterTorus m => (x.2 : Plane)) h
    simp only [radialMark_normal] at h3
    exact h3
  have hu' : ‖(u.2 : Plane)‖ = normalRadius := hu
  have hv' : ‖(v.2 : Plane)‖ = normalRadius := hv
  have hn := congrArg norm h2
  rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg s.property.1,
    abs_of_nonneg t.property.1, hu', hv'] at hn
  have hst : (s:ℝ) = t := mul_right_cancel₀ normalRadius_pos.ne' hn
  refine ⟨Subtype.ext hst, Prod.ext h1 (Subtype.ext ?_)⟩
  have ht0 : (t:ℝ) ≠ 0 := fun h0 => ht (Subtype.ext h0)
  rw [hst] at h2
  exact smul_right_injective Plane ht0 h2

end Normalize

section Child
variable {c : ℕ} (sign : Fin c → Bool)

/-- A corrected mark with ZERO normal is an actual core point (the core boundary circle). -/
theorem correctedMark_zero_mem_core (a : FiniteKinkPorts.OuterTorus c) (ha : (a.2 : Plane) = 0) :
    FiniteCorrectedOuterMark.correctedMark sign a ∈ range (FiniteKinkCore.coreDisk sign) := by
  have he : a = (a.1, GlobalPlumbingCore.normalZero) := Prod.ext rfl (Subtype.ext ha)
  rw [he]
  exact ActualReembeddingContract.coreBoundary_subset_core sign ⟨a.1, rfl⟩

/-- The original block ray is injective at positive times (block MC `positiveRay_injective`). -/
theorem blockRay_inj_positive {b b' : ActualReembeddingContract.PositiveBoundary sign} {t t' : unitInterval}
    (ht : t ≠ 0) (ht' : t' ≠ 0)
    (h : ActualKinkyBlockMappingCylinder.blockRay sign (b,t) = ActualKinkyBlockMappingCylinder.blockRay sign (b',t')) :
    b = b' ∧ t = t' := by
  obtain ⟨s,hs,hsr⟩ := ActualKinkyBlockMappingCylinder.blockRay_positive sign b t ht
  obtain ⟨s',hs',hsr'⟩ := ActualKinkyBlockMappingCylinder.blockRay_positive sign b' t' ht'
  have hp := Prod.mk.inj (ActualKinkyBlockMappingCylinder.positiveRay_injective sign (hsr.trans (h.trans hsr'.symm)))
  refine ⟨hp.1, ?_⟩
  rw [← hs, ← hs', hp.2]

/-- **Clause 2**: reconstruction for the original child block ray. -/
theorem child_block_reconstruct (b : ActualReembeddingContract.PositiveBoundary sign) (t : unitInterval)
    (a : FiniteKinkPorts.OuterTorus c) (ht : t ≠ 0)
    (h : ActualKinkyBlockMappingCylinder.blockRay sign (b,t) = FiniteCorrectedOuterMark.correctedMark sign a) :
    ∃ u : FiniteKinkPorts.OuterTorus c,
      u ∈ FiniteCorrectedOuterMark.torusBoundary c ∧
      b.val = FiniteCorrectedOuterMark.correctedMark sign u ∧ a = radialMark t u := by
  by_cases ha : (a.2 : Plane) = 0
  · exfalso
    obtain ⟨s,_,hsr⟩ := ActualKinkyBlockMappingCylinder.blockRay_positive sign b t ht
    have hw := ActualKinkyBlockMappingCylinder.positiveRay_away sign (b,s)
    rw [hsr, h] at hw
    exact hw (correctedMark_zero_mem_core sign a ha)
  · obtain ⟨b',hb',hray⟩ := child_block_seam sign (rimBase a ha) (rimBase_mem a ha)
    have h2 : ActualKinkyBlockMappingCylinder.blockRay sign (b',clock a) =
        ActualKinkyBlockMappingCylinder.blockRay sign (b,t) := by
      rw [hray, radialMark_rimBase, h]
    obtain ⟨rfl,rfl⟩ := blockRay_inj_positive sign (clock_ne_zero a ha) ht h2
    exact ⟨rimBase a ha, rimBase_mem a ha, hb', (radialMark_rimBase a ha).symm⟩

variable (W R : Fin c → ℝ)
variable (hscope : ∀ k, univ ×ˢ closedBall (0:Plane) (W k) ⊆
  ActualStageSpineRelativeCollapse.originalOpenCoordinates sign k)
variable (hr : ∀ k, ExplicitFiniteGeneratorTubes.radius sign k < R k) (hRW : ∀ k, R k < W k)

/-- **Clause 3**: reconstruction for the actual glued child ray. -/
theorem child_global_reconstruct (b : ActualGlobalPortRay.Cut sign) (t : unitInterval)
    (a : FiniteKinkPorts.OuterTorus c) (ht : t ≠ 0)
    (h : ActualGlobalPortRay.globalRay sign W R hscope hr hRW (b,t) = FiniteCorrectedOuterMark.correctedMark sign a) :
    ∃ u : FiniteKinkPorts.OuterTorus c,
      u ∈ FiniteCorrectedOuterMark.torusBoundary c ∧
      b.val.val = FiniteCorrectedOuterMark.correctedMark sign u ∧ a = radialMark t u := by
  by_cases ha : (a.2 : Plane) = 0
  · exact absurd (ActualGlobalPortRay.globalRay_time_zero_of_core sign W R hscope hr hRW b t
      ⟨_, Or.inl (correctedMark_zero_mem_core sign a ha)⟩ h) ht
  · obtain ⟨b',hb',hray⟩ := child_global_seam sign W R hscope hr hRW (rimBase a ha) (rimBase_mem a ha)
    have h2 : ActualGlobalPortRay.globalRay sign W R hscope hr hRW (b',clock a) =
        ActualGlobalPortRay.globalRay sign W R hscope hr hRW (b,t) := by
      rw [hray, radialMark_rimBase, h]
    have hp := ActualGlobalPortRay.globalRay_injOn_positive sign W R hscope hr hRW
      (show (b',clock a) ∈ {p : ActualGlobalPortRay.Cut sign × unitInterval | p.2 ≠ 0} from clock_ne_zero a ha)
      (show (b,t) ∈ {p : ActualGlobalPortRay.Cut sign × unitInterval | p.2 ≠ 0} from ht) h2
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj hp
    exact ⟨rimBase a ha, rimBase_mem a ha, hb', (radialMark_rimBase a ha).symm⟩

end Child

section Parent
variable {n : ℕ} (sign : Fin n → Bool) (count : Fin n → ℕ) (W R : Fin n → ℝ)
variable (hscope : ∀ k, univ ×ˢ closedBall (0:Plane) (W k) ⊆
  ActualStageSpineRelativeCollapse.originalOpenCoordinates sign k)
variable (hr : ∀ k, ExplicitFiniteGeneratorTubes.radius sign k < R k) (hRW : ∀ k, R k < W k)

/-- The explicit tube's ZERO-normal circle is an actual port-spine point (the port ray at time `1`). -/
theorem tube_center_mem_spine (k : Fin n) (z : loopCircle) :
    ExplicitFiniteGeneratorTubes.tube sign k (z,ExplicitFiniteGeneratorTubes.center sign k) ∈
      ActualMultiportCoreNDR.allPortSpine sign :=
  Or.inr ⟨k,z,1,ActualKinkyBlockMappingCylinder.blockRay_one sign _⟩

/-- An explicit attaching point with ZERO normal is an actual port-spine point. -/
theorem attach_zero_mem_spine (k : Fin n) (a : FiniteKinkPorts.OuterTorus (count k)) (ha : (a.2 : Plane) = 0) :
    CoreFramedTubeBridge.explicitAttachMap sign count k a ∈ ActualMultiportCoreNDR.allPortSpine sign := by
  set e := FiniteOuterCoordinates.torusCoordinates (count k) (ExplicitFiniteGeneratorTubes.radius sign k)
    (ExplicitFiniteGeneratorTubes.radius_pos sign k) with he
  have hc : (e a).2 = ExplicitFiniteGeneratorTubes.center sign k := by
    apply Subtype.ext
    rw [he, torusCoordinates_normal, ha, smul_zero]
    rfl
  change ExplicitFiniteGeneratorTubes.tube sign k (e a) ∈ _
  have hea : e a = ((e a).1,ExplicitFiniteGeneratorTubes.center sign k) := Prod.ext rfl hc
  rw [hea]
  exact tube_center_mem_spine sign k _

/-- **Clause 1**: reconstruction for the actual glued parent ray along the explicit attaching map. -/
theorem parent_reconstruct (k : Fin n) (b : ActualGlobalPortRay.Cut sign) (t : unitInterval)
    (a : FiniteKinkPorts.OuterTorus (count k)) (ht : t ≠ 0)
    (h : ActualGlobalPortRay.globalRay sign W R hscope hr hRW (b,t) =
      CoreFramedTubeBridge.explicitAttachMap sign count k a) :
    ∃ c : FiniteKinkPorts.OuterTorus (count k),
      c ∈ FiniteCorrectedOuterMark.torusBoundary (count k) ∧
      b.val.val = CoreFramedTubeBridge.explicitAttachMap sign count k c ∧ a = radialMark t c := by
  by_cases ha : (a.2 : Plane) = 0
  · exact absurd (ActualGlobalPortRay.globalRay_time_zero_of_core sign W R hscope hr hRW b t
      ⟨_, attach_zero_mem_spine sign count k a ha⟩ h) ht
  · obtain ⟨b',hb',hray⟩ := parent_seam sign count W R hscope hr hRW k (rimBase a ha) (rimBase_mem a ha)
    have h2 : ActualGlobalPortRay.globalRay sign W R hscope hr hRW (b',clock a) =
        ActualGlobalPortRay.globalRay sign W R hscope hr hRW (b,t) := by
      rw [hray, radialMark_rimBase, h]
    have hp := ActualGlobalPortRay.globalRay_injOn_positive sign W R hscope hr hRW
      (show (b',clock a) ∈ {p : ActualGlobalPortRay.Cut sign × unitInterval | p.2 ≠ 0} from clock_ne_zero a ha)
      (show (b,t) ∈ {p : ActualGlobalPortRay.Cut sign × unitInterval | p.2 ≠ 0} from ht) h2
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj hp
    exact ⟨rimBase a ha, rimBase_mem a ha, hb', (radialMark_rimBase a ha).symm⟩

end Parent

/-- **The frozen target.** -/
theorem positiveSeamReconstructionTarget_holds :
    ActualPositiveSeamReconstructionNext.positiveSeamReconstructionTarget :=
  ⟨fun _ sign count W R hscope hr hRW k b t a ht h => parent_reconstruct sign count W R hscope hr hRW k b t a ht h,
   fun _ sign b t a ht h => child_block_reconstruct sign b t a ht h,
   fun _ sign W R hscope hr hRW b t a ht h => child_global_reconstruct sign W R hscope hr hRW b t a ht h,
   fun _ u v s t hu hv hs ht h => clock_unique u v s t hu hv hs ht h⟩

end Poincare4D.ActualPositiveSeamReconstructionProof

#print axioms Poincare4D.ActualPositiveSeamReconstructionProof.positiveSeamReconstructionTarget_holds
