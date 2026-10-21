import ActualBoundaryPsiAssembly

/-!
# CL-ACTUAL-MULTICHILD-FRAMED, CP0: the exact simultaneous multi-child framed statement and its `n = 1` normalization

Root dispatch `7ae03052c`. This is a **specification checkpoint**. It defines the exact source, the actual target
placement and the simultaneous statement, and PROVES that at `n = 1` the statement is equivalent to the original
`FramedFaceStatement`. No multi-child comparison is proved here.

* **Source.** `multiCoface sign k a := ArbitraryTree.cap sign k 0 (cofaceParam 0 a)`: the whole closed coattaching face
  of the actual child `k` of the actual `n`-kink parent of signs `sign`. At `n = 1` this is `actualCoface s`
  (`multiCoface_one`, by `rfl`).
* **Target.** `multiTarget sign rL rN k a := targetBlock k (phaseDisk (innerPhaseExtension sign k) (target (sign k)
  (rL k) (rN k) a))`. Here `target` is the delivered corrected zero-framed one-child target of CL-ACTUAL-BOUNDARY-PSI,
  `cofaceParam 1 (signedTubeParam₀ (xor (sign k) true) (parameterGauge (rL k) (rN k) a))`, with the original sign of
  child `k` and its own gauge bits. It is placed by the ACTUAL explicit block placement of the original `finitePair`:
  `mappedBlock k = targetBlock k ∘ phaseDisk (innerPhaseExtension sign k) ∘ localPair k`. No tube is placed freely, and
  no extra twist is added. `innerPhaseExtension` is the original phase that `finitePair` already uses.
* **Statement.** `MultiChildFramedStatement sign rL rN` asks for ONE homeomorphism `H` of `BoundarySphere n`. It must
  fix the whole parent attaching torus `OuterTorus n` pointwise and send every child coface onto its target,
  simultaneously for all `k`. `CorrectedMultiChildCheckpoint` quantifies it over every finite signed parent.
* **`n = 1` normalization** (`multiChild_one_iff`). For `n = 1`, `innerPhaseExtension` is the empty product `1`
  (`innerPhaseExtension_one`), and `targetBlock 0` is the radial scaling by `7/32` (`blockCenter 0 = 0`). The radial
  normalizer `radialNormalizer` fixes the whole parent torus and is exactly this scaling on the coface region
  (library `normalHomeomorph`, `δ = 4`, `S = 8`, `q = 7/8`). Hence `MultiChildFramedStatement` at `n = 1` is
  EQUIVALENT to the original `FramedFaceStatement (actualCoface s) (target s rL rN)`.
  `correctedMultiChild_one_iff` relates the checkpoint forms.

Not claimed: any multi-child comparison, the local interface and radius supply (CP1), the gluing (CP2), depth
coherence, Thm 5.1 control, Casson standardness, DET, Poincaré.
-/

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096

namespace Poincare4D.ActualMultiChildFramed

open Set Metric Topology
open Poincare4D.ActualSignedRamifiedDesignBridge
open Poincare4D.ActualFilledCutBallBoundary
open Poincare4D.CassonDesignRealization.ArbitraryFinite
  (CompactHandle targetBlock innerPhaseExtension phaseDiskHomeomorph)

variable {n : ℕ}

/-! ### The exact source -/

/-- **The actual source**: the whole closed coattaching face of child `k`. -/
def multiCoface (sign : Fin n → Bool) (k : Fin n) (a : Parameters) : CompactHandle n :=
  CassonDesignRealization.ArbitraryTree.cap sign k 0 (cofaceParam 0 a)

theorem multiCoface_one (s : Bool) (a : Parameters) : multiCoface (fun _ : Fin 1 => s) 0 a = actualCoface s a := rfl

/-- **The whole parent attaching torus** of the `n`-kink parent, on the boundary sphere. -/
def parentOuterN (p : FiniteKinkPorts.OuterTorus n) : BoundarySphere n :=
  ⟨(⟨p.1, sphere_subset_closedBall p.1.2⟩, p.2), Or.inl (mem_sphere_zero_iff_norm.1 p.1.2)⟩

theorem parentOuterN_one (p : FiniteKinkPorts.OuterTorus 1) : parentOuterN p = parentOuter p := rfl

/-! ### The actual target placement -/

/-- **The actual fixed target of child `k`**: the delivered one-child corrected target (sign `sign k`, gauge
`(rL k, rN k)`), placed by the actual block placement `targetBlock k ∘ phaseDisk (innerPhaseExtension sign k)` of the
original `finitePair`. -/
def multiTarget (sign rL rN : Fin n → Bool) (k : Fin n) (a : Parameters) : CompactHandle n :=
  targetBlock k (phaseDiskHomeomorph (innerPhaseExtension sign k)
    (ActualBoundaryPsi.target (sign k) (rL k) (rN k) a))

/-! ### The simultaneous statement -/

/-- **The simultaneous multi-child framed statement**: one homeomorphism of the parent boundary sphere, fixing the
whole parent attaching torus pointwise, taking every child coface onto its actual target. -/
def MultiChildFramedStatement (sign rL rN : Fin n → Bool) : Prop :=
  ∃ H : BoundarySphere n ≃ₜ BoundarySphere n,
    (∀ p : FiniteKinkPorts.OuterTorus n, H (parentOuterN p) = parentOuterN p) ∧
    ∀ (k : Fin n) (a : Parameters), ∃ ha : multiCoface sign k a ∈ boundarySet n,
      (H ⟨multiCoface sign k a, ha⟩).val = multiTarget sign rL rN k a

/-- **The multi-child checkpoint**: every finite signed parent, with some per-child gauge. -/
def CorrectedMultiChildCheckpoint : Prop :=
  ∀ (n : ℕ) (sign : Fin n → Bool), ∃ rL rN : Fin n → Bool, MultiChildFramedStatement sign rL rN

/-! ### The `n = 1` normalization -/

theorem innerPhaseExtension_one (s : Bool) (z : closedBall (0 : GlobalSelfPlumbing.Plane)
    (FiniteKinkPorts.outerRadius 1)) : innerPhaseExtension (fun _ : Fin 1 => s) 0 z = 1 := by
  simp [innerPhaseExtension]

theorem blockCenter_zero : FiniteKinkGeneratorTubes.blockCenter (0 : Fin 1) = 0 := by
  simp [FiniteKinkGeneratorTubes.blockCenter]

/-- At `n = 1` the actual target is the `7/32`-scaled one-child target. -/
theorem multiTarget_one_base (s rL rN : Bool) (a : Parameters) :
    ((multiTarget (fun _ : Fin 1 => s) (fun _ => rL) (fun _ => rN) 0 a).1 : GlobalSelfPlumbing.Plane) =
      (7 / 32 : ℝ) • ((ActualBoundaryPsi.target s rL rN a).1 : GlobalSelfPlumbing.Plane) := by
  show CassonDesignRealization.ArbitraryFinite.innerBase 0 _ = _
  rw [CassonDesignRealization.ArbitraryFinite.innerBase, blockCenter_zero, zero_add]
  rfl

theorem multiTarget_one_normal (s rL rN : Bool) (a : Parameters) :
    (multiTarget (fun _ : Fin 1 => s) (fun _ => rL) (fun _ => rN) 0 a).2 = (ActualBoundaryPsi.target s rL rN a).2 := by
  apply Subtype.ext
  show ((innerPhaseExtension (fun _ : Fin 1 => s) 0 _ : Circle) : GlobalSelfPlumbing.Plane) * _ = _
  rw [innerPhaseExtension_one, Circle.coe_one, one_mul]

/-- The radial normalizer of the base disk: linear `7/32` on the radius-`4` ball, identity on the boundary circle. -/
def baseNormalizer : GlobalSelfPlumbing.Plane ≃ₜ GlobalSelfPlumbing.Plane :=
  CoreFramedTubeBridge.GeneratorRadiusChange.normalHomeomorph (δ := 4) (S := 8) (by norm_num) (by norm_num)
    ⟨7 / 8, by norm_num, by norm_num⟩

theorem baseNormalizer_inner {z : GlobalSelfPlumbing.Plane} (hz : ‖z‖ ≤ 4) :
    baseNormalizer z = (7 / 32 : ℝ) • z := by
  rw [baseNormalizer, CoreFramedTubeBridge.GeneratorRadiusChange.normalHomeomorph_inner _ _ _ hz]
  unfold CoreFramedTubeBridge.GeneratorRadiusChange.ratio
  norm_num

theorem baseNormalizer_outer {z : GlobalSelfPlumbing.Plane} (hz : 8 ≤ ‖z‖) : baseNormalizer z = z :=
  CoreFramedTubeBridge.GeneratorRadiusChange.normalHomeomorph_outer _ _ _ hz

theorem baseNormalizer_symm_outer {z : GlobalSelfPlumbing.Plane} (hz : 8 ≤ ‖z‖) : baseNormalizer.symm z = z := by
  rw [Homeomorph.symm_apply_eq, baseNormalizer_outer hz]

theorem baseNormalizer_mem_iff (z : GlobalSelfPlumbing.Plane) :
    baseNormalizer z ∈ closedBall (0 : GlobalSelfPlumbing.Plane) (FiniteKinkPorts.outerRadius 1) ↔
      z ∈ closedBall (0 : GlobalSelfPlumbing.Plane) (FiniteKinkPorts.outerRadius 1) := by
  have h8 : FiniteKinkPorts.outerRadius 1 = 8 := by norm_num [FiniteKinkPorts.outerRadius]
  rw [h8, mem_closedBall_zero_iff, mem_closedBall_zero_iff]
  constructor
  · intro h
    by_contra hz
    rw [not_le] at hz
    rw [baseNormalizer_outer hz.le] at h
    linarith
  · intro h
    by_contra hb
    rw [not_le] at hb
    have he := baseNormalizer_symm_outer hb.le
    rw [Homeomorph.symm_apply_apply] at he
    rw [← he] at hb
    linarith

/-- **The `n = 1` radial normalizer** of the compact handle. -/
def radialNormalizer : CompactHandle 1 ≃ₜ CompactHandle 1 :=
  (baseNormalizer.subtype (fun z => (baseNormalizer_mem_iff z).symm)).prodCongr (Homeomorph.refl _)

theorem radialNormalizer_parentOuter (p : FiniteKinkPorts.OuterTorus 1) :
    radialNormalizer (parentOuter p).val = (parentOuter p).val := by
  have hp : 8 ≤ ‖((p.1 : sphere (0 : GlobalSelfPlumbing.Plane) _) : GlobalSelfPlumbing.Plane)‖ := by
    rw [mem_sphere_zero_iff_norm.1 p.1.2]; norm_num [FiniteKinkPorts.outerRadius]
  exact Prod.ext (Subtype.ext (baseNormalizer_outer hp)) rfl

theorem radialNormalizer_target (s rL rN : Bool) (a : Parameters) :
    radialNormalizer (ActualBoundaryPsi.target s rL rN a) =
      multiTarget (fun _ : Fin 1 => s) (fun _ => rL) (fun _ => rN) 0 a := by
  have hb : ‖((ActualBoundaryPsi.target s rL rN a).1 : GlobalSelfPlumbing.Plane)‖ ≤ 4 :=
    (ActualBoundaryPsi.norm_target_base s rL rN a).trans (by norm_num)
  refine Prod.ext (Subtype.ext ?_) (multiTarget_one_normal s rL rN a).symm
  rw [multiTarget_one_base]
  exact baseNormalizer_inner hb

/-- Composing the TARGET with a handle homeomorphism that fixes the whole parent torus does not change the
framed-face shape. -/
theorem framedFaceStatement_target_comp_iff (K : CompactHandle 1 ≃ₜ CompactHandle 1)
    (hK : ∀ p : FiniteKinkPorts.OuterTorus 1, K (parentOuter p).val = (parentOuter p).val)
    (Φ T : Parameters → CompactHandle 1) :
    FramedFaceStatement Φ (fun a => K (T a)) ↔ FramedFaceStatement Φ T := by
  have hfix : ∀ p, boundaryRestrict K (parentOuter p) = parentOuter p := fun p => Subtype.ext (hK p)
  have hfix' : ∀ p, (boundaryRestrict K).symm (parentOuter p) = parentOuter p := by
    intro p
    rw [Homeomorph.symm_apply_eq, hfix]
  constructor
  · rintro ⟨H, hH, hface⟩
    refine ⟨H.trans (boundaryRestrict K).symm, fun p => ?_, fun a => ?_⟩
    · change (boundaryRestrict K).symm (H (parentOuter p)) = parentOuter p
      rw [hH, hfix']
    · obtain ⟨ha, he⟩ := hface a
      refine ⟨ha, ?_⟩
      change ((boundaryRestrict K).symm (H ⟨Φ a, ha⟩)).val = T a
      have hKT : K (T a) ∈ boundarySet 1 := by
        have h2 := (H ⟨Φ a, ha⟩).2
        change (H ⟨Φ a, ha⟩).val ∈ boundarySet 1 at h2
        rw [he] at h2
        exact h2
      have hy : H ⟨Φ a, ha⟩ = boundaryRestrict K ⟨T a, (homeomorph_mem_boundarySet_iff K (T a)).1 hKT⟩ :=
        Subtype.ext he
      rw [hy, Homeomorph.symm_apply_apply]
  · rintro ⟨H, hH, hface⟩
    refine ⟨H.trans (boundaryRestrict K), fun p => ?_, fun a => ?_⟩
    · change boundaryRestrict K (H (parentOuter p)) = parentOuter p
      rw [hH, hfix]
    · obtain ⟨ha, he⟩ := hface a
      refine ⟨ha, ?_⟩
      change K (H ⟨Φ a, ha⟩).val = K (T a)
      rw [he]

/-- **The `n = 1` normalization.** At `n = 1` the simultaneous statement is EQUIVALENT to the original
`FramedFaceStatement` with the corrected one-child target. -/
theorem multiChild_one_iff (s rL rN : Bool) :
    MultiChildFramedStatement (fun _ : Fin 1 => s) (fun _ => rL) (fun _ => rN) ↔
      FramedFaceStatement (actualCoface s) (ActualBoundaryPsi.target s rL rN) := by
  have hstep : MultiChildFramedStatement (fun _ : Fin 1 => s) (fun _ => rL) (fun _ => rN) ↔
      FramedFaceStatement (actualCoface s) (fun a => radialNormalizer (ActualBoundaryPsi.target s rL rN a)) := by
    simp only [radialNormalizer_target]
    constructor
    · rintro ⟨H, hH, hface⟩
      exact ⟨H, fun p => hH p, fun a => hface 0 a⟩
    · rintro ⟨H, hH, hface⟩
      refine ⟨H, fun p => hH p, fun k a => ?_⟩
      rw [Subsingleton.elim k 0]
      exact hface a
  rw [hstep, framedFaceStatement_target_comp_iff radialNormalizer radialNormalizer_parentOuter]

/-- The checkpoint forms at `n = 1`. -/
theorem correctedMultiChild_one_iff (s : Bool) :
    (∃ rL rN : Fin 1 → Bool, MultiChildFramedStatement (fun _ : Fin 1 => s) rL rN) ↔
      ∃ rL rN : Bool, FramedFaceStatement (actualCoface s) (ActualBoundaryPsi.target s rL rN) := by
  constructor
  · rintro ⟨rL, rN, h⟩
    have hL : rL = fun _ => rL 0 := funext fun j => by rw [Subsingleton.elim j 0]
    have hN : rN = fun _ => rN 0 := funext fun j => by rw [Subsingleton.elim j 0]
    rw [hL, hN] at h
    exact ⟨rL 0, rN 0, (multiChild_one_iff s (rL 0) (rN 0)).1 h⟩
  · rintro ⟨rL, rN, h⟩
    exact ⟨fun _ => rL, fun _ => rN, (multiChild_one_iff s rL rN).2 h⟩

end Poincare4D.ActualMultiChildFramed
