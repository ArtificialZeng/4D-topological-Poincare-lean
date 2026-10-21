import ActualMultiChildTreeNodes

/-!
# CL-ACTUAL-MULTICHILD-FRAMED, MC4: the pattern form, rel boundary, in coface parameters

Root dispatch `7ae03052c`. CP2 and MC3 give, at every node, ONE homeomorphism `H` of the parent boundary that fixes
the WHOLE attaching solid torus `{‖base‖ = outerRadius}` pointwise. This file shows that `H` therefore restricts to
the complementary COATTACHING solid torus `CofacePart n = {‖normal‖ = normalRadius}`, fixing its boundary torus. In
the literal coface parameters `cofaceParam n : Parameters → CofacePart n`, it is a pattern homeomorphism of
`Parameters = Angle × closedBall 0 2` rel `Angle × sphere 0 2`:

* `cofaceHomeomorph n : Parameters ≃ₜ CofacePart n`. It is the original `cofaceParam`, and its inverse is explicit:
  `cofaceHomeomorph_symm_apply` gives `(arg normal, (2 / outerRadius n) • base)`;
* `fix_coface`, `restrictCoface`: any parent-fixing boundary homeomorphism preserves `CofacePart n`;
* `patternAct sign k`: the ACTUAL pattern of child `k` in the parent's coattaching solid torus, in coface parameters.
  `patternStd sign rL rN k` is the STANDARD pattern, i.e. the target tube. `patternStd_eq` gives its explicit formula;
* **`nodePattern_of_framed`**: every `MultiChildFramedStatement` gives `P : Parameters ≃ₜ Parameters` fixing
  `Angle × sphere 0 2` pointwise, with `P ∘ patternAct k = patternStd k` for all children simultaneously.
  `nodePattern_of_product` and `tree_nodePattern` are the conditional forms, at every node of every level tree;
* **`nodeEmbedding_child_pattern`**: the actual tree recursion in pattern coordinates. In the root handle, the
  coattaching solid torus of the child at kink `k` of `v` is `v`'s own coattaching solid torus composed with
  `patternAct (T.sign d v) k`.

This is the per-node input of a depth recursion. Not claimed: compatible choices through depth, the τ-labelled
six-stage control, radial coherence, Thm 5.1 control, `FullProductExists`, Casson standardness, DET, Poincaré.
-/

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096

namespace Poincare4D.ActualMultiChildFramed

open Set Metric Topology
open DifferentialGeometry.Topology
open Poincare4D.ActualSignedRamifiedDesignBridge
open Poincare4D.ActualFilledCutBallBoundary
open Poincare4D.CassonDesignRealization.ArbitraryFinite
open Poincare4D.FiniteBranchingPlumbingTower (LevelTree Vertex childCount)

variable {n : ℕ}

/-! ### The coattaching solid torus and its literal parameters -/

/-- The coattaching solid torus of the boundary: the normal lies on the normal circle. -/
abbrev CofacePart (q : ℕ) : Type :=
  {x : BoundarySphere q // ‖((x.1 : CompactHandle q).2 : ℂ)‖ = GlobalSelfPlumbing.normalRadius}

theorem cofaceParam_normal (q : ℕ) (a : Parameters) :
    ‖((cofaceParam q a).2 : ℂ)‖ = GlobalSelfPlumbing.normalRadius := by
  change ‖GlobalSelfPlumbing.normalRadius • ((a.1.toCircle : Circle) : ℂ)‖ = _
  rw [norm_smul, Circle.norm_coe, mul_one,
    Real.norm_of_nonneg (by norm_num [GlobalSelfPlumbing.normalRadius])]

/-- The literal coface parametrization, onto the coattaching solid torus. -/
def cofaceMap (q : ℕ) (a : Parameters) : CofacePart q :=
  ⟨⟨cofaceParam q a, Or.inr (cofaceParam_normal q a)⟩, cofaceParam_normal q a⟩

theorem continuous_cofaceMap (q : ℕ) : Continuous (cofaceMap q) :=
  ((continuous_cofaceParam q).subtype_mk _).subtype_mk _

theorem injective_cofaceMap (q : ℕ) : Function.Injective (cofaceMap q) := by
  intro a b h
  have h' : cofaceParam q a = cofaceParam q b := congrArg (fun x : CofacePart q => (x.1.1 : CompactHandle q)) h
  have h1 : ((cofaceParam q a).1 : ℂ) = (cofaceParam q b).1 :=
    congrArg (fun x : CompactHandle q => (x.1 : ℂ)) h'
  have h2 : ((cofaceParam q a).2 : ℂ) = (cofaceParam q b).2 :=
    congrArg (fun x : CompactHandle q => (x.2 : ℂ)) h'
  change (FiniteKinkPorts.outerRadius q / 2) • (a.2 : ℂ) = (FiniteKinkPorts.outerRadius q / 2) • (b.2 : ℂ) at h1
  change GlobalSelfPlumbing.normalRadius • ((a.1.toCircle : Circle) : ℂ) =
    GlobalSelfPlumbing.normalRadius • ((b.1.toCircle : Circle) : ℂ) at h2
  have hr : FiniteKinkPorts.outerRadius q / 2 ≠ 0 := (div_pos (FiniteKinkPorts.outerRadius_pos q) two_pos).ne'
  have hn : GlobalSelfPlumbing.normalRadius ≠ 0 := by norm_num [GlobalSelfPlumbing.normalRadius]
  have ha2 : (a.2 : ℂ) = b.2 := smul_right_injective ℂ hr h1
  have hc : ((a.1.toCircle : Circle) : ℂ) = b.1.toCircle := smul_right_injective ℂ hn h2
  exact Prod.ext (ActualBoundaryPsi.toCircle_inj' (Subtype.ext hc)) (Subtype.ext ha2)

theorem cofaceInv_mem (q : ℕ) (x : CofacePart q) :
    (2 / FiniteKinkPorts.outerRadius q) • ((x.1.1 : CompactHandle q).1 : ℂ) ∈ closedBall (0 : ℂ) 2 := by
  have hR := FiniteKinkPorts.outerRadius_pos q
  have hx := mem_closedBall_zero_iff.1 (x.1.1 : CompactHandle q).1.2
  rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg (div_pos two_pos hR).le]
  calc 2 / FiniteKinkPorts.outerRadius q * ‖((x.1.1 : CompactHandle q).1 : ℂ)‖
      ≤ 2 / FiniteKinkPorts.outerRadius q * FiniteKinkPorts.outerRadius q :=
        mul_le_mul_of_nonneg_left hx (div_pos two_pos hR).le
    _ = 2 := div_mul_cancel₀ 2 hR.ne'

/-- The explicit inverse of the coface parametrization. -/
def cofaceInv (q : ℕ) (x : CofacePart q) : Parameters :=
  (((((x.1.1 : CompactHandle q).2 : ℂ)).arg : Real.Angle),
    ⟨(2 / FiniteKinkPorts.outerRadius q) • ((x.1.1 : CompactHandle q).1 : ℂ), cofaceInv_mem q x⟩)

theorem cofaceMap_cofaceInv (q : ℕ) (x : CofacePart q) : cofaceMap q (cofaceInv q x) = x := by
  have hR := FiniteKinkPorts.outerRadius_pos q
  apply Subtype.ext; apply Subtype.ext
  apply Prod.ext
  · apply Subtype.ext
    change (FiniteKinkPorts.outerRadius q / 2) • ((2 / FiniteKinkPorts.outerRadius q) •
      ((x.1.1 : CompactHandle q).1 : ℂ)) = ((x.1.1 : CompactHandle q).1 : ℂ)
    rw [smul_smul, div_mul_div_comm, mul_comm (FiniteKinkPorts.outerRadius q) 2,
      div_self (mul_ne_zero two_ne_zero hR.ne'), one_smul]
  · apply Subtype.ext
    change GlobalSelfPlumbing.normalRadius •
      ((((((x.1.1 : CompactHandle q).2 : ℂ)).arg : Real.Angle).toCircle : Circle) : ℂ) =
        ((x.1.1 : CompactHandle q).2 : ℂ)
    rw [Real.Angle.toCircle_coe, Circle.coe_exp, Complex.real_smul]
    have h := Complex.norm_mul_exp_arg_mul_I ((x.1.1 : CompactHandle q).2 : ℂ)
    rw [x.2] at h
    exact h

theorem surjective_cofaceMap (q : ℕ) : Function.Surjective (cofaceMap q) :=
  fun x => ⟨cofaceInv q x, cofaceMap_cofaceInv q x⟩

/-- **The coattaching solid torus, in its literal parameters.** -/
def cofaceHomeomorph (q : ℕ) : Parameters ≃ₜ CofacePart q :=
  (continuous_cofaceMap q).homeoOfEquivCompactToT2
    (f := Equiv.ofBijective (cofaceMap q) ⟨injective_cofaceMap q, surjective_cofaceMap q⟩)

theorem cofaceHomeomorph_apply (q : ℕ) (a : Parameters) :
    ((cofaceHomeomorph q a).1.1 : CompactHandle q) = cofaceParam q a := rfl

theorem cofaceHomeomorph_symm_apply (q : ℕ) (x : CofacePart q) :
    (cofaceHomeomorph q).symm x = cofaceInv q x :=
  (cofaceHomeomorph q).symm_apply_eq.2 (cofaceMap_cofaceInv q x).symm

/-! ### Parent-fixing homeomorphisms preserve the coattaching solid torus -/

theorem fix_coface (H : BoundarySphere n ≃ₜ BoundarySphere n)
    (hP : ∀ p : FiniteKinkPorts.OuterTorus n, H (parentOuterN p) = parentOuterN p) (x : BoundarySphere n)
    (hx : ‖((x.1 : CompactHandle n).2 : ℂ)‖ = GlobalSelfPlumbing.normalRadius) :
    ‖(((H x).1 : CompactHandle n).2 : ℂ)‖ = GlobalSelfPlumbing.normalRadius := by
  by_cases hb : ‖((x.1 : CompactHandle n).1 : ℂ)‖ = FiniteKinkPorts.outerRadius n
  · have hxp : x = parentOuterN (⟨((x.1 : CompactHandle n).1 : GlobalSelfPlumbing.Plane),
        mem_sphere_zero_iff_norm.2 hb⟩, (x.1 : CompactHandle n).2) :=
      Subtype.ext (Prod.ext (Subtype.ext rfl) rfl)
    rw [hxp, hP]
    rw [hxp] at hx
    exact hx
  · rcases (H x).2 with h8 | hn
    · exfalso
      have hq : H x = parentOuterN (⟨(((H x).1 : CompactHandle n).1 : GlobalSelfPlumbing.Plane),
          mem_sphere_zero_iff_norm.2 h8⟩, ((H x).1 : CompactHandle n).2) :=
        Subtype.ext (Prod.ext (Subtype.ext rfl) rfl)
      rw [← hP] at hq
      have hxq := H.injective hq
      apply hb
      rw [hxq]
      exact h8
    · exact hn

theorem symm_fix (H : BoundarySphere n ≃ₜ BoundarySphere n)
    (hP : ∀ p : FiniteKinkPorts.OuterTorus n, H (parentOuterN p) = parentOuterN p)
    (p : FiniteKinkPorts.OuterTorus n) : H.symm (parentOuterN p) = parentOuterN p :=
  H.symm_apply_eq.2 (hP p).symm

/-- The restriction of a parent-fixing boundary homeomorphism to the coattaching solid torus. -/
def restrictCoface (H : BoundarySphere n ≃ₜ BoundarySphere n)
    (hP : ∀ p : FiniteKinkPorts.OuterTorus n, H (parentOuterN p) = parentOuterN p) :
    CofacePart n ≃ₜ CofacePart n :=
  H.subtype (fun x => ⟨fun h => fix_coface H hP x h, fun h => by
    have h' := fix_coface H.symm (symm_fix H hP) (H x) h
    rwa [Homeomorph.symm_apply_apply] at h'⟩)

theorem restrictCoface_apply (H : BoundarySphere n ≃ₜ BoundarySphere n)
    (hP : ∀ p : FiniteKinkPorts.OuterTorus n, H (parentOuterN p) = parentOuterN p) (x : CofacePart n) :
    (restrictCoface H hP x).1 = H x.1 := rfl

/-! ### The actual and the standard patterns -/

theorem multiCoface_normal (sign : Fin n → Bool) (k : Fin n) (a : Parameters) :
    ‖((multiCoface sign k a).2 : ℂ)‖ = GlobalSelfPlumbing.normalRadius := by
  rw [multiCoface_eq_block, finitePair_block]
  change ‖((phaseDiskHomeomorph (innerPhaseExtension sign k)
    (localPair sign k (localCoface sign k a))).2 : GlobalSelfPlumbing.Plane)‖ = _
  rw [phase_norm]
  exact localCoface_mem_BlockB sign k a

theorem multiTarget_normal (sign rL rN : Fin n → Bool) (k : Fin n) (a : Parameters) :
    ‖((multiTarget sign rL rN k a).2 : ℂ)‖ = GlobalSelfPlumbing.normalRadius := by
  change ‖((phaseDiskHomeomorph (innerPhaseExtension sign k)
    (ActualBoundaryPsi.target (sign k) (rL k) (rN k) a)).2 : GlobalSelfPlumbing.Plane)‖ = _
  rw [phase_norm]
  exact cofaceParam_normal 1 _

/-- **The actual pattern** of child `k` in the parent's coattaching solid torus, in coface parameters. -/
def patternAct (sign : Fin n → Bool) (k : Fin n) (a : Parameters) : Parameters :=
  (cofaceHomeomorph n).symm ⟨⟨multiCoface sign k a, multiCoface_mem_boundary sign k a⟩, multiCoface_normal sign k a⟩

/-- **The standard pattern**: the target tube of child `k`, in coface parameters. -/
def patternStd (sign rL rN : Fin n → Bool) (k : Fin n) (a : Parameters) : Parameters :=
  (cofaceHomeomorph n).symm
    ⟨⟨multiTarget sign rL rN k a, Or.inr (multiTarget_normal sign rL rN k a)⟩, multiTarget_normal sign rL rN k a⟩

theorem cofaceParam_patternAct (sign : Fin n → Bool) (k : Fin n) (a : Parameters) :
    cofaceParam n (patternAct sign k a) = multiCoface sign k a :=
  congrArg (fun x : CofacePart n => (x.1.1 : CompactHandle n)) ((cofaceHomeomorph n).apply_symm_apply _)

theorem cofaceParam_patternStd (sign rL rN : Fin n → Bool) (k : Fin n) (a : Parameters) :
    cofaceParam n (patternStd sign rL rN k a) = multiTarget sign rL rN k a :=
  congrArg (fun x : CofacePart n => (x.1.1 : CompactHandle n)) ((cofaceHomeomorph n).apply_symm_apply _)

/-- The standard pattern is explicit: the angle of the target normal and the rescaled target base. -/
theorem patternStd_eq (sign rL rN : Fin n → Bool) (k : Fin n) (a : Parameters) :
    patternStd sign rL rN k a =
      cofaceInv n ⟨⟨multiTarget sign rL rN k a, Or.inr (multiTarget_normal sign rL rN k a)⟩,
        multiTarget_normal sign rL rN k a⟩ :=
  cofaceHomeomorph_symm_apply n _

/-- **The pattern form of the framed comparison**: a homeomorphism of the coface parameters, rel their boundary
torus, carrying every actual child pattern onto its standard pattern simultaneously. -/
theorem nodePattern_of_framed (sign rL rN : Fin n → Bool) (h : MultiChildFramedStatement sign rL rN) :
    ∃ P : Parameters ≃ₜ Parameters,
      (∀ a : Parameters, ‖(a.2 : ℂ)‖ = 2 → P a = a) ∧
      ∀ (k : Fin n) (a : Parameters), P (patternAct sign k a) = patternStd sign rL rN k a := by
  obtain ⟨H, hP, hC⟩ := h
  refine ⟨(cofaceHomeomorph n).trans ((restrictCoface H hP).trans (cofaceHomeomorph n).symm), fun a ha => ?_,
    fun k a => ?_⟩
  · have hb : ‖((cofaceParam n a).1 : ℂ)‖ = FiniteKinkPorts.outerRadius n := by
      change ‖(FiniteKinkPorts.outerRadius n / 2) • (a.2 : ℂ)‖ = _
      rw [norm_smul, ha, Real.norm_of_nonneg (div_pos (FiniteKinkPorts.outerRadius_pos n) two_pos).le]
      ring
    have hfix : restrictCoface H hP (cofaceHomeomorph n a) = cofaceHomeomorph n a := by
      apply Subtype.ext
      rw [restrictCoface_apply]
      have hxp : (cofaceHomeomorph n a).1 = parentOuterN (⟨((cofaceParam n a).1 : GlobalSelfPlumbing.Plane),
          mem_sphere_zero_iff_norm.2 hb⟩, (cofaceParam n a).2) :=
        Subtype.ext (Prod.ext (Subtype.ext rfl) rfl)
      rw [hxp, hP]
    show (cofaceHomeomorph n).symm (restrictCoface H hP (cofaceHomeomorph n a)) = a
    rw [hfix, Homeomorph.symm_apply_apply]
  · obtain ⟨ha, hH⟩ := hC k a
    show (cofaceHomeomorph n).symm (restrictCoface H hP (cofaceHomeomorph n (patternAct sign k a))) = _
    rw [patternAct, Homeomorph.apply_symm_apply]
    unfold patternStd
    congr 1
    apply Subtype.ext
    rw [restrictCoface_apply]
    apply Subtype.ext
    exact hH

/-- The pattern form at the child signs, conditional on Codex's window product. -/
theorem nodePattern_of_product (sign : Fin n → Bool)
    (hΦ : ∀ k, ActualBoundaryPsi.TargetWindowProduct.FullProductExists (sign k)) :
    ∃ P : Parameters ≃ₜ Parameters,
      (∀ a : Parameters, ‖(a.2 : ℂ)‖ = 2 → P a = a) ∧
      ∀ (k : Fin n) (a : Parameters), P (patternAct sign k a) = patternStd sign (fun _ => true) sign k a :=
  nodePattern_of_framed sign _ _ (multiChildFramed_of_product sign hΦ)

/-! ### The tree recursion in pattern coordinates -/

/-- **The actual tree recursion in coface parameters**: the child at kink `k` of `v` has coattaching solid torus
`v`'s coattaching solid torus composed with the actual pattern `patternAct (T.sign d v) k`. -/
theorem nodeEmbedding_child_pattern (T : LevelTree) (d : ℕ) (v : Vertex T d) (k : Fin (T.kinkCount d v))
    (a : Parameters) :
    CassonDesignRealization.ArbitraryTree.nodeEmbedding T (d + 1) ((T.children d).symm ⟨v, k⟩)
        (cofaceParam (T.kinkCount (d + 1) ((T.children d).symm ⟨v, k⟩)) a) =
      CassonDesignRealization.ArbitraryTree.nodeEmbedding T d v
        (cofaceParam (T.kinkCount d v) (patternAct (T.sign d v) k a)) := by
  rw [nodeEmbedding_child_coface, treeCoface_eq, cofaceParam_patternAct]

/-- **The pattern form at every node of every level tree**, from the window product at both signs. -/
theorem tree_nodePattern (hΦ : ∀ s : Bool, ActualBoundaryPsi.TargetWindowProduct.FullProductExists s)
    (T : LevelTree) (d : ℕ) (v : Vertex T d) :
    ∃ P : Parameters ≃ₜ Parameters,
      (∀ a : Parameters, ‖(a.2 : ℂ)‖ = 2 → P a = a) ∧
      ∀ (k : Fin (T.kinkCount d v)) (a : Parameters),
        P (patternAct (T.sign d v) k a) = patternStd (T.sign d v) (fun _ => true) (T.sign d v) k a :=
  nodePattern_of_product (T.sign d v) (fun _ => hΦ _)

end Poincare4D.ActualMultiChildFramed
