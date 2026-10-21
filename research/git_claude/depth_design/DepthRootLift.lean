import DepthPasting

/-!
# CL-ACTUAL-DEPTH-DESIGN, CP2a: the finite-depth family on the root boundary sphere, on the original `nodeEmbedding`

Root dispatch `8bac9e4f6`. CP2 builds the family in the coface parameters of the root. Here it is lifted to the root
boundary sphere and stated on the ORIGINAL tree cofaces `nodeEmbedding T d w (cofaceParam _ a)`.

* `exists_lift`: a parameter homeomorphism `G` that fixes the boundary torus pointwise lifts to ONE homeomorphism of
  `BoundarySphere n`. The lift is the identity on the whole attaching solid torus `{‖base‖ = outerRadius n}` and
  equals `cofaceMap ∘ G ∘ cofaceMap⁻¹` on the coattaching solid torus. The two pieces are pasted along the explicit
  torus, by the receipt-99 gluing.
* `actualPoint T d w a` is the original coface point `nodeEmbedding T d w (cofaceParam _ a)` in the root boundary
  sphere, and `standardPoint T d w a` is its standard counterpart.
* **`rootDepthDesign`**: for every signed finitely branching `LevelTree` there is a family `H D` of homeomorphisms of
  the root boundary sphere such that:
  - each `H D` fixes the root's whole attaching solid torus pointwise;
  - for every `d ≤ D`, it carries every actual depth-`d` coattaching torus SETWISE onto its standard tube;
  - it keeps the exact original marking on each tube's boundary torus;
  - it is pointwise at the deepest level;
  - each step `H (D+1) ∘ (H D)⁻¹` is the identity off the standard depth-`D` tubes.

Finite only. Not claimed: a limit, infinite convergence, diameter decay, smoothness, six-stage control, Casson
standardness, DET or Poincaré.
-/

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096

namespace Poincare4D.ActualDepthDesign

open Set Metric Topology Function
open Poincare4D.ActualSignedRamifiedDesignBridge
open Poincare4D.ActualMultiChildFramed
open Poincare4D.CassonDesignRealization.ArbitraryFinite (CompactHandle)
open Poincare4D.FiniteBranchingPlumbingTower (LevelTree Vertex rootVertex rootVertex_unique)

/-! ### Lifting a boundary-fixing parameter homeomorphism to the boundary sphere -/

section Lift

variable (n : ℕ)

/-- The attaching solid torus of the boundary sphere: the base on the outer circle. -/
def AttachPart : Set (BoundarySphere n) :=
  {x | ‖((x.1 : CompactHandle n).1 : ℂ)‖ = FiniteKinkPorts.outerRadius n}

instance compactBoundarySphere : CompactSpace (BoundarySphere n) :=
  isCompact_iff_compactSpace.mp (isClosed_boundarySet n).isCompact

instance compactAttachPart : CompactSpace (AttachPart n) :=
  isCompact_iff_compactSpace.mp
    (isClosed_eq (continuous_norm.comp (continuous_subtype_val.comp (continuous_fst.comp continuous_subtype_val)))
      continuous_const).isCompact

/-- The lift pieces: the attaching solid torus and the coface parameters. -/
abbrev LiftPieces := AttachPart n ⊕ Parameters

/-- The position. -/
def liftE : LiftPieces n → BoundarySphere n := Sum.elim (fun x => (x : BoundarySphere n)) (fun a => (cofaceMap n a).1)

/-- The value. -/
def liftV (G : Parameters ≃ₜ Parameters) : LiftPieces n → BoundarySphere n :=
  Sum.elim (fun x => (x : BoundarySphere n)) (fun a => (cofaceMap n (G a)).1)

theorem continuous_liftE : Continuous (liftE n) :=
  continuous_sumElim.2 ⟨continuous_subtype_val, continuous_subtype_val.comp (continuous_cofaceMap n)⟩

theorem continuous_liftV (G : Parameters ≃ₜ Parameters) : Continuous (liftV n G) :=
  continuous_sumElim.2 ⟨continuous_subtype_val, continuous_subtype_val.comp ((continuous_cofaceMap n).comp G.continuous)⟩

/-- A coface point whose base is on the outer circle has its parameter on the boundary torus. -/
theorem boundaryP_of_cofaceBase (a : Parameters)
    (h : ‖(((cofaceMap n a).1.1 : CompactHandle n).1 : ℂ)‖ = FiniteKinkPorts.outerRadius n) : a ∈ boundaryP := by
  have hR := FiniteKinkPorts.outerRadius_pos n
  change ‖(FiniteKinkPorts.outerRadius n / 2) • (a.2 : ℂ)‖ = _ at h
  rw [norm_smul, Real.norm_of_nonneg (div_pos hR two_pos).le] at h
  change ‖(a.2 : ℂ)‖ = 2
  have h' : FiniteKinkPorts.outerRadius n * (‖(a.2 : ℂ)‖ - 2) = 0 := by linarith
  rcases mul_eq_zero.1 h' with h0 | h0
  · exact absurd h0 hR.ne'
  · linarith

theorem surjective_liftE : Surjective (liftE n) := by
  intro x
  rcases x.2 with hb | hn
  · exact ⟨Sum.inl ⟨x, hb⟩, rfl⟩
  · exact ⟨Sum.inr (cofaceInv n ⟨x, hn⟩), congrArg Subtype.val (cofaceMap_cofaceInv n ⟨x, hn⟩)⟩

theorem surjective_liftV (G : Parameters ≃ₜ Parameters) : Surjective (liftV n G) := by
  intro x
  rcases x.2 with hb | hn
  · exact ⟨Sum.inl ⟨x, hb⟩, rfl⟩
  · refine ⟨Sum.inr (G.symm (cofaceInv n ⟨x, hn⟩)), ?_⟩
    change (cofaceMap n (G (G.symm (cofaceInv n ⟨x, hn⟩)))).1 = x
    rw [Homeomorph.apply_symm_apply]
    exact congrArg Subtype.val (cofaceMap_cofaceInv n ⟨x, hn⟩)

theorem lift_compat (G : Parameters ≃ₜ Parameters) (hG : ∀ a ∈ boundaryP, G a = a) :
    ∀ p p' : LiftPieces n, liftE n p = liftE n p' → liftV n G p = liftV n G p' := by
  have hmix : ∀ (x : AttachPart n) (a : Parameters), (x : BoundarySphere n) = (cofaceMap n a).1 →
      (x : BoundarySphere n) = (cofaceMap n (G a)).1 := by
    intro x a h
    have ha : a ∈ boundaryP := boundaryP_of_cofaceBase n a (h ▸ x.2)
    rw [hG a ha, h]
  rintro (x | a) (x' | a') h
  · exact h
  · exact hmix x a' h
  · exact (hmix x' a h.symm).symm
  · have ha : a = a' := injective_cofaceMap n (Subtype.ext h)
    rw [ha]

theorem lift_sep (G : Parameters ≃ₜ Parameters) (hG : ∀ a ∈ boundaryP, G a = a) :
    ∀ p p' : LiftPieces n, liftV n G p = liftV n G p' → liftE n p = liftE n p' := by
  have hmix : ∀ (x : AttachPart n) (a : Parameters), (x : BoundarySphere n) = (cofaceMap n (G a)).1 →
      (x : BoundarySphere n) = (cofaceMap n a).1 := by
    intro x a h
    have ha : G a ∈ boundaryP := boundaryP_of_cofaceBase n (G a) (h ▸ x.2)
    have hGa : G a = a := by
      have h1 : G.symm (G a) = G a := by rw [Homeomorph.symm_apply_eq, hG (G a) ha]
      rw [Homeomorph.symm_apply_apply] at h1
      exact h1.symm
    rw [← hGa, h]
  rintro (x | a) (x' | a') h
  · exact h
  · exact hmix x a' h
  · exact (hmix x' a h.symm).symm
  · have ha : G a = G a' := injective_cofaceMap n (Subtype.ext h)
    rw [G.injective ha]

/-- **The lift**: a boundary-fixing parameter homeomorphism becomes one homeomorphism of the boundary sphere, the
identity on the attaching solid torus. -/
theorem exists_lift (G : Parameters ≃ₜ Parameters) (hG : ∀ a ∈ boundaryP, G a = a) :
    ∃ H : BoundarySphere n ≃ₜ BoundarySphere n,
      (∀ x : BoundarySphere n, ‖((x.1 : CompactHandle n).1 : ℂ)‖ = FiniteKinkPorts.outerRadius n → H x = x) ∧
      ∀ a : Parameters, H (cofaceMap n a).1 = (cofaceMap n (G a)).1 := by
  obtain ⟨χ, hχc, hχ⟩ := ActualBoundaryPsi.exists_glue (continuous_liftE n) (continuous_liftV n G)
    (surjective_liftE n) (lift_compat n G hG)
  have hinj := ActualBoundaryPsi.glue_injective (surjective_liftE n) (lift_sep n G hG) hχ
  have hsurj : Surjective χ := fun y => by
    obtain ⟨p, hp⟩ := surjective_liftV n G y
    exact ⟨liftE n p, (hχ p).trans hp⟩
  refine ⟨hχc.homeoOfEquivCompactToT2 (f := Equiv.ofBijective χ ⟨hinj, hsurj⟩), fun x hx => ?_, fun a => hχ (Sum.inr a)⟩
  exact hχ (Sum.inl ⟨x, hx⟩)

end Lift

/-! ### The family on the original tree cofaces in the root boundary sphere -/

/-- The kink count of the root handle. -/
abbrev rootN (T : LevelTree) : ℕ := T.kinkCount 0 (rootVertex T)

theorem nodeEmbedding_coface_mem (T : LevelTree) (d : ℕ) (w : Vertex T d) (a : Parameters) :
    CassonDesignRealization.ArbitraryTree.nodeEmbedding T d w (cofaceParam (T.kinkCount d w) a) ∈
      boundarySet (rootN T) := by
  rw [nodeEmbedding_cofaceParam]
  exact Or.inr (cofaceParam_normal _ _)

/-- **The ORIGINAL coface point** of vertex `w`: `nodeEmbedding T d w (cofaceParam _ a)` in the root boundary sphere. -/
def actualPoint (T : LevelTree) (d : ℕ) (w : Vertex T d) (a : Parameters) : BoundarySphere (rootN T) :=
  ⟨_, nodeEmbedding_coface_mem T d w a⟩

/-- The standard counterpart: the standard pattern path, read in the root's coattaching solid torus. -/
def standardPoint (T : LevelTree) (d : ℕ) (w : Vertex T d) (a : Parameters) : BoundarySphere (rootN T) :=
  (cofaceMap (rootN T) (stdPath T d w a)).1

theorem actualPoint_eq (T : LevelTree) (d : ℕ) (w : Vertex T d) (a : Parameters) :
    actualPoint T d w a = (cofaceMap (rootN T) (actPath T d w a)).1 :=
  Subtype.ext (nodeEmbedding_cofaceParam T d w a)

/-- **The finite-depth family on the root boundary sphere**, on the original tree cofaces, for every signed finitely
branching level tree. -/
theorem rootDepthDesign (T : LevelTree) :
    ∃ H : ℕ → BoundarySphere (rootN T) ≃ₜ BoundarySphere (rootN T),
      (∀ (D : ℕ) (p : FiniteKinkPorts.OuterTorus (rootN T)), H D (parentOuterN p) = parentOuterN p) ∧
      (∀ D, ∀ d ≤ D, ∀ w : Vertex T d, H D '' range (actualPoint T d w) = range (standardPoint T d w)) ∧
      (∀ D, ∀ d ≤ D, ∀ (w : Vertex T d) (a : Parameters), a ∈ boundaryP →
        H D (actualPoint T d w a) = standardPoint T d w a) ∧
      (∀ (D : ℕ) (w : Vertex T D) (a : Parameters), H D (actualPoint T D w a) = standardPoint T D w a) ∧
      ∀ (D : ℕ) (y : BoundarySphere (rootN T)), (∀ w : Vertex T D, y ∉ range (standardPoint T D w)) →
        H (D + 1) ((H D).symm y) = y := by
  have hlift := fun D => exists_lift (rootN T) (designMap T D) (designMap_design T D).outer
  choose H hA hC using hlift
  have hcomp : ∀ (D : ℕ) (f : Parameters → Parameters),
      (H D) ∘ (fun a => (cofaceMap (rootN T) (f a)).1) = fun a => (cofaceMap (rootN T) (designMap T D (f a))).1 :=
    fun D f => funext fun a => hC D (f a)
  refine ⟨H, fun D p => hA D _ (mem_sphere_zero_iff_norm.1 p.1.2), fun D d hd w => ?_, fun D d hd w a ha => ?_,
    fun D w a => ?_, fun D y hy => ?_⟩
  · have hact : actualPoint T d w = fun a => (cofaceMap (rootN T) (actPath T d w a)).1 :=
      funext (actualPoint_eq T d w)
    rw [hact, ← range_comp, hcomp D (actPath T d w)]
    have hset := (designMap_design T D).setwise d hd w
    ext y
    constructor
    · rintro ⟨a, rfl⟩
      have hm : designMap T D (actPath T d w a) ∈ range (stdPath T d w) := hset ▸ ⟨_, ⟨a, rfl⟩, rfl⟩
      obtain ⟨b, hb⟩ := hm
      exact ⟨b, by simp only [standardPoint]; rw [hb]⟩
    · rintro ⟨b, rfl⟩
      have hm : stdPath T d w b ∈ designMap T D '' range (actPath T d w) := hset.symm ▸ ⟨b, rfl⟩
      obtain ⟨_, ⟨a, rfl⟩, he⟩ := hm
      exact ⟨a, by simp only [standardPoint]; rw [he]⟩
  · rw [actualPoint_eq, hC D, (designMap_design T D).marking d hd w a ha]
    rfl
  · rw [actualPoint_eq, hC D, (designMap_design T D).deepest w a]
    rfl
  · rcases y.2 with hb | hn
    · rw [(Homeomorph.symm_apply_eq _).2 (hA D y hb).symm, hA (D + 1) y hb]
    · set c := cofaceInv (rootN T) ⟨y, hn⟩ with hcdef
      have hyc : y = (cofaceMap (rootN T) c).1 := (congrArg Subtype.val (cofaceMap_cofaceInv _ ⟨y, hn⟩)).symm
      have hcoff : c ∉ stdTubes T D := by
        intro hmem
        obtain ⟨w, b, hb⟩ := mem_iUnion.1 hmem
        apply hy w
        refine ⟨b, ?_⟩
        rw [hyc, ← hb]
        rfl
      have hsymm : (H D).symm y = (cofaceMap (rootN T) ((designMap T D).symm c)).1 := by
        rw [Homeomorph.symm_apply_eq, hC D, Homeomorph.apply_symm_apply, hyc]
      rw [hsymm, hC (D + 1), designMap_support T D c hcoff, hyc]

end Poincare4D.ActualDepthDesign
