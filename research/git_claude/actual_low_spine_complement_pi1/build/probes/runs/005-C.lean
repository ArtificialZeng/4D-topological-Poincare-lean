import LowSpinePi1Target
import SpineFaithful
import ChildTorus
import PositiveRayOpen
import Poincare4D.FinitePeripheralHomotopy
import DifferentialGeometry.Topology.Homotopy.SquareBoundary

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false
namespace Poincare4D.ActualLowSpinePi1Proof
open Set Topology Function unitInterval
open FiniteBranchingPlumbingTower (LevelTree Vertex rootVertex rootVertex_unique)
open CassonDesignRealization.ArbitraryTree.InfiniteCorrected (BlockUnion blockIn)
open ThreeStageMeridian
open ActualLowSpinePi1Next
open ActualReembeddingContract (PositiveBoundary positiveBoundary negativeFace)
open ActualPlumbingMappingCylinder (PositiveTime unitTime)
open ActualKinkyBlockMappingCylinder (positiveRay blockRay)
open ActualPositiveRayOpenProof (coreCompl)
open DifferentialGeometry.Topology (square_boundary_homotopic)

/-! ## Generic path-level criteria -/

section Generic
variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

theorem map_fromPath (f : C(X, Y)) {x : X} (γ : Path x x) :
    FundamentalGroup.map f x (FundamentalGroup.fromPath ⟦γ⟧) =
      FundamentalGroup.fromPath ⟦γ.map f.continuous⟧ := rfl

theorem fromPath_toPath {x : X} (g : FundamentalGroup X x) :
    FundamentalGroup.fromPath (FundamentalGroup.toPath g) = g := rfl

theorem map_surjective_of_paths (f : C(X, Y)) (x : X)
    (h : ∀ γ : Path (f x) (f x), ∃ γ' : Path x x, (γ'.map f.continuous).Homotopic γ) :
    Surjective (FundamentalGroup.map f x) := by
  intro g
  obtain ⟨γ, hγ⟩ := Quotient.exists_rep (FundamentalGroup.toPath g)
  obtain ⟨γ', h'⟩ := h γ
  refine ⟨FundamentalGroup.fromPath ⟦γ'⟧, ?_⟩
  rw [map_fromPath, ← fromPath_toPath g, ← hγ]
  exact congrArg _ (Quotient.sound h')

theorem map_injective_of_paths (f : C(X, Y)) (x : X)
    (h : ∀ γ : Path x x, (γ.map f.continuous).Homotopic (Path.refl (f x)) → γ.Homotopic (Path.refl x)) :
    Injective (FundamentalGroup.map f x) := by
  rw [injective_iff_map_eq_one]
  intro g hg
  obtain ⟨γ, hγ⟩ := Quotient.exists_rep (FundamentalGroup.toPath g)
  rw [← fromPath_toPath g, ← hγ] at hg ⊢
  rw [map_fromPath] at hg
  have h0 : (⟦γ.map f.continuous⟧ : Path.Homotopic.Quotient (f x) (f x)) = ⟦Path.refl (f x)⟧ :=
    congrArg FundamentalGroup.toPath hg
  have h1 : (γ.map f.continuous).Homotopic (Path.refl (f x)) := Quotient.exact h0
  exact congrArg _ (Quotient.sound (h γ h1))

/-- Conjugation from a square: `γ·β ≃ β·γ₁` gives `γ ≃ β·γ₁·β⁻¹`. -/
theorem homotopic_conj {a b : X} (γ : Path a a) (β : Path a b) (γ₁ : Path b b)
    (h : (γ.trans β).Homotopic (β.trans γ₁)) : γ.Homotopic (β.trans (γ₁.trans β.symm)) := by
  have e0 : γ.Homotopic (γ.trans (Path.refl a)) := Path.Homotopic.symm ⟨Path.Homotopy.transRefl γ⟩
  have e1 : (γ.trans (Path.refl a)).Homotopic (γ.trans (β.trans β.symm)) :=
    Path.Homotopic.hcomp (Path.Homotopic.refl γ) ⟨Path.Homotopy.reflTransSymm β⟩
  have e2 : (γ.trans (β.trans β.symm)).Homotopic ((γ.trans β).trans β.symm) :=
    ⟨(Path.Homotopy.transAssoc γ β β.symm).symm⟩
  have e3 : ((γ.trans β).trans β.symm).Homotopic ((β.trans γ₁).trans β.symm) :=
    Path.Homotopic.hcomp h (Path.Homotopic.refl β.symm)
  have e4 : ((β.trans γ₁).trans β.symm).Homotopic (β.trans (γ₁.trans β.symm)) :=
    ⟨Path.Homotopy.transAssoc β γ₁ β.symm⟩
  exact e0.trans (e1.trans (e2.trans (e3.trans e4)))

/-- A deformation conjugates every loop to its image: the square `(τ, s) ↦ H (τ, γ s)`. -/
theorem homotopic_of_deformation (H : C(I × X, X)) (h0 : ∀ x, H (0, x) = x) {a : X} (γ : Path a a)
    (β : Path a (H (1, a))) (hβ : ∀ τ, β τ = H (τ, a)) :
    γ.Homotopic (β.trans ((γ.map (H.comp ⟨fun x => ((1 : I), x), by fun_prop⟩).continuous).trans β.symm)) := by
  apply homotopic_conj
  refine square_boundary_homotopic γ _ β β
    ⟨fun z : I × I => H (z.1, γ z.2), H.continuous.comp (continuous_fst.prodMk (γ.continuous.comp continuous_snd))⟩
    (fun s => h0 _) (fun s => rfl) (fun t => ?_) (fun t => ?_)
  · change H (t, γ 0) = β t
    rw [γ.source, hβ]
  · change H (t, γ 1) = β t
    rw [γ.target, hβ]

end Generic

/-! ## The root mapping-cylinder chart and its time push -/

section Ray
variable {n : ℕ} (sign : Fin n → Bool)

/-- The ACTUAL positive ray as a homeomorphism onto the core complement (`f83202f09`). -/
def rayHomeo : PositiveBoundary sign × PositiveTime ≃ₜ coreCompl sign :=
  (ActualPositiveRayOpenProof.isOpenEmbedding_positiveRay sign).isEmbedding.toHomeomorph.trans
    (Homeomorph.setCongr (ActualPositiveRayOpenProof.range_positiveRay sign))

theorem rayHomeo_val (p : PositiveBoundary sign × PositiveTime) :
    (rayHomeo sign p).val = positiveRay sign p := rfl

/-- Time one. -/
def oneTime : PositiveTime := ⟨1, one_pos, le_rfl⟩

theorem rayHomeo_one (b : PositiveBoundary sign) : (rayHomeo sign (b, oneTime)).val = b.val := by
  rw [rayHomeo_val]
  change blockRay sign (b, unitTime oneTime) = b.val
  rw [show unitTime oneTime = (1 : I) from Subtype.ext rfl]
  exact ActualKinkyBlockMappingCylinder.blockRay_one sign b

/-- Push the collar time toward the boundary: `s ↦ s + τ (1 - s)`. -/
def pushTime (τ : I) (s : PositiveTime) : PositiveTime :=
  ⟨(s : ℝ) + τ * (1 - s), add_pos_of_pos_of_nonneg s.2.1 (mul_nonneg τ.2.1 (sub_nonneg.2 s.2.2)), by
    have := mul_le_of_le_one_left (sub_nonneg.2 s.2.2) τ.2.2
    linarith⟩

theorem continuous_pushTime : Continuous (fun p : I × PositiveTime => pushTime p.1 p.2) :=
  Continuous.subtype_mk (by fun_prop) _

theorem pushTime_zero (s : PositiveTime) : pushTime 0 s = s := Subtype.ext (by simp [pushTime])

theorem pushTime_oneTime (τ : I) : pushTime τ oneTime = oneTime := Subtype.ext (by simp [pushTime, oneTime])

theorem pushTime_one (s : PositiveTime) : pushTime 1 s = oneTime := Subtype.ext (by simp [pushTime, oneTime])

/-- The block-level collar push on the core complement. -/
def blockPush (τ : I) (q : coreCompl sign) : coreCompl sign :=
  rayHomeo sign (((rayHomeo sign).symm q).1, pushTime τ ((rayHomeo sign).symm q).2)

theorem continuous_blockPush : Continuous (fun p : I × coreCompl sign => blockPush sign p.1 p.2) :=
  (rayHomeo sign).continuous.comp
    ((continuous_fst.comp ((rayHomeo sign).symm.continuous.comp continuous_snd)).prodMk
      (continuous_pushTime.comp (continuous_fst.prodMk
        (continuous_snd.comp ((rayHomeo sign).symm.continuous.comp continuous_snd)))))

theorem blockPush_ray (τ : I) (p : PositiveBoundary sign × PositiveTime) :
    blockPush sign τ (rayHomeo sign p) = rayHomeo sign (p.1, pushTime τ p.2) := by
  simp only [blockPush, Homeomorph.symm_apply_apply]

theorem blockPush_zero (q : coreCompl sign) : blockPush sign 0 q = q := by
  obtain ⟨p, rfl⟩ := (rayHomeo sign).surjective q
  rw [blockPush_ray, pushTime_zero]

end Ray

/-! ## The root block in the actual quotient -/

variable (T : LevelTree)

abbrev rsign : Fin (T.kinkCount 0 (rootVertex T)) → Bool := T.sign 0 (rootVertex T)

/-- The original root block. -/
abbrev rootBlock : C(FiniteKinkPlumbing.Space (rsign T), BlockUnion T) := blockIn T 0 (rootVertex T)

theorem rootBlock_injective : Injective (rootBlock T) := blockIn_root_injective T (rootVertex T)

theorem isClosedEmbedding_rootBlock : IsClosedEmbedding (rootBlock T) :=
  (rootBlock T).continuous.isClosedEmbedding (rootBlock_injective T)

abbrev RootCore : Set (BlockUnion T) := coreImage T 0 (rootVertex T)

abbrev RootComplement := ↥(threeStagePrefix T \ RootCore T)

theorem mem_coreCompl_of {q : FiniteKinkPlumbing.Space (rsign T)} (hq : rootBlock T q ∉ RootCore T) :
    q ∈ coreCompl (rsign T) := fun hc => hq ⟨q, hc, rfl⟩

theorem not_rootCore_of {q : FiniteKinkPlumbing.Space (rsign T)} (hq : q ∈ coreCompl (rsign T)) :
    rootBlock T q ∉ RootCore T := by
  rintro ⟨c, hc, he⟩
  exact hq (rootBlock_injective T he ▸ hc)

theorem choose_mem_coreCompl {x : BlockUnion T} (h : x ∈ range (rootBlock T) ∧ x ∉ RootCore T) :
    Classical.choose h.1 ∈ coreCompl (rsign T) :=
  mem_coreCompl_of T (by rw [Classical.choose_spec h.1]; exact h.2)

open Classical in
/-- The collar push on the actual quotient: the root collar moves toward the root positive boundary, everything else
is fixed. -/
def pushFun (τ : I) (x : BlockUnion T) : BlockUnion T :=
  if h : x ∈ range (rootBlock T) ∧ x ∉ RootCore T then
    rootBlock T (blockPush (rsign T) τ ⟨Classical.choose h.1, choose_mem_coreCompl T h⟩).val
  else x

theorem pushFun_root (τ : I) (q : coreCompl (rsign T)) :
    pushFun T τ (rootBlock T q.val) = rootBlock T (blockPush (rsign T) τ q).val := by
  have h : rootBlock T q.val ∈ range (rootBlock T) ∧ rootBlock T q.val ∉ RootCore T :=
    ⟨⟨_, rfl⟩, not_rootCore_of T q.2⟩
  rw [pushFun, dite_eq_left h]
  rw [show (⟨Classical.choose h.1, choose_mem_coreCompl T h⟩ : coreCompl (rsign T)) = q from
    Subtype.ext (rootBlock_injective T (Classical.choose_spec h.1))]

theorem pushFun_not (τ : I) {x : BlockUnion T} (h : ¬(x ∈ range (rootBlock T) ∧ x ∉ RootCore T)) :
    pushFun T τ x = x := by
  rw [pushFun, dite_eq_right h]

theorem pushFun_zero (x : BlockUnion T) : pushFun T 0 x = x := by
  by_cases h : x ∈ range (rootBlock T) ∧ x ∉ RootCore T
  · obtain ⟨⟨p, rfl⟩, hc⟩ := h
    rw [pushFun_root T 0 ⟨p, mem_coreCompl_of T hc⟩, blockPush_zero]
  · exact pushFun_not T 0 h

/-! ## Root/child overlaps lie on the root positive boundary at time one -/

/-- A root point shared with a depth-1 block is an explicit tube point. It is in the root `PositiveBoundary`. -/
theorem root_overlap_mem_positiveBoundary (u : Vertex T 0) (p : FiniteKinkPlumbing.Space (T.sign 0 u))
    (w : Vertex T 1) (q : FiniteKinkPlumbing.Space (T.sign 1 w))
    (h : CassonDesignRealization.ArbitraryTree.nodeBlock T 0 u p =
      CassonDesignRealization.ArbitraryTree.nodeBlock T 1 w q) :
    p ∈ positiveBoundary (T.sign 0 u) := by
  obtain rfl : u = (T.children 0 w).1 := (rootVertex_unique T u).trans (rootVertex_unique T _).symm
  obtain ⟨a, rfl, -⟩ :=
    (CassonDesignRealization.ArbitraryTree.InfiniteCorrected.adjacent_block_equal_iff T 0 w p q).mp h
  refine subset_closure ⟨CoreFramedTubeBridge.explicitAttachMap_mem_boundary (T.sign 0 (T.children 0 w).1)
    (fun _ => T.kinkCount (0 + 1) w) (T.children 0 w).2 a, ?_⟩
  rintro ⟨b, hb⟩
  exact explicitAttach_ne_outerMark (T.sign 0 (T.children 0 w).1) (T.kinkCount (0 + 1) w) (T.children 0 w).2 a
    (FiniteCorrectedOuterMark.markingTwist _ b) hb.symm

/-- Every block point of depth 1 or 2. -/
def higherBlocks : Set (BlockUnion T) :=
  (⋃ v : Vertex T 1, range (blockIn T 1 v)) ∪ ⋃ u : Vertex T 2, range (blockIn T 2 u)

theorem isClosed_higherBlocks : IsClosed (higherBlocks T) :=
  (isClosed_iUnion_of_finite fun v => (isCompact_range (blockIn T 1 v).continuous).isClosed).union
    (isClosed_iUnion_of_finite fun u => (isCompact_range (blockIn T 2 u).continuous).isClosed)

theorem prefix_cover {x : BlockUnion T} (hx : x ∈ threeStagePrefix T) :
    x ∈ range (rootBlock T) ∨ x ∈ higherBlocks T := by
  obtain ⟨d, hd⟩ := mem_iUnion.mp hx
  obtain ⟨v, hv⟩ := mem_iUnion.mp hd
  rcases d with ⟨_ | _ | _ | k, hk⟩
  · left
    obtain rfl := rootVertex_unique T v
    exact hv
  · exact Or.inr (Or.inl (mem_iUnion.mpr ⟨v, hv⟩))
  · exact Or.inr (Or.inr (mem_iUnion.mpr ⟨v, hv⟩))
  · omega

/-- The collar push fixes every point of every depth-1/2 block. The shared tube points are at time one. -/
theorem pushFun_higher (τ : I) {x : BlockUnion T} (hx : x ∈ higherBlocks T) : pushFun T τ x = x := by
  by_cases h : x ∈ range (rootBlock T) ∧ x ∉ RootCore T
  · obtain ⟨⟨p, rfl⟩, hc⟩ := h
    have hPB : p ∈ positiveBoundary (rsign T) := by
      rcases hx with hx | hx
      · obtain ⟨v, q, hq⟩ := mem_iUnion.mp hx
        exact root_overlap_mem_positiveBoundary T _ p v q (blockIn_eq_nodeBlock T hq.symm)
      · obtain ⟨u, q, hq⟩ := mem_iUnion.mp hx
        exact absurd (blockIn_eq_nodeBlock T hq.symm) (root_ne_depth2 T _ p u q)
    have hq : p ∈ coreCompl (rsign T) := mem_coreCompl_of T hc
    have he : (⟨p, hq⟩ : coreCompl (rsign T)) = rayHomeo (rsign T) (⟨p, hPB⟩, oneTime) :=
      Subtype.ext (rayHomeo_one (rsign T) ⟨p, hPB⟩).symm
    rw [pushFun_root T τ ⟨p, hq⟩, he, blockPush_ray, pushTime_oneTime, rayHomeo_one]
  · exact pushFun_not T τ h

end Poincare4D.ActualLowSpinePi1Proof
