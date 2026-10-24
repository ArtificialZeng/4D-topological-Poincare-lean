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
open GlobalSelfPlumbing (Plane)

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

/-! ## Nonemptiness, supplied -/

/-- **Nonemptiness, supplied.** A depth-1 vertex exists (`NoTerminalVertices` at the root), and its literal meridian
point lies in `T₃ − C₁₋₂` (CP1 `meridianPoint_mem`). -/
theorem lowSpine_nonempty (hT : CoreCassonTarget.NoTerminalVertices T) :
    (threeStagePrefix T \ lowSpine T).Nonempty := by
  have hk : 0 < T.kinkCount 0 (rootVertex T) := hT 0 (rootVertex T)
  let w : Vertex T 1 := (T.children 0).symm ⟨rootVertex T, ⟨0, hk⟩⟩
  exact ⟨meridianPoint T w ⟨1, by simp⟩, meridianPoint_mem T w ⟨1, by simp⟩⟩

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


theorem pushFun_eq_of (τ : I) {x : BlockUnion T} (p : FiniteKinkPlumbing.Space (rsign T))
    (hp : rootBlock T p = x) (hq : p ∈ coreCompl (rsign T)) :
    pushFun T τ x = rootBlock T (blockPush (rsign T) τ ⟨p, hq⟩).val := by
  subst hp
  exact pushFun_root T τ ⟨p, hq⟩

/-! ## The deformation of `T₃ − C₁` -/

theorem pushFun_mem (τ : I) (x : RootComplement T) : pushFun T τ x.val ∈ threeStagePrefix T \ RootCore T := by
  by_cases h : x.val ∈ range (rootBlock T) ∧ x.val ∉ RootCore T
  · obtain ⟨⟨p, hp⟩, hc⟩ := h
    have hq : p ∈ coreCompl (rsign T) := mem_coreCompl_of T (by rw [hp]; exact hc)
    rw [pushFun_eq_of T τ p hp hq]
    exact ⟨mem_iUnion.mpr ⟨0, mem_iUnion.mpr ⟨rootVertex T, _, rfl⟩⟩, not_rootCore_of T (blockPush _ _ _).2⟩
  · rw [pushFun_not T τ h]
    exact x.2

theorem continuous_pushFun_complement :
    Continuous (fun p : I × RootComplement T => pushFun T p.1 p.2.val) := by
  have hA : IsClosed {p : I × RootComplement T | p.2.val ∈ range (rootBlock T)} :=
    (isClosedEmbedding_rootBlock T).isClosed_range.preimage (continuous_subtype_val.comp continuous_snd)
  have hB : IsClosed {p : I × RootComplement T | p.2.val ∈ higherBlocks T} :=
    (isClosed_higherBlocks T).preimage (continuous_subtype_val.comp continuous_snd)
  have hcov : {p : I × RootComplement T | p.2.val ∈ range (rootBlock T)} ∪
      {p : I × RootComplement T | p.2.val ∈ higherBlocks T} = univ :=
    eq_univ_of_forall fun p => prefix_cover T p.2.2.1
  rw [← continuousOn_univ, ← hcov]
  refine ContinuousOn.union_of_isClosed ?_ ?_ hA hB
  · rw [continuousOn_iff_continuous_domRestrict]
    let A := {p : I × RootComplement T | p.2.val ∈ range (rootBlock T)}
    let pre : A → FiniteKinkPlumbing.Space (rsign T) := fun z => Classical.choose z.2
    have hpre_spec : ∀ z : A, rootBlock T (pre z) = (z.1.2 : BlockUnion T) := fun z => Classical.choose_spec z.2
    have hpre_mem : ∀ z : A, pre z ∈ coreCompl (rsign T) := fun z =>
      mem_coreCompl_of T (by rw [hpre_spec z]; exact z.1.2.2.2)
    have hpre : Continuous pre := by
      rw [(isClosedEmbedding_rootBlock T).isEmbedding.continuous_iff]
      have hc : rootBlock T ∘ pre = fun z : A => (z.1.2 : BlockUnion T) := funext hpre_spec
      rw [hc]
      exact continuous_subtype_val.comp (continuous_snd.comp continuous_subtype_val)
    have heq : A.domRestrict (fun p : I × RootComplement T => pushFun T p.1 p.2.val) =
        fun z : A => rootBlock T (blockPush (rsign T) z.1.1 ⟨pre z, hpre_mem z⟩).val := by
      funext z
      exact pushFun_eq_of T z.1.1 (pre z) (hpre_spec z) (hpre_mem z)
    rw [heq]
    let g : A → I × coreCompl (rsign T) := fun z => (z.1.1, ⟨pre z, hpre_mem z⟩)
    have hg : Continuous g := (continuous_fst.comp continuous_subtype_val).prodMk (hpre.subtype_mk hpre_mem)
    have h1 : Continuous (fun z : A => (blockPush (rsign T) (g z).1 (g z).2 : FiniteKinkPlumbing.Space (rsign T))) :=
      continuous_subtype_val.comp ((continuous_blockPush (rsign T)).comp hg)
    exact (rootBlock T).continuous.comp h1
  · exact (continuous_subtype_val.comp continuous_snd).continuousOn.congr fun p hp => pushFun_higher T p.1 hp

/-- **The root-collar deformation of `T₃ − C₁`.** -/
def pushX : C(I × RootComplement T, RootComplement T) where
  toFun p := ⟨pushFun T p.1 p.2.val, pushFun_mem T p.1 p.2⟩
  continuous_toFun := (continuous_pushFun_complement T).subtype_mk _

/-! ## Spine points of the root collar are ray-saturated -/

/-- The ray base is a generator tube core point (stated in the quotient, for every depth-1 vertex). -/
def TubeBase (b : PositiveBoundary (rsign T)) : Prop :=
  ∃ (w : Vertex T 1) (z : ChildCircle T w), rootBlock T b.val = blockIn T 0 (parentOf T w) (tubeCore T w z)

theorem vertex0_track (u : Vertex T 0) (p₀ : FiniteKinkPlumbing.Space (T.sign 0 u))
    (p : FiniteKinkPlumbing.Space (rsign T)) (h : blockIn T 0 u p₀ = rootBlock T p) (t : I) :
    blockIn T 0 u (FiniteKinkRetraction.homotopyFun (T.sign 0 u) (t, p₀)) =
      rootBlock T (FiniteKinkRetraction.homotopyFun (rsign T) (t, p)) := by
  obtain rfl := rootVertex_unique T u
  obtain rfl := rootBlock_injective T h
  rfl

theorem vertex0_transport (u : Vertex T 0) (p₀ : FiniteKinkPlumbing.Space (T.sign 0 u)) :
    ∃ p : FiniteKinkPlumbing.Space (rsign T), blockIn T 0 u p₀ = rootBlock T p := by
  obtain rfl := rootVertex_unique T u
  exact ⟨p₀, rfl⟩

/-- A root point shared with a depth-1 CORE is a generator tube core point (normal zero). -/
theorem root_child_core (u : Vertex T 0) (p : FiniteKinkPlumbing.Space (T.sign 0 u)) (v : Vertex T 1)
    (c : FiniteKinkPlumbing.Space (T.sign 1 v)) (hc : c ∈ range (FiniteKinkCore.coreDisk (T.sign 1 v)))
    (h : CassonDesignRealization.ArbitraryTree.nodeBlock T 0 u p =
      CassonDesignRealization.ArbitraryTree.nodeBlock T 1 v c) :
    ∃ z : ChildCircle T v, blockIn T 0 u p = blockIn T 0 (parentOf T v) (tubeCore T v z) := by
  obtain rfl : u = (T.children 0 v).1 := (rootVertex_unique T u).trans (rootVertex_unique T _).symm
  obtain ⟨⟨z, w⟩, rfl, rfl⟩ :=
    (CassonDesignRealization.ArbitraryTree.InfiniteCorrected.adjacent_block_equal_iff T 0 v p c).mp h
  have hw : (w : Plane) = 0 := by
    by_contra hne
    have hne' : ((FiniteCorrectedOuterMark.markingTwist (T.sign (0 + 1) v) (z, w)).2 : Plane) ≠ 0 := by
      intro h0
      apply hne
      have hn := FiniteCorrectedOuterMark.markingTwist_norm (T.sign (0 + 1) v) (z, w)
      rw [h0, norm_zero] at hn
      exact norm_eq_zero.mp hn.symm
    exact FinitePeripheralHomotopy.outerMark_not_mem_core (T.sign 1 v)
      (FiniteCorrectedOuterMark.markingTwist (T.sign (0 + 1) v) (z, w)).1
      ⟨(FiniteCorrectedOuterMark.markingTwist (T.sign (0 + 1) v) (z, w)).2, hne'⟩ hc
  obtain rfl : w = GlobalPlumbingCore.normalZero := Subtype.ext hw
  exact ⟨z, rfl⟩

theorem spine_of_tubeBase (b : PositiveBoundary (rsign T)) (hb : TubeBase T b) (s : PositiveTime) :
    rootBlock T (positiveRay (rsign T) (b, s)) ∈ lowSpine T := by
  obtain ⟨w, z, hz⟩ := hb
  refine Or.inr (mem_iUnion.mpr ⟨w, ⟨(unitInterval.symm (unitTime s), z), ?_⟩⟩)
  change blockIn T 0 (parentOf T w) (FiniteKinkRetraction.homotopyFun _
    (unitInterval.symm (unitTime s), tubeCore T w z)) = rootBlock T (blockRay (rsign T) (b, unitTime s))
  rw [vertex0_track T (parentOf T w) (tubeCore T w z) b.val hz.symm]
  rfl

theorem tubeBase_of_spine (b : PositiveBoundary (rsign T)) (s : PositiveTime)
    (h : rootBlock T (positiveRay (rsign T) (b, s)) ∈ lowSpine T) : TubeBase T b := by
  have hx'c : positiveRay (rsign T) (b, s) ∈ coreCompl (rsign T) :=
    ActualKinkyBlockMappingCylinder.positiveRay_away _ _
  have key : ∀ (b' : PositiveBoundary (rsign T)) (s' : PositiveTime),
      positiveRay (rsign T) (b, s) = positiveRay (rsign T) (b', s') → b = b' := fun b' s' he =>
    congrArg Prod.fst (ActualKinkyBlockMappingCylinder.positiveRay_injective _ he)
  rcases h with (h | h) | h
  · obtain ⟨u, c, hc, he⟩ := by simpa only [mem_iUnion, mem_image] using h
    obtain rfl := rootVertex_unique T u
    exact absurd (rootBlock_injective T he ▸ hc) hx'c
  · obtain ⟨v, c, hc, he⟩ := by simpa only [mem_iUnion, mem_image] using h
    have hnode := blockIn_eq_nodeBlock T he.symm
    have hPB := root_overlap_mem_positiveBoundary T _ _ v _ hnode
    obtain ⟨z, hz⟩ := root_child_core T (rootVertex T) _ v c hc hnode
    have hb : b = ⟨_, hPB⟩ := key _ oneTime (rayHomeo_one (rsign T) ⟨_, hPB⟩).symm
    exact ⟨v, z, by rw [hb]; exact hz⟩
  · obtain ⟨w, ⟨t, z⟩, he⟩ := by simpa only [mem_iUnion, mem_range] using h
    obtain ⟨p₁, hp₁⟩ := vertex0_transport T (parentOf T w) (tubeCore T w z)
    have htrack : rootBlock T (FiniteKinkRetraction.homotopyFun (rsign T) (t, p₁)) =
        rootBlock T (positiveRay (rsign T) (b, s)) :=
      (vertex0_track T _ _ _ hp₁ t).symm.trans he
    have hx'eq := rootBlock_injective T htrack
    have ht : (t : ℝ) < 1 := by
      by_contra hge
      have ht1 : t = 1 := Subtype.ext (le_antisymm t.2.2 (not_lt.mp hge))
      subst ht1
      apply hx'c
      rw [← hx'eq, FiniteKinkRetraction.range_coreDisk]
      exact FiniteKinkRetraction.homotopyFun_one_mem_core _ p₁
    have hseam : rootBlock T p₁ = blockIn T 1 w
        (FiniteKinkCore.coreDisk (T.sign 1 w) ⟨(z : Plane), Metric.sphere_subset_closedBall z.2⟩) := by
      have h0 := vertex0_track T _ _ _ hp₁ 0
      rw [FiniteKinkRetraction.homotopyFun_zero, FiniteKinkRetraction.homotopyFun_zero] at h0
      rw [← h0]
      have hz0 := attachCylinder_zero T w z
      change blockIn T 0 (parentOf T w) (FiniteKinkRetraction.homotopyFun _ (0, tubeCore T w z)) = _ at hz0
      rw [FiniteKinkRetraction.homotopyFun_zero] at hz0
      exact hz0
    have hPB₁ := root_overlap_mem_positiveBoundary T _ p₁ w _ (blockIn_eq_nodeBlock T hseam)
    have hs₁ : 0 < ((unitInterval.symm t : I) : ℝ) := by
      rw [unitInterval.coe_symm_eq]
      linarith
    let s₁ : PositiveTime := ⟨(unitInterval.symm t : ℝ), hs₁, (unitInterval.symm t).2.2⟩
    have hray : positiveRay (rsign T) (b, s) = positiveRay (rsign T) (⟨p₁, hPB₁⟩, s₁) := by
      rw [← hx'eq]
      change _ = FiniteKinkRetraction.homotopyFun _ (unitInterval.symm (unitTime s₁), p₁)
      rw [show unitTime s₁ = unitInterval.symm t from Subtype.ext rfl, unitInterval.symm_symm]
    have hb := key _ _ hray
    exact ⟨w, z, by rw [hb]; exact hp₁.symm⟩

theorem blockPush_lowSpine_iff (τ : I) (q : coreCompl (rsign T)) :
    rootBlock T (blockPush (rsign T) τ q).val ∈ lowSpine T ↔ rootBlock T q.val ∈ lowSpine T := by
  obtain ⟨⟨b, s⟩, rfl⟩ := (rayHomeo (rsign T)).surjective q
  rw [blockPush_ray]
  exact ⟨fun h => spine_of_tubeBase T b (tubeBase_of_spine T b _ h) s,
    fun h => spine_of_tubeBase T b (tubeBase_of_spine T b s h) _⟩

/-- **The deformation preserves `T₃ − C₁₋₂`.** -/
theorem pushFun_mem_lowSpineComplement (τ : I) (y : ThreeStageLowSpineComplement T) :
    pushFun T τ y.val ∈ threeStagePrefix T \ lowSpine T := by
  have hy : y.val ∉ RootCore T := fun h => y.2.2 (rootCore_subset_lowSpine T h)
  refine ⟨(pushFun_mem T τ ⟨y.val, y.2.1, hy⟩).1, ?_⟩
  by_cases h : y.val ∈ range (rootBlock T) ∧ y.val ∉ RootCore T
  · obtain ⟨⟨p, hp⟩, hc⟩ := h
    have hq : p ∈ coreCompl (rsign T) := mem_coreCompl_of T (by rw [hp]; exact hc)
    rw [pushFun_eq_of T τ p hp hq, blockPush_lowSpine_iff]
    change rootBlock T p ∉ lowSpine T
    rw [hp]
    exact y.2.2
  · rw [pushFun_not T τ h]
    exact y.2.2

def pushY : C(I × ThreeStageLowSpineComplement T, ThreeStageLowSpineComplement T) where
  toFun p := ⟨pushFun T p.1 p.2.val, pushFun_mem_lowSpineComplement T p.1 p.2⟩
  continuous_toFun := ((continuous_pushFun_complement T).comp
    (continuous_fst.prodMk ((lowSpineRootInclusion T).continuous.comp continuous_snd))).subtype_mk _

/-! ## Time one leaves the open root collar -/

/-- The open root collar: root rays strictly before time one. -/
def collarSet : Set (BlockUnion T) :=
  {x | ∃ (b : PositiveBoundary (rsign T)) (s : PositiveTime), (s : ℝ) < 1 ∧
    rootBlock T (positiveRay (rsign T) (b, s)) = x}

theorem pushFun_one_not_collar (x : RootComplement T) : pushFun T 1 x.val ∉ collarSet T := by
  by_cases h : x.val ∈ range (rootBlock T) ∧ x.val ∉ RootCore T
  · obtain ⟨⟨p, hp⟩, hc⟩ := h
    have hq : p ∈ coreCompl (rsign T) := mem_coreCompl_of T (by rw [hp]; exact hc)
    rw [pushFun_eq_of T 1 p hp hq]
    obtain ⟨⟨b, s⟩, hbs⟩ := (rayHomeo (rsign T)).surjective ⟨p, hq⟩
    rw [← hbs, blockPush_ray, pushTime_one]
    rintro ⟨b', s', hs', he⟩
    have he' := ActualKinkyBlockMappingCylinder.positiveRay_injective _ (rootBlock_injective T he)
    have h1 : (s' : ℝ) = 1 := congrArg (fun q : PositiveBoundary (rsign T) × PositiveTime => (q.2 : ℝ)) he'
    linarith
  · rw [pushFun_not T 1 h]
    rintro ⟨b', s', -, he⟩
    apply h
    refine ⟨⟨_, he⟩, ?_⟩
    rw [← he]
    exact not_rootCore_of T (ActualKinkyBlockMappingCylinder.positiveRay_away _ _)



/-! ## In the collar-free part, the low spine is exactly the union of the depth-1 cores -/

/-- A depth-1 core point is never an open-collar point (a shared point is a root tube point at time one). -/
theorem childCore_not_collar (w : Vertex T 1) {x : BlockUnion T} (hx : x ∈ coreImage T 1 w) :
    x ∉ collarSet T := by
  rintro ⟨b, s, hs, rfl⟩
  obtain ⟨c, hc, he⟩ := hx
  have hnode := blockIn_eq_nodeBlock T he
  have hPB := root_overlap_mem_positiveBoundary T _ _ w _ hnode.symm
  have he' := ActualKinkyBlockMappingCylinder.positiveRay_injective _
    ((rayHomeo_one (rsign T) ⟨_, hPB⟩).trans rfl : positiveRay (rsign T) (⟨_, hPB⟩, oneTime) = _)
  have h1 : (s : ℝ) = 1 :=
    (congrArg (fun q : PositiveBoundary (rsign T) × PositiveTime => (q.2 : ℝ)) he').symm
  linarith

/-- **Collar-free spine.** A point of `T₃ − C₁` off the open root collar lies in `C₁₋₂` iff it lies in some depth-1
core `C₂(w)`. -/
theorem collarFree_lowSpine_iff (x : RootComplement T) (hx : x.val ∉ collarSet T) :
    x.val ∈ lowSpine T ↔ ∃ w : Vertex T 1, x.val ∈ coreImage T 1 w := by
  constructor
  · rintro ((h | h) | h)
    · obtain ⟨u, hu⟩ := mem_iUnion.mp h
      obtain rfl := rootVertex_unique T u
      exact absurd hu x.2.2
    · exact mem_iUnion.mp h
    · obtain ⟨w, ⟨t, z⟩, he⟩ := by simpa only [mem_iUnion, mem_range] using h
      by_cases ht0 : (t : ℝ) = 0
      · obtain rfl : t = 0 := Subtype.ext ht0
        rw [attachCylinder_zero] at he
        exact ⟨w, ⟨_, ⟨_, rfl⟩, he⟩⟩
      · exfalso
        by_cases ht1 : (t : ℝ) = 1
        · obtain rfl : t = 1 := Subtype.ext ht1
          apply x.2.2
          have h1 := attachCylinder_one T w z
          rw [rootVertex_unique T (parentOf T w), he] at h1
          exact h1
        · apply hx
          obtain ⟨p₁, hp₁⟩ := vertex0_transport T (parentOf T w) (tubeCore T w z)
          have hseam : rootBlock T p₁ = blockIn T 1 w
              (FiniteKinkCore.coreDisk (T.sign 1 w) ⟨(z : Plane), Metric.sphere_subset_closedBall z.2⟩) := by
            have h0 := vertex0_track T _ _ _ hp₁ 0
            rw [FiniteKinkRetraction.homotopyFun_zero, FiniteKinkRetraction.homotopyFun_zero] at h0
            rw [← h0]
            have hz0 := attachCylinder_zero T w z
            change blockIn T 0 (parentOf T w) (FiniteKinkRetraction.homotopyFun _ (0, tubeCore T w z)) = _ at hz0
            rw [FiniteKinkRetraction.homotopyFun_zero] at hz0
            exact hz0
          have hPB₁ := root_overlap_mem_positiveBoundary T _ p₁ w _ (blockIn_eq_nodeBlock T hseam)
          have ht1' : (t : ℝ) < 1 := lt_of_le_of_ne t.2.2 ht1
          have ht0' : 0 < (t : ℝ) := lt_of_le_of_ne t.2.1 (Ne.symm ht0)
          have hs₁ : 0 < ((unitInterval.symm t : I) : ℝ) := by
            rw [unitInterval.coe_symm_eq]
            linarith
          refine ⟨⟨p₁, hPB₁⟩, ⟨(unitInterval.symm t : ℝ), hs₁, (unitInterval.symm t).2.2⟩, ?_, ?_⟩
          · change ((unitInterval.symm t : I) : ℝ) < 1
            rw [unitInterval.coe_symm_eq]
            linarith
          · rw [← he]
            change rootBlock T (FiniteKinkRetraction.homotopyFun (rsign T)
              (unitInterval.symm (⟨(unitInterval.symm t : ℝ), _⟩ : I), p₁)) = _
            rw [show (⟨(unitInterval.symm t : ℝ), (unitInterval.symm t).2⟩ : I) = unitInterval.symm t from rfl,
              unitInterval.symm_symm]
            exact (vertex0_track T _ _ _ hp₁ t).symm
  · rintro ⟨w, hw⟩
    exact Or.inl (Or.inr (mem_iUnion.mpr ⟨w, hw⟩))

/-! ## Reduction of both checkpoints to collar-free loops -/

/-- The time-one map of the deformation of `T₃ − C₁`. -/
def pushX1 : C(RootComplement T, RootComplement T) :=
  (pushX T).comp ⟨fun x => ((1 : I), x), by fun_prop⟩

/-- The time-one map of the deformation of `T₃ − C₁₋₂`. -/
def pushY1 : C(ThreeStageLowSpineComplement T, ThreeStageLowSpineComplement T) :=
  (pushY T).comp ⟨fun x => ((1 : I), x), by fun_prop⟩

/-- The basepoint track of the deformation, inside `T₃ − C₁₋₂`. -/
def pushTrack (y : ThreeStageLowSpineComplement T) : Path y (pushY1 T y) where
  toFun τ := pushY T (τ, y)
  continuous_toFun := (pushY T).continuous.comp (continuous_id.prodMk continuous_const)
  source' := Subtype.ext (pushFun_zero T y.val)
  target' := rfl

/-- **Remaining surjectivity obligation (collar-free).** Every loop in `T₃ − C₁` based in `T₃ − C₁₋₂` that avoids the
open root collar is path-homotopic in `T₃ − C₁` to the image of a loop of `T₃ − C₁₋₂`. -/
def CollarSurjObligation : Prop :=
  ∀ (y : ThreeStageLowSpineComplement T)
    (γ : Path (lowSpineRootInclusion T y) (lowSpineRootInclusion T y)),
    (∀ t, (γ t).val ∉ collarSet T) →
      ∃ γ' : Path y y, (γ'.map (lowSpineRootInclusion T).continuous).Homotopic γ

/-- **Remaining injectivity obligation (collar-free).** A loop of `T₃ − C₁₋₂` avoiding the open root collar, with a
null-homotopy in `T₃ − C₁` that also avoids the open root collar, is null in `T₃ − C₁₋₂`. -/
def CollarInjObligation : Prop :=
  ∀ (y : ThreeStageLowSpineComplement T) (γ : Path y y), (∀ t, (γ t).val ∉ collarSet T) →
    ∀ F : (γ.map (lowSpineRootInclusion T).continuous).Homotopy (Path.refl (lowSpineRootInclusion T y)),
      (∀ p, (F p).val ∉ collarSet T) → γ.Homotopic (Path.refl y)

/-- **Surjectivity at EVERY basepoint, from the collar-free obligation.** -/
theorem surjective_of_collar (h : CollarSurjObligation T) (y : ThreeStageLowSpineComplement T) :
    Surjective (FundamentalGroup.map (lowSpineRootInclusion T) y) := by
  apply map_surjective_of_paths
  intro γ
  have hdef := homotopic_of_deformation (pushX T) (fun x => Subtype.ext (pushFun_zero T x.val)) γ
    ((pushTrack T y).map (lowSpineRootInclusion T).continuous) (fun τ => rfl)
  obtain ⟨γ', hγ'⟩ := h (pushY1 T y) (γ.map (pushX1 T).continuous)
    (fun t => pushFun_one_not_collar T (γ t))
  refine ⟨(pushTrack T y).trans (γ'.trans (pushTrack T y).symm), ?_⟩
  rw [Path.map_trans, Path.map_trans, ← Path.map_symm]
  exact (Path.Homotopic.hcomp (Path.Homotopic.refl _)
    (Path.Homotopic.hcomp hγ' (Path.Homotopic.refl _))).trans hdef.symm

/-- **Injectivity at EVERY basepoint, from the collar-free obligation.** -/
theorem injective_of_collar (h : CollarInjObligation T) (y : ThreeStageLowSpineComplement T) :
    Injective (FundamentalGroup.map (lowSpineRootInclusion T) y) := by
  apply map_injective_of_paths
  intro γ hγ
  obtain ⟨F⟩ := hγ
  have hdef := homotopic_of_deformation (pushY T) (fun x => Subtype.ext (pushFun_zero T x.val)) γ
    (pushTrack T y) (fun τ => rfl)
  have hnull : (γ.map (pushY1 T).continuous).Homotopic (Path.refl (pushY1 T y)) :=
    h (pushY1 T y) (γ.map (pushY1 T).continuous)
      (fun t => pushFun_one_not_collar T (lowSpineRootInclusion T (γ t)))
      (F.map (pushX1 T)) (fun p => pushFun_one_not_collar T (F p))
  have hfin : ((pushTrack T y).trans ((Path.refl (pushY1 T y)).trans (pushTrack T y).symm)).Homotopic
      (Path.refl y) :=
    (Path.Homotopic.hcomp (Path.Homotopic.refl _) ⟨Path.Homotopy.reflTrans _⟩).trans
      (Path.Homotopic.symm ⟨Path.Homotopy.reflTransSymm _⟩)
  exact hdef.trans ((Path.Homotopic.hcomp (Path.Homotopic.refl _)
    (Path.Homotopic.hcomp hnull (Path.Homotopic.refl _))).trans hfin)

end Poincare4D.ActualLowSpinePi1Proof
