import LocalAtlas
import OutsideSeamTarget

/-!
# CL-ACTUAL-OUTSIDE-SEAM-ATLAS: one compatible atlas on the outside-seam footprint

`outsideSeamCompatibleAtlas_holds : outsideSeamCompatibleAtlasTarget` and
`outsideSeamAtlas_holds : outsideSeamAtlasTarget`.

**Charts (`osFamily`).** On `outsideSeamSet T v` there are three kinds of chart:
- the CP3 charts of block `v` restricted off the closed spine (`wSrc`/`wMap`, empty sources filtered);
- every CP3 chart of every depth-2 child `w`, through `blockIn T 2 w`;
- one concrete `seamChart T w` per child, on `seamSrc (seamDelta T w) seamEps`.

**Depth-2 openness.** It is the proved `isOpen_seam_blockUnion` with `A = ∅` (`isOpen_blockIn_two_image`). No
second quotient-openness argument is used.

**Atlas producer.** `LocalFamily` (`LocalAtlas.lean`) needs the transitions to be smooth only on the actual
overlap domains. No seam inverse is claimed globally smooth.

**Overlaps** (`os_trans_*`, all nine ordered kinds):
- *parent–parent*: the CP4 transitions.
- *child–child*: the CP3 transitions within a child. Across children the overlap is empty (`disjoint_regions`).
- *parent–child*: empty (`child_not_mem_grandchild_region`).
- *parent–seam* (`par_seam`): a non-boundary parent point equal to a seam point forces `Im x < 0`, because
  seam points with `Im x ≥ 0` are depth-2 points. The parent block coordinates are then `parentCoord`; for disk
  charts this uses `diskChart_eq_outsideChart`. The transitions are the IFT inverse `Q`, smooth on the parent
  image only, and `parentCoord`.
- *child–seam* (`child_seam`): `Im x < 0` gives a parent point, and `Im x = 0` gives the corrected mark, which is a
  boundary point. So `Im x > 0` and the block coordinates are `childCoord`. The transitions are `childInv`,
  smooth on the slit plane, which contains the overlap, and `childCoord`. Across children the overlap is empty.
- *seam–seam*: the identity for one chart (injectivity of `seamChart`). Across children it is empty, case by
  case:
  - two child halves lie in disjoint regions;
  - a child half and a parent half are separated as above;
  - two parent halves have bases `4k + gamma(…)` with `gamma` in the corridor `|Re| < 11/8`, so equal bases
    force equal generators (`parent_base_inj`). This covers the full collars, not only the seam cores.

**Marked chart (`osMarkedChart`).** The CP4 marking `markFwd`/`markInv` is followed by the right-port disk chart
of kink `j`, now as a chart of this atlas. Its value is literally `innerOpenPoint T v j (annulusMark p)`
(`gMap_markFwd`).

The local PL arc, the path junctions, depth 0, physical corners and working-interior nullity are not covered and
remain OPEN.
-/

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096

namespace Poincare4D.ThreeStageSmoothAtlas

open Set Metric Function Topology
open scoped Manifold ContDiff
open GlobalSelfPlumbing (Plane Ambient normalRadius portRadius)
open FiniteKinkPorts (Label center outerRadius)
open FiniteBranchingPlumbingTower (LevelTree Vertex)
open CassonDesignRealization.ArbitraryTree (nodeBlock region)
open CassonDesignRealization.ArbitraryTree.InfiniteCorrected (BlockUnion blockIn)
open ThreeStageMeridian (threeStagePrefix lowSpine ThreeStageLowSpineComplement)
open TorusNeighborhood (innerOpenPoint collarWidth)

/-! ### Depth-two openness from the seam quotient lemma with `A = ∅` -/

section depthTwo

variable (T : LevelTree) (w : Vertex T 2)

/-- Non-boundary open sets of an actual depth-2 block have open image in the ORIGINAL quotient: the proved
`isOpen_seam_blockUnion` with an empty parent side. -/
theorem isOpen_blockIn_two_image (B : Set (FiniteKinkPlumbing.Space (T.sign 2 w))) (hB : IsOpen B)
    (hBi : B ⊆ blockInterior (T.sign 2 w)) : IsOpen (blockIn T 2 w '' B) := by
  have h := isOpen_seam_blockUnion T w ∅ B isOpen_empty hB (fun x hx => hx.elim) (fun y hy => Or.inl (hBi hy))
  rwa [image_empty, empty_union] at h

theorem isOpenEmbedding_blockIn_two_comp {X : Type*} [TopologicalSpace X]
    {φ : X → FiniteKinkPlumbing.Space (T.sign 2 w)} (hφ : IsOpenEmbedding φ) (hr : range φ ⊆ blockInterior (T.sign 2 w)) :
    IsOpenEmbedding (blockIn T 2 w ∘ φ) := by
  refine ⟨(DistinguishedTorus.isEmbedding_blockIn T 2 w).comp hφ.isEmbedding, ?_⟩
  rw [range_comp]
  exact isOpen_blockIn_two_image T w _ hφ.isOpen_range hr

end depthTwo

/-! ### Separation in the ORIGINAL quotient -/

section separation

variable (T : LevelTree)

/-- A depth-2 point is never a non-boundary point of its parent block. -/
theorem child_ne_parent (w : Vertex T 2) {u : Vertex T 1} (hu : (T.children 1 w).1 = u)
    (y : FiniteKinkPlumbing.Space (T.sign 2 w)) (x : FiniteKinkPlumbing.Space (T.sign 1 u))
    (hx : x ∈ blockInterior (T.sign 1 u)) : blockIn T 2 w y ≠ blockIn T 1 u x := by
  subst hu
  intro h
  have h2 := (blockIn_eq_iff T w (T.children 1 w).1 y x).mp h
  exact TorusNeighborhood.child_not_mem_grandchild_region T w x hx
    (by rw [← h2]; exact nodeBlock_mem_region T 2 w y)

/-- Distinct depth-2 blocks never meet. -/
theorem child_ne_child {w w' : Vertex T 2} (hww : w ≠ w') (y : FiniteKinkPlumbing.Space (T.sign 2 w))
    (y' : FiniteKinkPlumbing.Space (T.sign 2 w')) : blockIn T 2 w y ≠ blockIn T 2 w' y' := by
  intro h
  have h2 := (blockIn_eq_iff T w w' y y').mp h
  exact disjoint_left.mp (CassonDesignRealization.ArbitraryTree.disjoint_regions T 2 hww)
    (nodeBlock_mem_region T 2 w y) (by rw [h2]; exact nodeBlock_mem_region T 2 w' y')

/-- Equal outside points of depth-1 blocks have equal coordinates (the blocks coincide). -/
theorem blockIn_outside_base {u u' : Vertex T 1} (o : FiniteKinkPorts.Outside (T.kinkCount 1 u))
    (o' : FiniteKinkPorts.Outside (T.kinkCount 1 u'))
    (h : blockIn T 1 u (FiniteKinkPlumbing.outsideInclusion (T.sign 1 u) o) =
      blockIn T 1 u' (FiniteKinkPlumbing.outsideInclusion (T.sign 1 u') o')) :
    (o.1 : ℂ) = (o'.1 : ℂ) := by
  have hu : u = u' := by
    by_contra hne
    have h2 := (blockIn_eq_iff T u u' _ _).mp h
    exact disjoint_left.mp (CassonDesignRealization.ArbitraryTree.disjoint_regions T 1 hne)
      (nodeBlock_mem_region T 1 u _) (by rw [h2]; exact nodeBlock_mem_region T 1 u' _)
  subst hu
  have h1 := (DistinguishedTorus.isEmbedding_blockIn T 1 u).injective h
  have h2 := (FiniteKinkPlumbing.isClosedEmbedding_outsideInclusion _).injective h1
  rw [h2]

/-- **Parent collars of distinct generators are disjoint.** The parent-half base is
`4k + gamma(2 − 2τ, Re ζ)` with `gamma` in the corridor `|Re| < 11/8`, and centres are `4` apart. -/
theorem parent_base_inj {w w' : Vertex T 2} (hpar : (T.children 1 w).1 = (T.children 1 w').1) {q q' : ℂ × ℂ}
    (hq : q ∈ seamSrc (seamDelta T w) seamEps) (hq' : q' ∈ seamSrc (seamDelta T w') seamEps)
    (h : (parentCoord (T.sign 1 (T.children 1 w).1) (T.children 1 w).2 q).1 =
      (parentCoord (T.sign 1 (T.children 1 w').1) (T.children 1 w').2 q').1) : w = w' := by
  have hf := seamSrc_facts (seamDelta_lt T w) hq
  have hf' := seamSrc_facts (seamDelta_lt T w') hq'
  have hg := gamma_mem_corridor ⟨hf.1.1.le, hf.1.2.le⟩ hf.2.2.2.2.1
  have hg' := gamma_mem_corridor ⟨hf'.1.1.le, hf'.1.2.le⟩ hf'.2.2.2.2.1
  have hre := congrArg Complex.re h
  simp only [parentCoord, FiniteKinkGeneratorTubes.blockCenter, Complex.add_re, Complex.ofReal_re] at hre
  have h1 := abs_lt.mp hg.1
  have h2 := abs_lt.mp hg'.1
  have hk : ((T.children 1 w).2 : ℕ) = ((T.children 1 w').2 : ℕ) := by
    rcases lt_trichotomy ((T.children 1 w).2 : ℕ) ((T.children 1 w').2 : ℕ) with hlt | heq | hgt
    · have : (((T.children 1 w).2 : ℕ) : ℝ) + 1 ≤ (((T.children 1 w').2 : ℕ) : ℝ) := by exact_mod_cast hlt
      linarith
    · exact heq
    · have : (((T.children 1 w').2 : ℕ) : ℝ) + 1 ≤ (((T.children 1 w).2 : ℕ) : ℝ) := by exact_mod_cast hgt
      linarith
  apply (T.children 1).injective
  exact Sigma.ext hpar ((Fin.heq_ext_iff (congrArg (T.kinkCount 1) hpar)).mpr hk)

end separation

/-! ### Overlaps of the concrete seam chart with the original block charts -/

section overlaps

variable (T : LevelTree)

theorem blockMap_eq_outsideChart {n : ℕ} (sign : Fin n → Bool) (i : Option (Label n)) (p : blockSrc i)
    (o : FiniteNormalGerms.outsideSource n) (h : (blockMap sign i p).val = FiniteNormalGerms.outsideChart sign o) :
    (p : Ambient) = o := by
  cases i with
  | none => exact congrArg Subtype.val ((FiniteNormalGerms.isOpenEmbedding_outsideChart sign).injective h)
  | some a => exact diskChart_eq_outsideChart sign a p o h

/-- A parent block-chart point equal to a seam-chart point: the seam point lies in the open parent half, and
the block coordinates are `parentCoord`. -/
theorem par_seam (w : Vertex T 2) {u : Vertex T 1} (hu : (T.children 1 w).1 = u)
    {i : Option (Label (T.kinkCount 1 u))} (p : blockSrc i) (q : seamSrc (seamDelta T w) seamEps)
    (h : blockIn T 1 u (blockMap (T.sign 1 u) i p).val = seamChart T w q) :
    (q : ℂ × ℂ).1.im < 0 ∧ (p : Ambient) = parentCoord (T.sign 1 (T.children 1 w).1) (T.children 1 w).2 q := by
  subst hu
  by_cases him : (q : ℂ × ℂ).1.im < 0
  · obtain ⟨h', hv⟩ := seamChart_parent_value T w q him
    rw [hv] at h
    exact ⟨him, blockMap_eq_outsideChart _ i p ⟨_, h'⟩ ((DistinguishedTorus.isEmbedding_blockIn T 1 _).injective h)⟩
  · rw [seamChart_child T w q (not_lt.mp him)] at h
    exact absurd h.symm (child_ne_parent T w rfl _ _ (blockMap _ i p).2)

/-- A child block-chart point equal to a seam-chart point of the same child: the seam point lies in the open
child half, and the block coordinates are `childCoord`. Seam points themselves are boundary points. -/
theorem child_seam (w : Vertex T 2) {b : Option (Label (T.kinkCount 2 w))} (p : blockSrc b)
    (q : seamSrc (seamDelta T w) seamEps)
    (h : blockIn T 2 w (blockMap (T.sign 2 w) b p).val = seamChart T w q) :
    0 < (q : ℂ × ℂ).1.im ∧ (p : Ambient) = childCoord (T.kinkCount 2 w)
      (FiniteCorrectedOuterMark.correction (T.sign 2 w)) (seamDelta T w) q := by
  rcases lt_trichotomy (q : ℂ × ℂ).1.im 0 with hlt | heq | hgt
  · obtain ⟨h', hv⟩ := seamChart_parent_value T w q hlt
    rw [hv] at h
    exact absurd h (child_ne_parent T w rfl _ _ (outsideChart_mem _ _))
  · obtain ⟨a, -, -, hv⟩ := seamChart_seam_value T w q heq
    rw [hv] at h
    have h1 := (DistinguishedTorus.isEmbedding_blockIn T 2 w).injective h
    exact absurd (h1 ▸ (blockMap _ b p).2) (fun hi => hi (TorusNeighborhood.correctedMark_mem_boundary _ a))
  · obtain ⟨h', hv⟩ := seamChart_child_value T w q hgt
    rw [hv] at h
    exact ⟨hgt, blockMap_eq_outsideChart _ b p ⟨_, h'⟩ ((DistinguishedTorus.isEmbedding_blockIn T 2 w).injective h)⟩

/-- A child block point equal to a seam point of a sibling forces the same child. -/
theorem child_seam_same {w w' : Vertex T 2} (hpar : (T.children 1 w).1 = (T.children 1 w').1)
    (y : FiniteKinkPlumbing.Space (T.sign 2 w))
    (q : seamSrc (seamDelta T w') seamEps) (h : blockIn T 2 w y = seamChart T w' q) : w = w' := by
  by_contra hne
  by_cases him : (q : ℂ × ℂ).1.im < 0
  · obtain ⟨h', hv⟩ := seamChart_parent_value T w' q him
    rw [hv] at h
    exact child_ne_parent T w hpar _ _ (outsideChart_mem _ _) h
  · rw [seamChart_child T w' q (not_lt.mp him)] at h
    exact child_ne_child T hne _ _ h

/-- Seam charts of distinct siblings never meet. -/
theorem seam_seam_same {w w' : Vertex T 2} (hpar : (T.children 1 w).1 = (T.children 1 w').1)
    (q : seamSrc (seamDelta T w) seamEps) (q' : seamSrc (seamDelta T w') seamEps)
    (h : seamChart T w q = seamChart T w' q') : w = w' := by
  by_contra hne
  by_cases him : (q : ℂ × ℂ).1.im < 0 <;> by_cases him' : (q' : ℂ × ℂ).1.im < 0
  · rw [seamChart_parent T w q him.le, seamChart_parent T w' q' him'.le] at h
    exact hne (parent_base_inj T hpar q.2 q'.2 (blockIn_outside_base T _ _ h))
  · obtain ⟨h', hv⟩ := seamChart_parent_value T w q him
    rw [hv, seamChart_child T w' q' (not_lt.mp him')] at h
    exact child_ne_parent T w' hpar.symm _ _ (outsideChart_mem _ _) h.symm
  · obtain ⟨h', hv⟩ := seamChart_parent_value T w' q' him'
    rw [hv, seamChart_child T w q (not_lt.mp him)] at h
    exact child_ne_parent T w hpar _ _ (outsideChart_mem _ _) h
  · rw [seamChart_child T w q (not_lt.mp him), seamChart_child T w' q' (not_lt.mp him')] at h
    exact child_ne_child T hne _ _ h

/-- The parent-half inverse supplied by the inverse function theorem: smooth on the image only. -/
theorem parentQ (w : Vertex T 2) : ∃ Q : ℂ × ℂ → ℂ × ℂ,
    ContDiffOn ℝ ∞ Q (parentCoord (T.sign 1 (T.children 1 w).1) (T.children 1 w).2 ''
      (seamSrc (seamDelta T w) seamEps ∩ {q | q.1.im < 0})) ∧
    ∀ q ∈ seamSrc (seamDelta T w) seamEps ∩ {q | q.1.im < 0},
      Q (parentCoord (T.sign 1 (T.children 1 w).1) (T.children 1 w).2 q) = q := by
  set U := seamSrc (seamDelta T w) seamEps ∩ {q : ℂ × ℂ | q.1.im < 0} with hU
  have hUo : IsOpen U := (isOpen_seamSrc _ _).inter (isOpen_lt contDiff_im_fst.continuous continuous_const)
  have hpk := ift_package (contDiff_parentCoord (T.sign 1 (T.children 1 w).1) (T.children 1 w).2) (U := U)
    (fun a ha => parentCoord_invertible_on T w ha.1)
  have hinj : InjOn (parentCoord (T.sign 1 (T.children 1 w).1) (T.children 1 w).2) U :=
    (parentCoord_injOn _ _ (ε := seamEps) (by norm_num [seamEps, normalRadius])).mono
      (fun q (hq : q ∈ U) =>
        (⟨hq.1, show q.1.im ≤ 0 from le_of_lt hq.2⟩ : q ∈ seamSrc (seamDelta T w) seamEps ∩ {q : ℂ × ℂ | q.1.im ≤ 0}))
  exact hpk.2 hinj hUo

theorem childR_lt (w : Vertex T 2) {q : ℂ × ℂ} (hq : q ∈ seamSrc (seamDelta T w) seamEps) :
    q.1.im < outerRadius (T.kinkCount 2 w) := by
  have hf := seamSrc_facts (seamDelta_lt T w) hq
  have : (4 : ℝ) ≤ outerRadius (T.kinkCount 2 w) := by
    unfold outerRadius; have : (0 : ℝ) ≤ (T.kinkCount 2 w : ℝ) := Nat.cast_nonneg _; linarith
  linarith [(abs_lt.mp hf.2.2.1).2]

end overlaps

/-! ### The chart family on the outside-seam footprint -/

section family

variable (T : LevelTree) (v : Vertex T 1)

/-- The depth-2 children of `v`. -/
abbrev ChildOf := {w : Vertex T 2 // (T.children 1 w).1 = v}

/-- Chart indices: parent CP3 charts off the spine, child CP3 charts, and one seam chart per child. -/
abbrev OSIndex := WIndex T v ⊕ (Σ w : ChildOf T v, Option (Label (T.kinkCount 2 w.1))) ⊕ ChildOf T v

/-- Chart sources. -/
def osSrc : OSIndex T v → Set Ambient
  | Sum.inl i => wSrc T v i.1
  | Sum.inr (Sum.inl i) => blockSrc i.2
  | Sum.inr (Sum.inr w) => seamSrc (seamDelta T w.1) seamEps

/-- Chart maps into the footprint: the ORIGINAL CP3 charts and the concrete seam charts. -/
def osMap : ∀ i : OSIndex T v, osSrc T v i → outsideSeamSet T v
  | Sum.inl i, p => ⟨((wMap T v i p : depthOneSet T v) : ThreeStageLowSpineComplement T), Or.inl (wMap T v i p).2⟩
  | Sum.inr (Sum.inl i), p =>
    ⟨⟨blockIn T 2 i.1.1 (blockMap (T.sign 2 i.1.1) i.2 p).val, ThreeStageMeridian.depth2_mem T i.1.1 _⟩,
      Or.inr ⟨i.1.1, i.1.2, Or.inl ⟨_, (blockMap (T.sign 2 i.1.1) i.2 p).2, rfl⟩⟩⟩
  | Sum.inr (Sum.inr w), q =>
    ⟨⟨seamChart T w.1 q, seamChart_mem T w.1 q⟩, Or.inr ⟨w.1, w.2, Or.inr ⟨q, rfl⟩⟩⟩

/-- The quotient value of a footprint point. -/
abbrev osVal (x : outsideSeamSet T v) : BlockUnion T := ((x : ThreeStageLowSpineComplement T) : BlockUnion T)

theorem isOpenEmbedding_lift {X : Type*} [TopologicalSpace X] (f : X → outsideSeamSet T v) (g : X → BlockUnion T)
    (hg : IsOpenEmbedding g) (hfg : ∀ x, osVal T v (f x) = g x) : IsOpenEmbedding f := by
  have hι : IsInducing (osVal T v) := IsInducing.subtypeVal.comp IsInducing.subtypeVal
  have hcomp : osVal T v ∘ f = g := funext hfg
  have hfc : Continuous f := hι.continuous_iff.mpr (hcomp ▸ hg.continuous)
  refine ⟨IsEmbedding.of_comp hfc hι.continuous (hcomp ▸ hg.isEmbedding), ?_⟩
  have hr : range f = osVal T v ⁻¹' range g := by
    ext y
    constructor
    · rintro ⟨x, rfl⟩; exact ⟨x, (hfg x).symm⟩
    · rintro ⟨x, hx⟩
      exact ⟨x, Subtype.ext (Subtype.ext ((hfg x).trans hx))⟩
  rw [hr]
  exact hg.isOpen_range.preimage hι.continuous

theorem isOpenEmbedding_wGMap (i : WIndex T v) :
    IsOpenEmbedding (fun p : wSrc T v i.1 => gMap T v i.1 ⟨p.1, wSrc_sub T v i.1 p.2⟩) := by
  have hin : IsOpenEmbedding (fun p : wSrc T v i.1 => (⟨p.1, wSrc_sub T v i.1 p.2⟩ : blockSrc i.1)) := by
    refine ⟨?_, ?_⟩
    · exact IsEmbedding.of_comp (continuous_subtype_val.subtype_mk _) continuous_subtype_val IsEmbedding.subtypeVal
    · have : range (fun p : wSrc T v i.1 => (⟨p.1, wSrc_sub T v i.1 p.2⟩ : blockSrc i.1)) =
          Subtype.val ⁻¹' wSrc T v i.1 := by
        ext x
        constructor
        · rintro ⟨p, rfl⟩; exact p.2
        · intro hx; exact ⟨⟨x.1, hx⟩, rfl⟩
      rw [this]
      exact (isOpen_wSrc T v i.1).preimage continuous_subtype_val
  exact (isOpenEmbedding_gMap T v i.1).comp hin

theorem seamSrc_nonempty (w : Vertex T 2) : (seamSrc (seamDelta T w) seamEps).Nonempty := by
  refine ⟨(((3 / 4 : ℝ) : ℂ), 0), ?_, ?_, ?_, ?_⟩
  · show (1 : ℝ) / 2 < ((3 / 4 : ℝ) : ℂ).re
    rw [Complex.ofReal_re]; norm_num
  · show ((3 / 4 : ℝ) : ℂ).re < 1
    rw [Complex.ofReal_re]; norm_num
  · show |((3 / 4 : ℝ) : ℂ).im| < seamEps
    rw [Complex.ofReal_im, abs_zero]; exact seamEps_pos
  · show ‖(0 : ℂ)‖ < seamDelta T w
    rw [norm_zero]; exact seamDelta_pos T w

end family

section transitions

variable (T : LevelTree) (v : Vertex T 1)

/-- The local-overlap transition condition for a pair of footprint charts. -/
def TransOK (i j : OSIndex T v) : Prop :=
  ∃ τ : Ambient → Ambient, ContDiffOn ℝ ∞ τ (overlapDom (osMap T v) i j) ∧
    ∀ (p : osSrc T v i) (q : osSrc T v j), osMap T v i p = osMap T v j q → (q : Ambient) = τ p

theorem transOK_of_empty {i j : OSIndex T v}
    (h : ∀ (p : osSrc T v i) (q : osSrc T v j), osMap T v i p = osMap T v j q → False) : TransOK T v i j :=
  ⟨id, contDiffOn_id, fun p q hpq => (h p q hpq).elim⟩

/-- Parent block charts among themselves: the CP4 transitions. -/
theorem os_trans_pp (i j : WIndex T v) : TransOK T v (Sum.inl i) (Sum.inl j) := by
  obtain ⟨τ, hτ, he⟩ := (wFamily T v).trans i j
  refine ⟨τ, hτ.contDiffOn, fun p q hpq => he p q (Subtype.ext ?_)⟩
  exact congrArg (fun x : outsideSeamSet T v => (x : ThreeStageLowSpineComplement T)) hpq

/-- Parent and child block charts never overlap. -/
theorem os_trans_pc (i : WIndex T v) (k : Σ w : ChildOf T v, Option (Label (T.kinkCount 2 w.1))) :
    TransOK T v (Sum.inl i) (Sum.inr (Sum.inl k)) := by
  refine transOK_of_empty T v fun p q hpq => ?_
  have h : blockIn T 1 v (blockMap (T.sign 1 v) i.1 ⟨p.1, wSrc_sub T v i.1 p.2⟩).val =
      blockIn T 2 k.1.1 (blockMap (T.sign 2 k.1.1) k.2 q).val := congrArg (osVal T v) hpq
  exact child_ne_parent T k.1.1 k.1.2 _ _ (blockMap _ _ _).2 h.symm

theorem os_trans_cp (k : Σ w : ChildOf T v, Option (Label (T.kinkCount 2 w.1))) (i : WIndex T v) :
    TransOK T v (Sum.inr (Sum.inl k)) (Sum.inl i) := by
  refine transOK_of_empty T v fun q p hqp => ?_
  have h : blockIn T 2 k.1.1 (blockMap (T.sign 2 k.1.1) k.2 q).val =
      blockIn T 1 v (blockMap (T.sign 1 v) i.1 ⟨p.1, wSrc_sub T v i.1 p.2⟩).val := congrArg (osVal T v) hqp
  exact child_ne_parent T k.1.1 k.1.2 _ _ (blockMap _ _ _).2 h

/-- Parent block chart to seam chart: the IFT inverse `Q`, smooth on the parent image only. -/
theorem os_trans_ps (i : WIndex T v) (w : ChildOf T v) : TransOK T v (Sum.inl i) (Sum.inr (Sum.inr w)) := by
  obtain ⟨Q, hQ, hQl⟩ := parentQ T w.1
  have key : ∀ (p : osSrc T v (Sum.inl i)) (q : osSrc T v (Sum.inr (Sum.inr w))),
      osMap T v (Sum.inl i) p = osMap T v (Sum.inr (Sum.inr w)) q →
      (q : Ambient).1.im < 0 ∧ (p : Ambient) = parentCoord (T.sign 1 (T.children 1 w.1).1) (T.children 1 w.1).2 q := by
    intro p q hpq
    have h : blockIn T 1 v (blockMap (T.sign 1 v) i.1 ⟨p.1, wSrc_sub T v i.1 p.2⟩).val = seamChart T w.1 q :=
      congrArg (osVal T v) hpq
    exact par_seam T w.1 w.2 _ q h
  refine ⟨Q, hQ.mono ?_, fun p q hpq => ?_⟩
  · rintro p ⟨hp, q, hq⟩
    obtain ⟨him, he⟩ := key ⟨p, hp⟩ q hq.symm
    exact ⟨q.1, ⟨q.2, him⟩, he.symm⟩
  · obtain ⟨him, he⟩ := key p q hpq
    rw [he, hQl q.1 ⟨q.2, him⟩]

/-- Seam chart to parent block chart: `parentCoord`. -/
theorem os_trans_sp (w : ChildOf T v) (i : WIndex T v) : TransOK T v (Sum.inr (Sum.inr w)) (Sum.inl i) := by
  refine ⟨parentCoord (T.sign 1 (T.children 1 w.1).1) (T.children 1 w.1).2, (contDiff_parentCoord _ _).contDiffOn,
    fun q p hqp => ?_⟩
  have h : blockIn T 1 v (blockMap (T.sign 1 v) i.1 ⟨p.1, wSrc_sub T v i.1 p.2⟩).val = seamChart T w.1 q :=
    (congrArg (osVal T v) hqp).symm
  exact (par_seam T w.1 w.2 _ q h).2

/-- Child block charts: the CP3 transitions within one child, empty across children. -/
theorem os_trans_cc (k k' : Σ w : ChildOf T v, Option (Label (T.kinkCount 2 w.1))) :
    TransOK T v (Sum.inr (Sum.inl k)) (Sum.inr (Sum.inl k')) := by
  obtain ⟨w, b⟩ := k
  obtain ⟨w', b'⟩ := k'
  by_cases hww : w = w'
  · subst hww
    obtain ⟨τ, hτ, he⟩ := (blockFamily (T.sign 2 w.1)).trans b b'
    refine ⟨τ, hτ.contDiffOn, fun p q hpq => he p q ?_⟩
    have h : blockIn T 2 w.1 (blockMap (T.sign 2 w.1) b p).val = blockIn T 2 w.1 (blockMap (T.sign 2 w.1) b' q).val :=
      congrArg (osVal T v) hpq
    exact Subtype.ext ((DistinguishedTorus.isEmbedding_blockIn T 2 w.1).injective h)
  · refine transOK_of_empty T v fun p q hpq => ?_
    have h : blockIn T 2 w.1 (blockMap (T.sign 2 w.1) b p).val =
        blockIn T 2 w'.1 (blockMap (T.sign 2 w'.1) b' q).val := congrArg (osVal T v) hpq
    exact child_ne_child T (fun e => hww (Subtype.ext e)) _ _ h

/-- Child block chart to its own seam chart: `childInv`, smooth on the slit plane, which contains the overlap. -/
theorem os_trans_cs (k : Σ w : ChildOf T v, Option (Label (T.kinkCount 2 w.1))) (w' : ChildOf T v) :
    TransOK T v (Sum.inr (Sum.inl k)) (Sum.inr (Sum.inr w')) := by
  obtain ⟨w, b⟩ := k
  by_cases hww : w = w'
  · subst hww
    have key : ∀ (p : osSrc T v (Sum.inr (Sum.inl ⟨w, b⟩))) (q : osSrc T v (Sum.inr (Sum.inr w))),
        osMap T v _ p = osMap T v _ q → 0 < (q : Ambient).1.im ∧ (p : Ambient) = childCoord (T.kinkCount 2 w.1)
          (FiniteCorrectedOuterMark.correction (T.sign 2 w.1)) (seamDelta T w.1) q := by
      intro p q hpq
      have h : blockIn T 2 w.1 (blockMap (T.sign 2 w.1) b p).val = seamChart T w.1 q := congrArg (osVal T v) hpq
      exact child_seam T w.1 p q h
    refine ⟨childInv (T.kinkCount 2 w.1) (FiniteCorrectedOuterMark.correction (T.sign 2 w.1)) (seamDelta T w.1),
      (contDiffOn_childInv _ _ _).mono ?_, fun p q hpq => ?_⟩
    · rintro p ⟨hp, q, hq⟩
      obtain ⟨-, he⟩ := key ⟨p, hp⟩ q hq.symm
      change p = _ at he
      rw [he]
      exact ((childCoord_image_eq T w.1 (subset_refl _)).subset ⟨q.1, q.2, rfl⟩).1
    · obtain ⟨-, he⟩ := key p q hpq
      rw [he]
      have hf := seamSrc_facts (seamDelta_lt T w.1) q.2
      exact (childInv_childCoord _ _ (seamDelta_pos T w.1) hf.2.1 (childR_lt T w.1 q.2)).symm
  · refine transOK_of_empty T v fun p q hpq => ?_
    have h : blockIn T 2 w.1 (blockMap (T.sign 2 w.1) b p).val = seamChart T w'.1 q := congrArg (osVal T v) hpq
    exact hww (Subtype.ext (child_seam_same T (w.2.trans w'.2.symm) _ q h))

/-- Seam chart to a child block chart: `childCoord` on its own child, empty across children. -/
theorem os_trans_sc (w : ChildOf T v) (k : Σ w : ChildOf T v, Option (Label (T.kinkCount 2 w.1))) :
    TransOK T v (Sum.inr (Sum.inr w)) (Sum.inr (Sum.inl k)) := by
  obtain ⟨w', b⟩ := k
  by_cases hww : w' = w
  · subst hww
    refine ⟨childCoord (T.kinkCount 2 w'.1) (FiniteCorrectedOuterMark.correction (T.sign 2 w'.1)) (seamDelta T w'.1),
      (contDiff_childCoord _ _ _).contDiffOn, fun q p hqp => ?_⟩
    have h : blockIn T 2 w'.1 (blockMap (T.sign 2 w'.1) b p).val = seamChart T w'.1 q :=
      (congrArg (osVal T v) hqp).symm
    exact (child_seam T w'.1 p q h).2
  · refine transOK_of_empty T v fun q p hqp => ?_
    have h : blockIn T 2 w'.1 (blockMap (T.sign 2 w'.1) b p).val = seamChart T w.1 q :=
      (congrArg (osVal T v) hqp).symm
    exact hww (Subtype.ext (child_seam_same T (w'.2.trans w.2.symm) _ q h))

/-- Seam charts: the identity on one seam chart (injectivity), empty across children. -/
theorem os_trans_ss (w w' : ChildOf T v) : TransOK T v (Sum.inr (Sum.inr w)) (Sum.inr (Sum.inr w')) := by
  by_cases hww : w = w'
  · subst hww
    refine ⟨id, contDiffOn_id, fun q q' hqq => ?_⟩
    have h : seamChart T w.1 q = seamChart T w.1 q' := congrArg (osVal T v) hqq
    exact congrArg Subtype.val (injective_seamChart T w.1 h).symm
  · refine transOK_of_empty T v fun q q' hqq => ?_
    have h : seamChart T w.1 q = seamChart T w'.1 q' := congrArg (osVal T v) hqq
    exact hww (Subtype.ext (seam_seam_same T (w.2.trans w'.2.symm) q q' h))

/-- **The footprint chart family has locally smooth transitions on every actual overlap.** -/
theorem osFamily : LocalFamily (osSrc T v) (osMap T v) where
  isOpen_src i := by
    rcases i with i | k | w
    · exact isOpen_wSrc T v i.1
    · exact (blockFamily (T.sign 2 k.1.1)).isOpen_src k.2
    · exact isOpen_seamSrc _ _
  nonempty i := by
    rcases i with i | k | w
    · exact i.2.to_subtype
    · exact (blockFamily (T.sign 2 k.1.1)).nonempty k.2
    · exact (seamSrc_nonempty T w.1).to_subtype
  emb i := by
    rcases i with i | k | w
    · exact isOpenEmbedding_lift T v _ _ (isOpenEmbedding_wGMap T v i) (fun p => rfl)
    · exact isOpenEmbedding_lift T v _ (blockIn T 2 k.1.1 ∘ (Subtype.val ∘ blockMap (T.sign 2 k.1.1) k.2))
        (isOpenEmbedding_blockIn_two_comp T k.1.1 ((isOpen_blockInterior _).isOpenEmbedding_subtypeVal.comp
          ((blockFamily (T.sign 2 k.1.1)).emb k.2)) (by rintro _ ⟨x, rfl⟩; exact (blockMap _ k.2 x).2))
        (fun p => rfl)
    · exact isOpenEmbedding_lift T v _ (seamChart T w.1) (isOpenEmbedding_seamChart T w.1) (fun q => rfl)
  cover x := by
    obtain ⟨y, hy⟩ := x
    rcases hy with hd | ⟨w, hw, hb | hs⟩
    · obtain ⟨i, p, hp⟩ := (wFamily T v).cover ⟨y, hd⟩
      refine ⟨Sum.inl i, p, Subtype.ext ?_⟩
      exact congrArg (fun x : depthOneSet T v => (x : ThreeStageLowSpineComplement T)) hp
    · obtain ⟨z, hz, hzy⟩ := hb
      obtain ⟨b, p, hp⟩ := (blockFamily (T.sign 2 w)).cover ⟨z, hz⟩
      refine ⟨Sum.inr (Sum.inl ⟨⟨w, hw⟩, b⟩), p, Subtype.ext (Subtype.ext ?_)⟩
      change blockIn T 2 w (blockMap (T.sign 2 w) b p).val = y.val
      rw [hp]
      exact hzy
    · obtain ⟨q, hq⟩ := hs
      exact ⟨Sum.inr (Sum.inr ⟨w, hw⟩), q, Subtype.ext (Subtype.ext hq)⟩
  trans i j := by
    rcases i with i | k | w <;> rcases j with j | k' | w'
    · exact os_trans_pp T v i j
    · exact os_trans_pc T v i k'
    · exact os_trans_ps T v i w'
    · exact os_trans_cp T v k j
    · exact os_trans_cc T v k k'
    · exact os_trans_cs T v k w'
    · exact os_trans_sp T v w j
    · exact os_trans_sc T v w k'
    · exact os_trans_ss T v w w'

end transitions

/-! ### Openness, the marked chart and the final theorems -/

section final

variable (T : LevelTree) (v : Vertex T 1)

/-- The footprint is open: the depth-1 set, the depth-2 interiors (`A = ∅` seam openness) and the seam-chart
ranges are open in the ORIGINAL complement. -/
theorem isOpen_outsideSeamSet : IsOpen (outsideSeamSet T v) := by
  rw [isOpen_iff_forall_mem_open]
  rintro x (hd | ⟨w, hw, hb | hs⟩)
  · exact ⟨depthOneSet T v, subset_union_left, isOpen_depthOneSet T v, hd⟩
  · exact ⟨Subtype.val ⁻¹' (blockIn T 2 w '' blockInterior (T.sign 2 w)), fun y hy => Or.inr ⟨w, hw, Or.inl hy⟩,
      (isOpen_blockIn_two_image T w _ (isOpen_blockInterior _) subset_rfl).preimage continuous_subtype_val, hb⟩
  · exact ⟨Subtype.val ⁻¹' range (seamChart T w), fun y hy => Or.inr ⟨w, hw, Or.inr hy⟩,
      (isOpenEmbedding_seamChart T w).isOpen_range.preimage continuous_subtype_val, hs⟩

/-- **The marked chart in the footprint atlas**: the CP4 marking followed by the right-port disk chart of kink
`j`, now a chart of the footprint family. -/
def osMarkedChart (hT : CoreCassonTarget.NoTerminalVertices T) (j : Fin (T.kinkCount 1 v)) :
    @PartialDiffeomorph ℝ _ Ambient _ _ InteriorHalfSpace.E4 _ _ Ambient _ (EuclideanHalfSpace 4) _ 𝓘(ℝ, Ambient)
      (𝓡∂ 4) Ambient _ _ (outsideSeamSet T v) _ (lChartedSpace (osFamily T v)) ∞ :=
  letI := lChartedSpace (osFamily T v)
  haveI := lIsManifold (osFamily T v)
  { toPartialEquiv := (markPE (T.sign 1 v j) (center ((j, true) : Label _))).trans
      (lChartDiffeo (osFamily T v) (Sum.inl (markIndex T v hT j))).toPartialEquiv
    open_source := by
      rw [PartialEquiv.trans_source]
      exact (contDiffOn_markFwd _ _).continuousOn.isOpen_inter_preimage (isOpen_annulus _)
        (lChartDiffeo (osFamily T v) (Sum.inl (markIndex T v hT j))).open_source
    open_target := by
      rw [PartialEquiv.trans_target]
      exact (lChartDiffeo (osFamily T v)
        (Sum.inl (markIndex T v hT j))).contMDiffOn_invFun.continuousOn.isOpen_inter_preimage
        (lChartDiffeo (osFamily T v) (Sum.inl (markIndex T v hT j))).open_target (isOpen_markTarget _ _)
    contMDiffOn_toFun := by
      have hμ : ContMDiffOn 𝓘(ℝ, Ambient) 𝓘(ℝ, Ambient) ∞ (markFwd (T.sign 1 v j) (center ((j, true) : Label _)))
          (annulus (collarWidth / 2)) := (contDiffOn_markFwd _ _).contMDiffOn
      exact (lChartDiffeo (osFamily T v) (Sum.inl (markIndex T v hT j))).contMDiffOn_toFun.comp
        (hμ.mono inter_subset_left) (fun p hp => hp.2)
    contMDiffOn_invFun := by
      have hν : ContMDiffOn 𝓘(ℝ, Ambient) 𝓘(ℝ, Ambient) ∞ (markInv (T.sign 1 v j) (center ((j, true) : Label _)))
          (markTarget (T.sign 1 v j) (center ((j, true) : Label _))) :=
        ((contDiffOn_markInv _ _).mono (fun q hq => ⟨hq.1, hq.2.1⟩)).contMDiffOn
      exact hν.comp ((lChartDiffeo (osFamily T v) (Sum.inl (markIndex T v hT j))).contMDiffOn_invFun.mono
        inter_subset_left) (fun q hq => hq.2) }

end final

/-- **The outside-seam compatible atlas (frozen `outsideSeamCompatibleAtlasTarget`).** -/
theorem outsideSeamCompatibleAtlas_holds : outsideSeamCompatibleAtlasTarget := by
  intro T hT v
  let h := osFamily T v
  let := lChartedSpace h
  refine ⟨isOpen_outsideSeamSet T v, lChartedSpace h, lIsManifold h, lIsInteriorPoint h,
    fun j => ⟨osMarkedChart T v hT j, ?_, ?_⟩,
    fun w hw => ⟨lChartDiffeo h (Sum.inr (Sum.inr ⟨w, hw⟩)), lChartDiffeo_source h (Sum.inr (Sum.inr ⟨w, hw⟩)),
      fun q hq => ?_⟩,
    fun i hi => ⟨lChartDiffeo h (Sum.inl ⟨i, hi⟩), lChartDiffeo_source h (Sum.inl ⟨i, hi⟩), fun p hp => ?_⟩,
    fun w hw i => ⟨lChartDiffeo h (Sum.inr (Sum.inl ⟨⟨w, hw⟩, i⟩)),
      lChartDiffeo_source h (Sum.inr (Sum.inl ⟨⟨w, hw⟩, i⟩)), fun p hp => ?_⟩⟩
  · intro p hp
    refine ⟨hp, ?_⟩
    change markFwd _ _ p ∈ (lChartDiffeo h (Sum.inl (markIndex T v hT j))).toPartialEquiv.source
    rw [lChartDiffeo_source]
    exact markFwd_wSrc T v hT j hp
  · intro p hp
    change osVal T v ((lChartDiffeo h (Sum.inl (markIndex T v hT j))).toPartialEquiv (markFwd _ _ p)) = _
    rw [lChartDiffeo_apply h (Sum.inl (markIndex T v hT j)) _ (markFwd_wSrc T v hT j hp)]
    exact gMap_markFwd T v j hp
  · change osVal T v ((lChartDiffeo h (Sum.inr (Sum.inr ⟨w, hw⟩))).toPartialEquiv q) = _
    rw [lChartDiffeo_apply h (Sum.inr (Sum.inr ⟨w, hw⟩)) q hq]
    rfl
  · change osVal T v ((lChartDiffeo h (Sum.inl ⟨i, hi⟩)).toPartialEquiv p) = _
    rw [lChartDiffeo_apply h (Sum.inl ⟨i, hi⟩) p hp]
    rfl
  · change osVal T v ((lChartDiffeo h (Sum.inr (Sum.inl ⟨⟨w, hw⟩, i⟩))).toPartialEquiv p) = _
    rw [lChartDiffeo_apply h (Sum.inr (Sum.inl ⟨⟨w, hw⟩, i⟩)) p hp]
    rfl

/-- **The outside-seam marked atlas (frozen `outsideSeamAtlasTarget`, literal SPEC).** -/
theorem outsideSeamAtlas_holds : outsideSeamAtlasTarget := by
  intro T hT v
  obtain ⟨ho, A, hM, hI, hmark, -⟩ := outsideSeamCompatibleAtlas_holds T hT v
  exact ⟨ho, A, hM, hI, hmark⟩

end Poincare4D.ThreeStageSmoothAtlas
