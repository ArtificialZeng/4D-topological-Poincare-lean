import H2JIndexZero
import H2LSharedPush

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
open Set Function Topology TopologicalSpace
open scoped Manifold ContDiff

namespace Poincare4D.H2J
open Section10Skeleton OriginalCountableMorseDecomposition ProperCobordism
open H2F H2L A2X NativeComparisonTransport

/-- A shared-cut shear fixes the slit tip, but it moves every point close
to the tip strictly on the physical side of the attachment level. -/
theorem sharedCutPush_moves_physical_side {r g f : ℝ} (hr : 0 < r)
    (hg : g < 0) (hg' : |g| < r) (hf : |f| < r) :
    sharedCutPush hr (1,(g,f)) ≠ (g,f) := by
  intro h
  let a := g-(1:ℝ)*min (slitInverse hr |f|) (min r (max 0 (2*r-|f|))) * rimGate r g
  have ha := congrArg Prod.fst h
  change a = g at ha
  have hv := congrArg Prod.snd h
  change f-(1:ℝ)*min (slitProfile r (-a)) (min r (max 0 (2*r-|a|))) * rimGate r f = f at hv
  rw [ha,rimGate_plateau hr (by linarith)] at hv
  have hp : 0 < slitProfile r (-g) :=
    mul_pos (neg_pos.2 hg) (Real.smoothTransition.pos_of_pos (div_pos (neg_pos.2 hg) hr))
  have hm : 0 < min (slitProfile r (-g)) (min r (max 0 (2*r-|g|))) :=
    lt_min hp (lt_min hr ((show 0 < 2*r-|g| by linarith).trans_le (le_max_right _ _)))
  linarith

/-- The fixed slab line immediately below a bottom attachment obstructs
an exact shared-cut profile whenever the footprint contains the tip base. -/
theorem indexZeroShared_requires_away_clearance
    {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
    [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] {U : Opens P} {seed : OriginalRealization U}
    (O : AnchoredOutput seed) (B X : ℕ → RelTriad U) (M : SlabPreservingMotion O B X 0)
    (f : W U → ℝ) (hf : Continuous f) {r : ℝ} (hr : 0 < r) {p : P}
    (hp : bottom (U : Set P) p ∈ frontier (tail (canonicalWindows O) ((canonicalWindows O).middle 0)))
    (hzero : ∀ x ∈ indexZeroBottomRidge O, f x = 0)
    (hexact : ∀ x, let d := fun y => (pushedInwardDepth O 0 .bottom y,f y)
      d x ∈ rimSquare r → d (M.finish x) = sharedCutPush hr (1,d x)) :
    Sum.inl p ∉ (canonicalFit O 0).yAway := by
  let D := canonicalFit O 0
  let G := pushedInwardDepth O 0 .bottom
  let c : WidthTwo → W U := fun a => (boundaryCollar U).map (Sum.inl p,a)
  let d : WidthTwo → ℝ × ℝ := fun a => (G (c a),f (c a))
  have hc : Continuous c :=
    (boundaryCollar U).embedding.continuous.comp (continuous_const.prodMk continuous_id)
  have hG : Continuous G := (continuous_level U).sub continuous_const
  have hd : Continuous d := (hG.comp hc).prodMk (hf.comp hc)
  have hread (a : WidthTwo) : G (c a) = (a : ℝ) / 8 - D.b / 2 := rfl
  have hz : d D.depth = (0,0) := by
    refine Prod.ext ?_ (hzero _ ⟨p,hp,rfl⟩)
    change G (c D.depth) = 0
    rw [hread]
    change 4*D.b / 8 - D.b / 2 = 0
    ring
  obtain ⟨δ,hδ,hcont⟩ := Metric.continuousAt_iff.1 hd.continuousAt (r/8) (by positivity)
  let s : ℝ := min (δ/2) ((D.depth:ℝ)/2)
  have hh : 0 < (D.depth : ℝ) := by change 0 < 4*D.b; positivity [D.b_pos]
  have hs : 0 < s := lt_min (by positivity) (by positivity)
  have hsd : s ≤ (D.depth : ℝ)/2 := min_le_right _ _
  have hsδ : s ≤ δ/2 := min_le_left _ _
  let a : WidthTwo := ⟨(D.depth : ℝ)-s, by
    constructor
    · linarith
    · linarith [D.depth.property.2]⟩
  have ha : (a : ℝ) ≤ (D.depth : ℝ) := by change (D.depth : ℝ)-s ≤ _; linarith
  have hclose : dist a D.depth < δ := by
    change dist ((D.depth : ℝ)-s) (D.depth : ℝ) < δ
    rw [Real.dist_eq]
    have he : (D.depth:ℝ)-s-(D.depth:ℝ) = -s := by ring
    rw [he,abs_neg,abs_of_pos hs]
    linarith
  have hnear := hcont hclose
  rw [hz,Prod.dist_eq] at hnear
  have hg' := (le_max_left _ _).trans_lt hnear
  have hf' := (le_max_right _ _).trans_lt hnear
  change dist (G (c a)) 0 < r/8 at hg'
  change dist (f (c a)) 0 < r/8 at hf'
  rw [Real.dist_eq,sub_zero] at hg' hf'
  have hgn : G (c a) < 0 := by
    rw [hread]
    change ((4*D.b)-s)/8-D.b/2 < 0
    linarith
  intro hp'
  have hslab : c a ∈ ((canonicalSlabs O B X).Yslabs 0).carrier := Or.inl
    ⟨(Sum.inl p,a),⟨hp',a.property.1,ha⟩,rfl⟩
  have hfixed : M.finish (c a) = c a := M.on_slabs 1 _ (Or.inl hslab)
  have hmem : (G (c a),f (c a)) ∈ rimSquare r := ⟨hg'.le,hf'.le⟩
  have he := hexact (c a) hmem
  rw [hfixed] at he
  exact sharedCutPush_moves_physical_side hr hgn (by linarith) (by linarith) he.symm

end Poincare4D.H2J
