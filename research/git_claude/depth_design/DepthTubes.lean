import DepthDesignContract

/-!
# CL-ACTUAL-DEPTH-DESIGN, CP1: the actual finite standard tubes

Root dispatch `8bac9e4f6`, CP1. These are the facts about the standard depth tubes `range (stdPath T d w)` that the
finite pasting (CP2) needs. All are proved from the true embeddings, with no frontier certificate as input.

* `stdPattern_interior`: every standard child pattern lies strictly inside the open solid torus. This is the block
  bound `block_base_lt` of the explicit target. `disjoint_stdPattern`: distinct children have disjoint standard
  patterns, by `disjoint_targetBlocks`.
* `stdPath_succ_interior`: every tube of depth `≥ 1` lies in the open solid torus.
* `disjoint_stdPath`: distinct vertices of the same depth have DISJOINT standard tubes. The proof is by induction
  along the original ports.
* `ancestor`, `relStd`, `stdPath_ancestor`, `nested_or_disjoint`: a deeper tube is inside the tube of its ancestor
  and disjoint from every other tube of that depth. `boundary_not_mem_deeper`: the boundary torus of a tube meets no
  strictly deeper tube.
* **Three-dimensional invariance of domain** for the open solid torus, `isOpen_image_interiorP`. It is reduced to the
  library's Euclidean `invariance_of_domain_isOpen_image_of_finrank_eq` on `ℂ × ℝ`, through the explicit
  torus-of-revolution embedding `torusRev` and its explicit inverse `torusInv`.
* **`frontier_stdTube`**: the frontier of every standard tube lies in the image of its full parameter boundary torus.

Not claimed: the pasting (CP2), any limit, convergence, diameter decay, smoothness, six-stage control, Casson
standardness, DET or Poincaré.
-/

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096

namespace Poincare4D.ActualDepthDesign

open Set Metric Topology Function
open Poincare4D.ActualSignedRamifiedDesignBridge
open Poincare4D.ActualMultiChildFramed
open Poincare4D.CassonDesignRealization.ArbitraryFinite
open Poincare4D.FiniteBranchingPlumbingTower (LevelTree Vertex rootVertex rootVertex_unique)

/-- The open solid torus of the coface parameters. -/
def interiorP : Set Parameters := {a | ‖(a.2 : ℂ)‖ < 2}

/-- The boundary torus of the coface parameters. -/
def boundaryP : Set Parameters := {a | ‖(a.2 : ℂ)‖ = 2}

/-! ### Standard child patterns -/

theorem stdPattern_interior {n : ℕ} (sign : Fin n → Bool) (k : Fin n) (a : Parameters) :
    ‖((stdPattern sign k a).2 : ℂ)‖ < 2 := by
  rw [stdPattern, patternStd_eq]
  change ‖(2 / FiniteKinkPorts.outerRadius n) • ((multiTarget sign (fun _ => true) sign k a).1 : ℂ)‖ < 2
  have hR := FiniteKinkPorts.outerRadius_pos n
  have hb : ‖((multiTarget sign (fun _ => true) sign k a).1 : ℂ)‖ < FiniteKinkPorts.outerRadius n :=
    block_base_lt k _
  rw [norm_smul, Real.norm_of_nonneg (div_pos two_pos hR).le]
  calc 2 / FiniteKinkPorts.outerRadius n * ‖((multiTarget sign (fun _ => true) sign k a).1 : ℂ)‖
      < 2 / FiniteKinkPorts.outerRadius n * FiniteKinkPorts.outerRadius n :=
        mul_lt_mul_of_pos_left hb (div_pos two_pos hR)
    _ = 2 := div_mul_cancel₀ 2 hR.ne'

theorem disjoint_stdPattern {n : ℕ} (sign : Fin n → Bool) {k k' : Fin n} (h : k ≠ k') :
    Disjoint (range (stdPattern sign k)) (range (stdPattern sign k')) := by
  rw [disjoint_left]
  rintro _ ⟨a, rfl⟩ ⟨b, hb⟩
  have e := congrArg (cofaceParam n) hb
  rw [cofaceParam_patternStd, cofaceParam_patternStd] at e
  have h1 : multiTarget sign (fun _ => true) sign k a ∈ range (targetBlock k) := ⟨_, rfl⟩
  have h2 : multiTarget sign (fun _ => true) sign k a ∈ range (targetBlock k') := by
    rw [← e]
    exact ⟨_, rfl⟩
  exact disjoint_left.mp (disjoint_targetBlocks h) h1 h2

/-! ### Interior, same-depth disjointness -/

theorem stdPath_succ_interior (T : LevelTree) : ∀ (d : ℕ) (w : Vertex T (d + 1)) (a : Parameters),
    ‖((stdPath T (d + 1) w a).2 : ℂ)‖ < 2
  | 0, _, a => stdPattern_interior _ _ a
  | d + 1, _, _ => stdPath_succ_interior T d _ _

theorem stdPath_interior (T : LevelTree) : ∀ (d : ℕ) (w : Vertex T d) (a : Parameters),
    a ∈ interiorP → stdPath T d w a ∈ interiorP
  | 0, _, _, h => h
  | d + 1, w, a, _ => stdPath_succ_interior T d w a

theorem disjoint_stdPath (T : LevelTree) : ∀ (d : ℕ) {w w' : Vertex T d}, w ≠ w' →
    Disjoint (range (stdPath T d w)) (range (stdPath T d w'))
  | 0, w, w', h => absurd ((rootVertex_unique T w).trans (rootVertex_unique T w').symm) h
  | d + 1, w, w', h => by
    have hc : T.children d w ≠ T.children d w' := fun e => h ((T.children d).injective e)
    show Disjoint (range (stdPath T d (T.children d w).1 ∘ stdPattern (T.sign d (T.children d w).1)
        (T.children d w).2)) (range (stdPath T d (T.children d w').1 ∘ stdPattern (T.sign d (T.children d w').1)
        (T.children d w').2))
    generalize T.children d w = c at hc ⊢
    generalize T.children d w' = c' at hc ⊢
    obtain ⟨v, k⟩ := c
    obtain ⟨v', k'⟩ := c'
    by_cases hv : v = v'
    · subst hv
      have hk : k ≠ k' := fun e => hc (by rw [e])
      rw [disjoint_left]
      rintro _ ⟨a, rfl⟩ ⟨b, hb⟩
      have e := injective_stdPath T d v hb
      exact disjoint_left.mp (disjoint_stdPattern (T.sign d v) hk) ⟨a, rfl⟩ ⟨b, e⟩
    · exact (disjoint_stdPath T d hv).mono (range_comp_subset_range _ _) (range_comp_subset_range _ _)

/-! ### Ancestors, nesting -/

/-- The ancestor at depth `d` of a vertex at depth `d + e`, along the original ports. -/
noncomputable def ancestor (T : LevelTree) (d e : ℕ) : Vertex T (d + e) → Vertex T d :=
  Nat.rec (motive := fun e => Vertex T (d + e) → Vertex T d) id (fun e ih w => ih (T.children (d + e) w).1) e

/-- The standard pattern path from the depth-`d` ancestor down to a vertex at depth `d + e`. -/
noncomputable def relStd (T : LevelTree) (d e : ℕ) : Vertex T (d + e) → Parameters → Parameters :=
  Nat.rec (motive := fun e => Vertex T (d + e) → Parameters → Parameters) (fun _ => id)
    (fun e ih w => ih (T.children (d + e) w).1 ∘
      stdPattern (T.sign (d + e) (T.children (d + e) w).1) (T.children (d + e) w).2) e

theorem stdPath_ancestor (T : LevelTree) (d : ℕ) : ∀ (e : ℕ) (w : Vertex T (d + e)),
    stdPath T (d + e) w = stdPath T d (ancestor T d e w) ∘ relStd T d e w
  | 0, _ => rfl
  | e + 1, w => by
    show stdPath T (d + e) (T.children (d + e) w).1 ∘
      stdPattern (T.sign (d + e) (T.children (d + e) w).1) (T.children (d + e) w).2 = _
    rw [stdPath_ancestor T d e]
    rfl

theorem relStd_succ_interior (T : LevelTree) (d : ℕ) : ∀ (e : ℕ) (w : Vertex T (d + (e + 1))) (b : Parameters),
    ‖((relStd T d (e + 1) w b).2 : ℂ)‖ < 2
  | 0, _, b => stdPattern_interior _ _ b
  | e + 1, _, _ => relStd_succ_interior T d e _ _

theorem stdPath_range_subset_ancestor (T : LevelTree) (d e : ℕ) (w : Vertex T (d + e)) :
    range (stdPath T (d + e) w) ⊆ range (stdPath T d (ancestor T d e w)) := by
  rw [stdPath_ancestor]
  exact range_comp_subset_range _ _

/-- A deeper standard tube is inside the tube of its ancestor and disjoint from every other tube of that depth. -/
theorem nested_or_disjoint (T : LevelTree) (d e : ℕ) (u : Vertex T d) (w : Vertex T (d + e)) :
    ancestor T d e w = u ∨ Disjoint (range (stdPath T (d + e) w)) (range (stdPath T d u)) := by
  by_cases h : ancestor T d e w = u
  · exact Or.inl h
  · exact Or.inr ((disjoint_stdPath T d h).mono_left (stdPath_range_subset_ancestor T d e w))

/-- The boundary torus of a standard tube meets no strictly deeper standard tube. -/
theorem boundary_not_mem_deeper (T : LevelTree) (d e : ℕ) (u : Vertex T d) (w : Vertex T (d + (e + 1)))
    (a : Parameters) (ha : ‖(a.2 : ℂ)‖ = 2) : stdPath T d u a ∉ range (stdPath T (d + (e + 1)) w) := by
  rintro ⟨b, hb⟩
  rcases nested_or_disjoint T d (e + 1) u w with h | h
  · rw [stdPath_ancestor, h] at hb
    have hab := injective_stdPath T d u hb
    have hlt := relStd_succ_interior T d e w b
    rw [hab, ha] at hlt
    exact lt_irrefl _ hlt
  · exact disjoint_left.mp h ⟨b, hb⟩ ⟨a, rfl⟩

/-! ### Three-dimensional invariance of domain for the open solid torus -/

/-- The open solid torus in `Real.Angle × ℂ`. -/
def openTorus : Set (Real.Angle × ℂ) := {p | ‖p.2‖ < 2}

/-- The open solid torus of revolution in `ℂ × ℝ`. -/
def revSet : Set (ℂ × ℝ) := {q | (‖q.1‖ - 3) ^ 2 + q.2 ^ 2 < 4}

/-- The torus-of-revolution embedding. -/
def torusRev (p : Real.Angle × ℂ) : ℂ × ℝ := ((3 + p.2.re) • ((p.1.toCircle : Circle) : ℂ), p.2.im)

/-- Its explicit inverse on `revSet`. -/
def torusInv (q : ℂ × ℝ) : Real.Angle × ℂ :=
  ((q.1.arg : Real.Angle), ((‖q.1‖ - 3 : ℝ) : ℂ) + (q.2 : ℂ) * Complex.I)

theorem continuous_toCircle_coe : Continuous (fun u : Real.Angle => ((u.toCircle : Circle) : ℂ)) := by
  have hc : Continuous (fun u : Real.Angle => u.toCircle) := AddCircle.homeomorphCircle'.continuous
  exact continuous_subtype_val.comp hc

theorem continuous_torusRev : Continuous torusRev :=
  ((continuous_const.add (Complex.continuous_re.comp continuous_snd)).smul
    (continuous_toCircle_coe.comp continuous_fst)).prodMk (Complex.continuous_im.comp continuous_snd)

theorem isOpen_openTorus : IsOpen openTorus :=
  isOpen_lt (continuous_norm.comp continuous_snd) continuous_const

theorem isOpen_revSet : IsOpen revSet :=
  isOpen_lt ((((continuous_norm.comp continuous_fst).sub continuous_const).pow 2).add (continuous_snd.pow 2))
    continuous_const

theorem continuousOn_torusInv : ContinuousOn torusInv revSet := by
  intro q hq
  have hq1 : q.1 ≠ 0 := by
    intro h0
    have hq' : (‖q.1‖ - 3) ^ 2 + q.2 ^ 2 < 4 := hq
    rw [h0, norm_zero] at hq'
    nlinarith [sq_nonneg q.2]
  apply ContinuousAt.continuousWithinAt
  apply ContinuousAt.prodMk
  · exact (Complex.continuousAt_arg_coe_angle hq1).comp continuous_fst.continuousAt
  · exact ((Complex.continuous_ofReal.comp ((continuous_norm.comp continuous_fst).sub continuous_const)).add
      ((Complex.continuous_ofReal.comp continuous_snd).mul continuous_const)).continuousAt

theorem norm_rev_fst (p : Real.Angle × ℂ) (hp : p ∈ openTorus) :
    ‖(torusRev p).1‖ = 3 + p.2.re := by
  have hre : |p.2.re| < 2 := lt_of_le_of_lt (Complex.abs_re_le_norm p.2) hp
  change ‖(3 + p.2.re) • ((p.1.toCircle : Circle) : ℂ)‖ = _
  rw [norm_smul, Circle.norm_coe, mul_one, Real.norm_of_nonneg (by linarith [neg_abs_le p.2.re])]

theorem torusRev_mem (p : Real.Angle × ℂ) (hp : p ∈ openTorus) : torusRev p ∈ revSet := by
  change (‖(torusRev p).1‖ - 3) ^ 2 + p.2.im ^ 2 < 4
  rw [norm_rev_fst p hp]
  have h2 : ‖p.2‖ ^ 2 < 4 := by
    have h0 := norm_nonneg p.2
    have hp' : ‖p.2‖ < 2 := hp
    nlinarith
  rw [Complex.sq_norm, Complex.normSq_apply] at h2
  nlinarith

theorem torusInv_torusRev (p : Real.Angle × ℂ) (hp : p ∈ openTorus) : torusInv (torusRev p) = p := by
  have hre : |p.2.re| < 2 := lt_of_le_of_lt (Complex.abs_re_le_norm p.2) hp
  have hpos : 0 < 3 + p.2.re := by linarith [neg_abs_le p.2.re]
  apply Prod.ext
  · change ((((3 + p.2.re) • ((p.1.toCircle : Circle) : ℂ))).arg : Real.Angle) = p.1
    rw [Complex.real_smul, Complex.arg_real_mul _ hpos, Real.Angle.arg_toCircle]
  · change ((‖(torusRev p).1‖ - 3 : ℝ) : ℂ) + ((p.2.im : ℝ) : ℂ) * Complex.I = p.2
    rw [norm_rev_fst p hp]
    simp only [add_sub_cancel_left]
    exact Complex.re_add_im p.2

theorem torusInv_mem (q : ℂ × ℝ) (hq : q ∈ revSet) : torusInv q ∈ openTorus := by
  change ‖((‖q.1‖ - 3 : ℝ) : ℂ) + (q.2 : ℂ) * Complex.I‖ < 2
  have hq' : (‖q.1‖ - 3) ^ 2 + q.2 ^ 2 < 4 := hq
  have hsq : ‖((‖q.1‖ - 3 : ℝ) : ℂ) + (q.2 : ℂ) * Complex.I‖ ^ 2 < 2 ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_add_mul_I]
    linarith
  exact lt_of_pow_lt_pow_left₀ 2 (by norm_num) hsq

theorem torusRev_torusInv (q : ℂ × ℝ) : torusRev (torusInv q) = q := by
  apply Prod.ext
  · change (3 + (((‖q.1‖ - 3 : ℝ) : ℂ) + (q.2 : ℂ) * Complex.I).re) •
        (((q.1.arg : Real.Angle).toCircle : Circle) : ℂ) = q.1
    have hre : (((‖q.1‖ - 3 : ℝ) : ℂ) + (q.2 : ℂ) * Complex.I).re = ‖q.1‖ - 3 := by simp
    rw [hre, add_sub_cancel, Real.Angle.toCircle_coe, Circle.coe_exp, Complex.real_smul]
    exact Complex.norm_mul_exp_arg_mul_I q.1
  · change (((‖q.1‖ - 3 : ℝ) : ℂ) + (q.2 : ℂ) * Complex.I).im = q.2
    simp

/-- **Invariance of domain for the open solid torus**: an injective continuous self-map of the open solid torus has
open image. -/
theorem isOpen_image_openTorus {F : Real.Angle × ℂ → Real.Angle × ℂ} (hF : ContinuousOn F openTorus)
    (hinj : InjOn F openTorus) (hmaps : MapsTo F openTorus openTorus) : IsOpen (F '' openTorus) := by
  let g : ℂ × ℝ → ℂ × ℝ := fun q => torusRev (F (torusInv q))
  have hgc : ContinuousOn g revSet :=
    continuous_torusRev.comp_continuousOn (hF.comp continuousOn_torusInv (fun q hq => torusInv_mem q hq))
  have hgi : InjOn g revSet := by
    intro q hq q' hq' he
    have h1 := congrArg torusInv he
    simp only [g] at h1
    rw [torusInv_torusRev _ (hmaps (torusInv_mem q hq)), torusInv_torusRev _ (hmaps (torusInv_mem q' hq'))] at h1
    have h2 := hinj (torusInv_mem q hq) (torusInv_mem q' hq') h1
    rw [← torusRev_torusInv q, ← torusRev_torusInv q', h2]
  have hopen : IsOpen (g '' revSet) :=
    DifferentialGeometry.Topology.invariance_of_domain_isOpen_image_of_finrank_eq rfl isOpen_revSet hgc hgi
  have heq : F '' openTorus = openTorus ∩ torusRev ⁻¹' (g '' revSet) := by
    ext y
    constructor
    · rintro ⟨p, hp, rfl⟩
      refine ⟨hmaps hp, torusRev p, torusRev_mem p hp, ?_⟩
      simp only [g]
      rw [torusInv_torusRev p hp]
    · rintro ⟨hy, q, hq, hqy⟩
      refine ⟨torusInv q, torusInv_mem q hq, ?_⟩
      have h1 := congrArg torusInv hqy
      simp only [g] at h1
      rw [torusInv_torusRev _ (hmaps (torusInv_mem q hq)), torusInv_torusRev y hy] at h1
      exact h1
  rw [heq]
  exact isOpen_openTorus.inter (hopen.preimage continuous_torusRev)

/-! ### Transfer to the coface parameters -/

/-- The coface parameters inside `Real.Angle × ℂ`. -/
def toAC (a : Parameters) : Real.Angle × ℂ := (a.1, (a.2 : ℂ))

theorem clamp_mem (z : ℂ) : (2 / max 2 ‖z‖) • z ∈ closedBall (0 : ℂ) 2 := by
  have hm : 0 < max 2 ‖z‖ := lt_max_of_lt_left two_pos
  rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg (div_pos two_pos hm).le, div_mul_eq_mul_div,
    div_le_iff₀ hm]
  nlinarith [le_max_right 2 ‖z‖]

/-- A continuous retraction of `Real.Angle × ℂ` onto the coface parameters (radial clamp). -/
def fromAC (p : Real.Angle × ℂ) : Parameters := (p.1, ⟨(2 / max 2 ‖p.2‖) • p.2, clamp_mem p.2⟩)

theorem continuous_toAC : Continuous toAC :=
  continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd)

theorem continuous_fromAC : Continuous fromAC := by
  refine continuous_fst.prodMk (Continuous.subtype_mk ?_ _)
  exact (continuous_const.div ((continuous_const.max (continuous_norm.comp continuous_snd)))
    (fun p => (lt_max_of_lt_left two_pos).ne')).smul continuous_snd

theorem injective_toAC : Injective toAC := by
  intro a b h
  have h1 : (toAC a).1 = (toAC b).1 := congrArg Prod.fst h
  have h2 : (toAC a).2 = (toAC b).2 := congrArg Prod.snd h
  exact Prod.ext h1 (Subtype.ext h2)

theorem toAC_fromAC (p : Real.Angle × ℂ) (hp : ‖p.2‖ ≤ 2) : toAC (fromAC p) = p := by
  have hm : max 2 ‖p.2‖ = 2 := max_eq_left hp
  change (p.1, (2 / max 2 ‖p.2‖) • p.2) = p
  rw [hm, div_self two_ne_zero, one_smul]

theorem fromAC_toAC (a : Parameters) : fromAC (toAC a) = a :=
  injective_toAC (toAC_fromAC (toAC a) (mem_closedBall_zero_iff.1 a.2.2))

/-- **Invariance of domain for the coface parameters**: an injective continuous self-map that keeps the open solid
torus inside itself has open image of it. -/
theorem isOpen_image_interiorP {f : Parameters → Parameters} (hf : Continuous f) (hinj : Injective f)
    (hint : ∀ a, a ∈ interiorP → f a ∈ interiorP) : IsOpen (f '' interiorP) := by
  let F : Real.Angle × ℂ → Real.Angle × ℂ := fun p => toAC (f (fromAC p))
  have hfrom : ∀ p ∈ openTorus, fromAC p ∈ interiorP := by
    intro p hp
    change ‖(2 / max 2 ‖p.2‖) • p.2‖ < 2
    rw [max_eq_left (le_of_lt hp), div_self two_ne_zero, one_smul]
    exact hp
  have hFc : ContinuousOn F openTorus := (continuous_toAC.comp (hf.comp continuous_fromAC)).continuousOn
  have hFi : InjOn F openTorus := by
    intro p hp p' hp' he
    have h1 := hinj (injective_toAC he)
    rw [← toAC_fromAC p (le_of_lt hp), ← toAC_fromAC p' (le_of_lt hp'), h1]
  have hFm : MapsTo F openTorus openTorus := fun p hp => hint _ (hfrom p hp)
  have hopen := isOpen_image_openTorus hFc hFi hFm
  have heq : f '' interiorP = toAC ⁻¹' (F '' openTorus) := by
    ext y
    constructor
    · rintro ⟨a, ha, rfl⟩
      refine ⟨toAC a, ha, ?_⟩
      simp only [F]
      rw [fromAC_toAC]
    · rintro ⟨p, hp, hpy⟩
      exact ⟨fromAC p, hfrom p hp, injective_toAC hpy⟩
  rw [heq]
  exact hopen.preimage continuous_toAC

/-- The frontier of the image of an injective continuous self-map, which keeps the open solid torus inside itself, lies
in the image of the boundary torus. -/
theorem frontier_range_subset {f : Parameters → Parameters} (hf : Continuous f) (hinj : Injective f)
    (hint : ∀ a, a ∈ interiorP → f a ∈ interiorP) : frontier (range f) ⊆ f '' boundaryP := by
  intro y hy
  have hclosed : IsClosed (range f) := (isCompact_range hf).isClosed
  have hy1 : y ∈ range f := by
    have := hy.1
    rwa [hclosed.closure_eq] at this
  obtain ⟨a, rfl⟩ := hy1
  have hsub : f '' interiorP ⊆ interior (range f) :=
    interior_maximal (image_subset_range _ _) (isOpen_image_interiorP hf hinj hint)
  refine ⟨a, ?_, rfl⟩
  by_contra hne
  have hlt : ‖(a.2 : ℂ)‖ < 2 := lt_of_le_of_ne (mem_closedBall_zero_iff.1 a.2.2) hne
  exact hy.2 (hsub ⟨a, hlt, rfl⟩)

/-! ### The standard tubes -/

theorem isClosed_stdTube (T : LevelTree) (d : ℕ) (w : Vertex T d) : IsClosed (range (stdPath T d w)) :=
  (isCompact_range (continuous_stdPath T d w)).isClosed

/-- **The frontier of every standard tube lies in the image of its full parameter boundary torus.** -/
theorem frontier_stdTube (T : LevelTree) (d : ℕ) (w : Vertex T d) :
    frontier (range (stdPath T d w)) ⊆ stdPath T d w '' boundaryP :=
  frontier_range_subset (continuous_stdPath T d w) (injective_stdPath T d w) (stdPath_interior T d w)

end Poincare4D.ActualDepthDesign
