import ClosedNormalSeamTarget


/-!
# CL-ACTUAL-CLOSED-NORMAL-SEAM: proof

The actual 4D port seam with the ENTIRE closed normal disk (normal rim included), in the SAME quotient.

- **Pieces, continuity, injectivity.** These are the strict file's closed-piece pasting and quotient collision
  criterion, re-proved on `closedSource`. Only the base bound `‖z‖ > R − 1/32 > r` is used;
  `GlobalPlumbingSeam.tubeMap_eq_port` is reused.
- **Relative openness (new).** A source-open `V` is `closedSource ∩ W` with `W` ambient-open (`isOpen_induced_iff`).
  The preimages of `F '' V` in both adjunction pieces are `localCoords⁻¹` and `outsideCoords⁻¹` of
  `closedSource ∩ W`.
  - On the local side `localCoords_second_le` forces the other coordinate `≤ r` near the seam. This is the cross-set
    dichotomy of the closed plumbing.
  - On the outside side the normal coordinate always lies in `closedBall r`.

  So `closedSource` may be replaced by the OPEN band, and both preimages are open. The quotient criterion of the
  adjunction finishes. The strict `isOpen_source` is NOT used; the source is in fact not ambient-open
  (`not_isOpen_closedSource`).
- **Laws.**
  - Boundary iff `‖w‖ = r`: `lowTube_mem_localBoundary_iff`, and the outside good set `‖base‖ < 3 ∧ ‖w‖ < r`.
  - Every port `(z,w) : Torus` (`portPoint`) maps to `localInclusion (localPorts (b,p))` and, by
    `innerPort_coherence`, to `outsideInclusion (outsidePort b p)`.
  - The strict and boundary seam maps are restrictions of `F` (by `rfl` piecewise).
- **Finite transport.**
  - `closedLift` goes into the SAME `FiniteKinkGeneratorTubes.CommonSpace`, through the canonical
    `commonRangeHomeomorph`, with corridor membership from `highBase_mem_corridor`.
  - `finiteClosedSeamMap = actualMap ∘ closedLift` is an `IsOpenEmbedding`.
  - The literal representatives come from `actualMap_local`/`actualMap_outside`, with coordinates
    `(center a + z, w)` (`translation_hole`).
  - Boundary iff `‖w‖ = r`: `FiniteKinkBoundary.*_mem_iff`, with base `< outerRadius n`.
  - Every finite closed port is covered (`adjunction_coherence`).

NOT claimed: the full Stage PS atlas (root's `actual_concave_collar_coverage` handles the other sheets), framing, DET,
infinite Casson.
-/
noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
namespace Poincare4D.ActualClosedNormalSeamProof
open Set Metric Topology Function
open DifferentialGeometry.Topology GlobalSelfPlumbing
open ActualClosedNormalSeamNext

section Basic

theorem base_gt_normal (p : ClosedSource) : normalRadius < ‖(p : Ambient).1‖ := by
  have h := p.2.1
  norm_num [portRadius, normalRadius, GlobalPlumbingSeam.width] at *
  linarith

theorem normal_le (p : ClosedSource) : ‖(p : Ambient).2‖ ≤ normalRadius := p.2.2.2

theorem isClosed_lowPiece : IsClosed lowPiece :=
  isClosed_le (continuous_fst.comp continuous_subtype_val).norm continuous_const

theorem isClosed_highPiece : IsClosed highPiece :=
  isClosed_le continuous_const (continuous_fst.comp continuous_subtype_val).norm

theorem pieces_cover : lowPiece ∪ highPiece = univ := by
  ext p
  simp only [lowPiece, highPiece, mem_union, mem_ofPred_eq, mem_univ, iff_true]
  exact le_total _ _

theorem continuous_lowTube : Continuous lowTube :=
  (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _

theorem continuous_highOutside (b : Bool) : Continuous (highOutside b) := by
  have hc : Continuous (fun p : highPiece => (p.1 : Ambient)) :=
    continuous_subtype_val.comp continuous_subtype_val
  exact ((continuous_const.add (continuous_fst.comp hc)).subtype_mk _).prodMk
    ((continuous_snd.comp hc).subtype_mk _)

def lowMap (negative b : Bool) (p : lowPiece) : Space negative :=
  localInclusion negative (GlobalPlumbingSeam.tubeMap negative b (lowTube p))

def highMap (negative b : Bool) (p : highPiece) : Space negative :=
  outsideInclusion negative (highOutside b p)

theorem continuous_lowMap (negative b : Bool) : Continuous (lowMap negative b) :=
  (isClosedEmbedding_localInclusion negative).continuous.comp
    ((GlobalPlumbingSeam.continuous_tubeMap negative b).comp continuous_lowTube)

theorem continuous_highMap (negative b : Bool) : Continuous (highMap negative b) :=
  (isClosedEmbedding_outsideInclusion negative).continuous.comp (continuous_highOutside b)

theorem lowMap_eq_highMap (negative b : Bool) (p : ClosedSource) (hl : p ∈ lowPiece) (hh : p ∈ highPiece) :
    lowMap negative b ⟨p, hl⟩ = highMap negative b ⟨p, hh⟩ := by
  have hn : ‖(p : Ambient).1‖ = portRadius := le_antisymm hl hh
  let a : Ports := (b, ⟨(p : Ambient).1, mem_sphere_zero_iff_norm.mpr hn⟩,
    ⟨(p : Ambient).2, mem_closedBall_zero_iff.mpr (normal_le p)⟩)
  have hlow : localPorts negative a = GlobalPlumbingSeam.tubeMap negative b (lowTube ⟨p, hl⟩) := by cases b <;> rfl
  have hhigh : outsidePorts a = highOutside b ⟨p, hh⟩ := rfl
  have h := innerPort_coherence negative a
  rw [hlow, hhigh] at h
  exact h

theorem closedSeamMap_low (negative b : Bool) (p : lowPiece) :
    closedSeamMap negative b p.1 = lowMap negative b p := by
  rw [closedSeamMap, dite_eq_left p.2]
  rfl

theorem closedSeamMap_high (negative b : Bool) (p : highPiece) :
    closedSeamMap negative b p.1 = highMap negative b p := by
  by_cases h : p.1 ∈ lowPiece
  · rw [closedSeamMap_low negative b ⟨p.1, h⟩]
    exact lowMap_eq_highMap negative b p.1 h p.2
  · rw [closedSeamMap, dite_eq_right h]
    rfl

theorem continuous_closedSeamMap (negative b : Bool) : Continuous (closedSeamMap negative b) := by
  have hl : ContinuousOn (closedSeamMap negative b) lowPiece := by
    rw [continuousOn_iff_continuous_domRestrict]
    exact (continuous_lowMap negative b).congr (fun p => (closedSeamMap_low negative b p).symm)
  have hh : ContinuousOn (closedSeamMap negative b) highPiece := by
    rw [continuousOn_iff_continuous_domRestrict]
    exact (continuous_highMap negative b).congr (fun p => (closedSeamMap_high negative b p).symm)
  rw [← continuousOn_univ, ← pieces_cover]
  exact hl.union_of_isClosed hh isClosed_lowPiece isClosed_highPiece

theorem injective_lowMap (negative b : Bool) : Injective (lowMap negative b) := by
  intro p q h
  have he := GlobalPlumbingSeam.injective_tubeMap negative b ((isClosedEmbedding_localInclusion negative).injective h)
  apply Subtype.ext
  apply Subtype.ext
  exact congrArg (fun x : GlobalPlumbingSeam.Tube => (x : Ambient)) he

theorem injective_highMap (negative b : Bool) : Injective (highMap negative b) := by
  intro p q h
  have he := (isClosedEmbedding_outsideInclusion negative).injective h
  have hb := congrArg (fun x : Outside => (x.1 : Plane)) he
  have hw := congrArg (fun x : Outside => (x.2 : Plane)) he
  apply Subtype.ext
  apply Subtype.ext
  exact Prod.ext (add_left_cancel hb) hw

theorem lowMap_eq_highMap_imp (negative b : Bool) (p : lowPiece) (q : highPiece)
    (h : lowMap negative b p = highMap negative b q) : p.1 = q.1 := by
  obtain ⟨a, ha, hq⟩ := (adjunction_cell_eq_lower_iff (localPorts negative) outsidePorts injective_outsidePorts
    (GlobalPlumbingSeam.tubeMap negative b (lowTube p)) (highOutside b q)).mp h
  obtain ⟨hb, hp⟩ := GlobalPlumbingSeam.tubeMap_eq_port negative b (lowTube p) a (base_gt_normal p.1) ha.symm
  have hz := congrArg (fun x : Outside => (x.1 : Plane)) hq
  have hw := congrArg (fun x : Outside => (x.2 : Plane)) hq
  change GlobalSelfPlumbing.center a.1 + (a.2.1 : Plane) = GlobalSelfPlumbing.center b + (q.1 : Ambient).1 at hz
  rw [hb] at hz
  apply Subtype.ext
  exact hp.trans (Prod.ext (add_left_cancel hz) hw)

theorem injective_closedSeamMap (negative b : Bool) : Injective (closedSeamMap negative b) := by
  intro p q h
  by_cases hp : p ∈ lowPiece <;> by_cases hq : q ∈ lowPiece
  · rw [closedSeamMap_low negative b ⟨p, hp⟩, closedSeamMap_low negative b ⟨q, hq⟩] at h
    exact congrArg Subtype.val (injective_lowMap negative b h)
  · rw [closedSeamMap_low negative b ⟨p, hp⟩, closedSeamMap_high negative b ⟨q, not_low_mem_high hq⟩] at h
    exact lowMap_eq_highMap_imp negative b _ _ h
  · rw [closedSeamMap_high negative b ⟨p, not_low_mem_high hp⟩, closedSeamMap_low negative b ⟨q, hq⟩] at h
    exact (lowMap_eq_highMap_imp negative b _ _ h.symm).symm
  · rw [closedSeamMap_high negative b ⟨p, not_low_mem_high hp⟩,
      closedSeamMap_high negative b ⟨q, not_low_mem_high hq⟩] at h
    exact congrArg Subtype.val (injective_highMap negative b h)

end Basic

section Laws

/-- The low tube point is on the original local boundary iff its normal coordinate is on the rim. -/
theorem lowTube_mem_localBoundary_iff (negative b : Bool) (p : lowPiece) :
    GlobalPlumbingSeam.tubeMap negative b (lowTube p) ∈ GlobalPlumbingBoundaryDefs.localBoundary negative ↔
      ‖(p.1 : Ambient).2‖ = normalRadius := by
  have hw := normal_le p.1
  have hz := base_gt_normal p.1
  change ¬ (_ < normalRadius ∨ _ < normalRadius) ↔ _
  rw [GlobalPlumbingSeam.tubeMap_realization]
  cases b
  · change ¬ (‖(p.1 : Ambient).1‖ < normalRadius ∨ ‖(p.1 : Ambient).2‖ < normalRadius) ↔ _
    constructor
    · intro h
      exact le_antisymm hw (not_lt.mp fun h' => h (Or.inr h'))
    · rintro h (h1 | h2) <;> linarith
  · simp only [↓reduceIte, KinkyPlumbing.signedSwap_apply, KinkyPlumbing.norm_planeTwist]
    change ¬ (‖(p.1 : Ambient).2‖ < normalRadius ∨ ‖(p.1 : Ambient).1‖ < normalRadius) ↔ _
    constructor
    · intro h
      exact le_antisymm hw (not_lt.mp fun h' => h (Or.inl h'))
    · rintro h (h1 | h2) <;> linarith

theorem highBase_norm_lt (b : Bool) (p : highPiece) :
    ‖GlobalSelfPlumbing.center b + (p.1 : Ambient).1‖ ≤ 1 + portRadius + GlobalPlumbingSeam.width := by
  have h := norm_add_le (GlobalSelfPlumbing.center b) (p.1 : Ambient).1
  rw [norm_center] at h
  have hu := p.1.2.2.1
  linarith

theorem closedSeamMap_mem_boundary_iff (negative b : Bool) (p : ClosedSource) :
    closedSeamMap negative b p ∈ GlobalPlumbingBoundaryDefs.boundarySet negative ↔
      ‖(p : Ambient).2‖ = normalRadius := by
  by_cases hp : p ∈ lowPiece
  · rw [closedSeamMap_low negative b ⟨p, hp⟩, lowMap, GlobalPlumbingBoundaryDefs.localInclusion_mem_iff]
    exact lowTube_mem_localBoundary_iff negative b ⟨p, hp⟩
  · rw [closedSeamMap_high negative b ⟨p, not_low_mem_high hp⟩, highMap,
      GlobalPlumbingBoundaryDefs.outsideInclusion_mem_iff]
    have hbase := highBase_norm_lt b ⟨p, not_low_mem_high hp⟩
    have hw := normal_le p
    change ¬ (‖GlobalSelfPlumbing.center b + (p : Ambient).1‖ < 3 ∧ ‖(p : Ambient).2‖ < normalRadius) ↔ _
    norm_num [portRadius, GlobalPlumbingSeam.width] at hbase
    constructor
    · intro h
      exact le_antisymm hw (not_lt.mp fun h' => h ⟨by linarith, h'⟩)
    · rintro h ⟨_, h2⟩
      linarith

/-- The original port point `(z,w)`, with `‖z‖ = R` and the WHOLE closed normal disk, is a source point. -/
def portPoint (p : Torus) : ClosedSource :=
  ⟨((p.1 : Plane), (p.2 : Plane)), by
    have hz := mem_sphere_zero_iff_norm.mp p.1.2
    refine ⟨?_, ?_, mem_closedBall_zero_iff.mp p.2.2⟩
    · change portRadius - GlobalPlumbingSeam.width < ‖(p.1 : Plane)‖
      rw [hz]; norm_num [portRadius, GlobalPlumbingSeam.width]
    · change ‖(p.1 : Plane)‖ < portRadius + GlobalPlumbingSeam.width
      rw [hz]; norm_num [portRadius, GlobalPlumbingSeam.width]⟩

theorem portPoint_low (p : Torus) : portPoint p ∈ lowPiece := (mem_sphere_zero_iff_norm.mp p.1.2).le

theorem closedSeamMap_port (negative b : Bool) (p : Torus) :
    closedSeamMap negative b (portPoint p) = localInclusion negative (localPorts negative (b, p)) := by
  rw [closedSeamMap_low negative b ⟨portPoint p, portPoint_low p⟩]
  cases b <;> rfl

theorem closedSeamMap_port_outside (negative b : Bool) (p : Torus) :
    closedSeamMap negative b (portPoint p) = outsideInclusion negative (outsidePort b p) := by
  rw [closedSeamMap_port]
  exact innerPort_coherence negative (b, p)

theorem strict_mem (s : GlobalPlumbingSeam.Source) : (s : Ambient) ∈ closedSource :=
  ⟨s.2.1, s.2.2.1, s.2.2.2.le⟩

theorem closedSeamMap_strict (negative b : Bool) (s : GlobalPlumbingSeam.Source) :
    closedSeamMap negative b ⟨s, strict_mem s⟩ = GlobalPlumbingSeam.seamMap negative b s := by
  by_cases hp : ‖(s : Ambient).1‖ ≤ portRadius
  · rw [closedSeamMap_low negative b ⟨⟨s, strict_mem s⟩, hp⟩, GlobalPlumbingSeam.seamMap_low negative b ⟨s, hp⟩]
    rfl
  · have hh : portRadius ≤ ‖(s : Ambient).1‖ := (lt_of_not_ge hp).le
    rw [closedSeamMap_high negative b ⟨⟨s, strict_mem s⟩, hh⟩, GlobalPlumbingSeam.seamMap_high negative b ⟨s, hh⟩]
    rfl

theorem boundary_mem (s : GlobalPlumbingBoundarySeam.Source) : (s : Ambient) ∈ closedSource :=
  ⟨s.2.1, s.2.2.1, s.2.2.2.le⟩

theorem closedSeamMap_boundary (negative b : Bool) (s : GlobalPlumbingBoundarySeam.Source) :
    closedSeamMap negative b ⟨s, boundary_mem s⟩ = GlobalPlumbingBoundarySeam.seamMap negative b s := by
  by_cases hp : ‖(s : Ambient).1‖ ≤ portRadius
  · rw [closedSeamMap_low negative b ⟨⟨s, boundary_mem s⟩, hp⟩,
      GlobalPlumbingBoundarySeam.seamMap_low negative b ⟨s, hp⟩]
    rfl
  · have hh : portRadius ≤ ‖(s : Ambient).1‖ := (lt_of_not_ge hp).le
    rw [closedSeamMap_high negative b ⟨⟨s, boundary_mem s⟩, hh⟩,
      GlobalPlumbingBoundarySeam.seamMap_high negative b ⟨s, hh⟩]
    rfl

end Laws

section Open
open PlumbingOrientationTransitions (localChange localChange_involutive)

/-- The open base band; `closedSource` is this band ∩ the closed normal disk. -/
def band : Set Ambient :=
  {p | portRadius - GlobalPlumbingSeam.width < ‖p.1‖ ∧ ‖p.1‖ < portRadius + GlobalPlumbingSeam.width}

theorem isOpen_band : IsOpen band :=
  (isOpen_lt continuous_const continuous_fst.norm).inter (isOpen_lt continuous_fst.norm continuous_const)

theorem closedSource_eq : closedSource = band ∩ {p | ‖p.2‖ ≤ normalRadius} := by
  ext p
  exact ⟨fun h => ⟨⟨h.1, h.2.1⟩, h.2.2⟩, fun h => ⟨h.1.1, h.1.2, h.2⟩⟩

/-- The source is genuinely NOT ambient-open: its normal rim is included. -/
theorem not_isOpen_closedSource : ¬ IsOpen closedSource := by
  intro h
  have hx : (((portRadius : ℝ) : ℂ), ((normalRadius : ℝ) : ℂ)) ∈ closedSource := by
    refine ⟨?_, ?_, ?_⟩ <;>
      simp only [Complex.norm_real, Real.norm_eq_abs] <;> norm_num [portRadius, normalRadius, GlobalPlumbingSeam.width]
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp h _ hx
  have hy : (((portRadius : ℝ) : ℂ), ((normalRadius + ε / 2 : ℝ) : ℂ)) ∈ ball
      (((portRadius : ℝ) : ℂ), ((normalRadius : ℝ) : ℂ)) ε := by
    rw [mem_ball, Prod.dist_eq, dist_self, Complex.dist_eq, ← Complex.ofReal_sub, Complex.norm_real,
      Real.norm_eq_abs]
    rw [show normalRadius + ε / 2 - normalRadius = ε / 2 by ring, abs_of_pos (by linarith)]
    simp only [max_lt_iff]
    exact ⟨hε, by linarith⟩
  have hn := (hball hy).2.2
  change ‖((normalRadius + ε / 2 : ℝ) : ℂ)‖ ≤ normalRadius at hn
  rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by norm_num [normalRadius]; linarith)] at hn
  linarith

/-- Local coordinates on the side `b`: the canonical switch of the closed realization. -/
def localCoords (negative b : Bool) (q : LocalPatch negative) : Ambient :=
  localChange negative b (KinkyPlumbing.closedRealization negative (by norm_num : normalRadius ≤ portRadius) q)

def outsideCoords (b : Bool) (q : Outside) : Ambient :=
  ((q.1 : Plane) - GlobalSelfPlumbing.center b, (q.2 : Plane))

theorem continuous_localCoords (negative b : Bool) : Continuous (localCoords negative b) :=
  (localChange negative b).continuous.comp
    (continuous_subtype_val.comp (KinkyPlumbing.closedPlumbingHomeomorph negative (by norm_num)).continuous)

theorem continuous_outsideCoords (b : Bool) : Continuous (outsideCoords b) :=
  ((continuous_subtype_val.comp continuous_fst).sub continuous_const).prodMk
    (continuous_subtype_val.comp continuous_snd)

theorem injective_localCoords (negative b : Bool) : Injective (localCoords negative b) :=
  (localChange negative b).injective.comp
    (Subtype.val_injective.comp (KinkyPlumbing.closedPlumbingHomeomorph negative (by norm_num)).injective)

theorem localCoords_tubeMap (negative b : Bool) (p : GlobalPlumbingSeam.Tube) :
    localCoords negative b (GlobalPlumbingSeam.tubeMap negative b p) = (p : Ambient) := by
  unfold localCoords
  rw [GlobalPlumbingSeam.tubeMap_realization]
  cases b
  · rfl
  · exact localChange_involutive negative true _

theorem localCoords_same_port (negative b : Bool) (p : Torus) :
    localCoords negative b (localPorts negative (b, p)) = ((p.1 : Plane), (p.2 : Plane)) := by
  unfold localCoords
  rw [GlobalPlumbingSeam.localPorts_realization]
  cases b
  · rfl
  · exact localChange_involutive negative true _

theorem outsideCoords_same_port (b : Bool) (p : Torus) :
    outsideCoords b (outsidePorts (b, p)) = ((p.1 : Plane), (p.2 : Plane)) := by
  simp [outsideCoords, outsidePorts, outsidePort]

theorem outsideCoords_highOutside (b : Bool) (p : highPiece) :
    outsideCoords b (highOutside b p) = (p.1 : Ambient) := by
  simp [outsideCoords, highOutside]

/-- The closed local patch is the cross set: one coordinate `≤ R`, the other `≤ r`. -/
theorem realization_cross (negative : Bool) (q : LocalPatch negative) :
    (‖(KinkyPlumbing.closedRealization negative (by norm_num : normalRadius ≤ portRadius) q).1‖ ≤ portRadius ∧
      ‖(KinkyPlumbing.closedRealization negative (by norm_num : normalRadius ≤ portRadius) q).2‖ ≤ normalRadius) ∨
    (‖(KinkyPlumbing.closedRealization negative (by norm_num : normalRadius ≤ portRadius) q).1‖ ≤ normalRadius ∧
      ‖(KinkyPlumbing.closedRealization negative (by norm_num : normalRadius ≤ portRadius) q).2‖ ≤ portRadius) :=
  (KinkyPlumbing.closedPlumbingHomeomorph negative (by norm_num : normalRadius ≤ portRadius) q).2

theorem localCoords_first_le (negative b : Bool) (q : LocalPatch negative) :
    ‖(localCoords negative b q).1‖ ≤ portRadius := by
  have h := realization_cross negative q
  have hR : normalRadius ≤ portRadius := by norm_num
  cases b
  · exact h.elim And.left (fun h => h.1.trans hR)
  · change ‖(KinkyPlumbing.signedSwap negative _).1‖ ≤ portRadius
    rw [KinkyPlumbing.signedSwap_apply, KinkyPlumbing.norm_planeTwist]
    exact h.elim (fun h => h.2.trans hR) And.right

/-- **The key new fact.** Near the seam (base `> R − 1/32 > r`) a local point automatically has the other
coordinate `≤ r`: the cross-set dichotomy leaves no other option. -/
theorem localCoords_second_le (negative b : Bool) (q : LocalPatch negative)
    (h : portRadius - GlobalPlumbingSeam.width < ‖(localCoords negative b q).1‖) :
    ‖(localCoords negative b q).2‖ ≤ normalRadius := by
  have hc := realization_cross negative q
  have hgt : normalRadius < portRadius - GlobalPlumbingSeam.width := by
    norm_num [normalRadius, portRadius, GlobalPlumbingSeam.width]
  cases b
  · have hx : localCoords negative false q =
        KinkyPlumbing.closedRealization negative (by norm_num : normalRadius ≤ portRadius) q := rfl
    rw [hx] at h ⊢
    exact hc.elim And.right (fun hh => absurd hh.1 (not_le.mpr (hgt.trans h)))
  · have hx : localCoords negative true q = KinkyPlumbing.signedSwap negative
        (KinkyPlumbing.closedRealization negative (by norm_num : normalRadius ≤ portRadius) q) := rfl
    simp only [hx, KinkyPlumbing.signedSwap_apply, KinkyPlumbing.norm_planeTwist] at h ⊢
    exact hc.elim (fun hh => absurd hh.2 (not_le.mpr (hgt.trans h))) And.left

theorem outsideCoords_first_ge (b : Bool) (q : Outside) : portRadius ≤ ‖(outsideCoords b q).1‖ := by
  by_contra h
  have hlt : ‖(q.1 : Plane) - GlobalSelfPlumbing.center b‖ < portRadius := lt_of_not_ge h
  have hnot := q.1.2.2
  apply hnot
  cases b
  · exact Or.inl (by simpa [GlobalSelfPlumbing.center, mem_ball, dist_eq_norm] using hlt)
  · exact Or.inr (by simpa [GlobalSelfPlumbing.center, mem_ball, dist_eq_norm] using hlt)

theorem localCoords_port_index (negative b : Bool) (a : Ports)
    (h : localCoords negative b (localPorts negative a) ∈ closedSource) : a.1 = b := by
  have hgt := base_gt_normal ⟨_, h⟩
  rcases a with ⟨c, z, w⟩
  have hw : ‖(w : Plane)‖ ≤ normalRadius := mem_closedBall_zero_iff.mp w.2
  cases b <;> cases c
  · rfl
  · have he : ‖(localCoords negative false (localPorts negative (true, z, w))).1‖ = ‖(w : Plane)‖ := by
      simp [localCoords, localChange, KinkyPlumbing.signedSwap_apply, KinkyPlumbing.norm_planeTwist]
    exact (not_le_of_gt hgt (he.le.trans hw)).elim
  · have he : ‖(localCoords negative true (localPorts negative (false, z, w))).1‖ = ‖(w : Plane)‖ := by
      simp [localCoords, localChange, KinkyPlumbing.signedSwap_apply, KinkyPlumbing.norm_planeTwist]
    exact (not_le_of_gt hgt (he.le.trans hw)).elim
  · rfl

theorem outsideCoords_port_index (b : Bool) (a : Ports)
    (h : outsideCoords b (outsidePorts a) ∈ closedSource) : a.1 = b := by
  by_contra hne
  have ht := dist_triangle (GlobalSelfPlumbing.center b)
    (GlobalSelfPlumbing.center a.1 + (a.2.1 : Plane)) (GlobalSelfPlumbing.center a.1)
  rw [dist_center_of_ne (Ne.symm hne)] at ht
  have he : dist (GlobalSelfPlumbing.center a.1 + (a.2.1 : Plane)) (GlobalSelfPlumbing.center a.1) = portRadius := by
    simp [dist_eq_norm, mem_sphere_zero_iff_norm.mp a.2.1.2]
  rw [he, dist_comm (GlobalSelfPlumbing.center b), dist_eq_norm] at ht
  have hu : ‖GlobalSelfPlumbing.center a.1 + (a.2.1 : Plane) - GlobalSelfPlumbing.center b‖ <
      portRadius + GlobalPlumbingSeam.width := h.2.1
  norm_num [portRadius, GlobalPlumbingSeam.width] at ht hu
  linarith

theorem port_coords_agree (negative b : Bool) (a : Ports) (ha : a.1 = b) :
    localCoords negative b (localPorts negative a) = outsideCoords b (outsidePorts a) := by
  rcases a with ⟨c, p⟩
  change c = b at ha
  subst c
  rw [localCoords_same_port, outsideCoords_same_port]

theorem local_reconstruction (negative b : Bool) (q : LocalPatch negative)
    (hq : localCoords negative b q ∈ closedSource) :
    closedSeamMap negative b ⟨localCoords negative b q, hq⟩ = localInclusion negative q := by
  let p : lowPiece := ⟨⟨localCoords negative b q, hq⟩, localCoords_first_le negative b q⟩
  have he : GlobalPlumbingSeam.tubeMap negative b (lowTube p) = q := by
    apply injective_localCoords negative b
    rw [localCoords_tubeMap]
    rfl
  rw [closedSeamMap_low negative b p]
  change localInclusion negative (GlobalPlumbingSeam.tubeMap negative b (lowTube p)) = _
  rw [he]

theorem outside_reconstruction (negative b : Bool) (q : Outside)
    (hq : outsideCoords b q ∈ closedSource) :
    closedSeamMap negative b ⟨outsideCoords b q, hq⟩ = outsideInclusion negative q := by
  let p : highPiece := ⟨⟨outsideCoords b q, hq⟩, outsideCoords_first_ge b q⟩
  have he : highOutside b p = q := by
    apply Prod.ext
    · apply Subtype.ext
      simp [highOutside, p, outsideCoords]
    · rfl
  rw [closedSeamMap_high negative b p]
  change outsideInclusion negative (highOutside b p) = _
  rw [he]

theorem local_coordinate_recovery (negative b : Bool) (q : LocalPatch negative) (p : ClosedSource)
    (h : localInclusion negative q = closedSeamMap negative b p) : localCoords negative b q = (p : Ambient) := by
  by_cases hp : p ∈ lowPiece
  · rw [closedSeamMap_low negative b ⟨p, hp⟩] at h
    have he := (isClosedEmbedding_localInclusion negative).injective h
    change q = GlobalPlumbingSeam.tubeMap negative b (lowTube ⟨p, hp⟩) at he
    rw [he, localCoords_tubeMap]
    rfl
  · rw [closedSeamMap_high negative b ⟨p, not_low_mem_high hp⟩] at h
    obtain ⟨a, ha, ho⟩ := (adjunction_cell_eq_lower_iff (localPorts negative) outsidePorts injective_outsidePorts
      q (highOutside b ⟨p, not_low_mem_high hp⟩)).mp h
    have he : outsideCoords b (outsidePorts a) = (p : Ambient) := by
      rw [ho, outsideCoords_highOutside]
    have hab := outsideCoords_port_index b a (by rw [he]; exact p.2)
    rw [← ha, port_coords_agree negative b a hab, he]

theorem outside_coordinate_recovery (negative b : Bool) (q : Outside) (p : ClosedSource)
    (h : outsideInclusion negative q = closedSeamMap negative b p) : outsideCoords b q = (p : Ambient) := by
  by_cases hp : p ∈ lowPiece
  · rw [closedSeamMap_low negative b ⟨p, hp⟩] at h
    obtain ⟨a, ha, ho⟩ := (adjunction_cell_eq_lower_iff (localPorts negative) outsidePorts injective_outsidePorts
      (GlobalPlumbingSeam.tubeMap negative b (lowTube ⟨p, hp⟩)) q).mp h.symm
    have he : localCoords negative b (localPorts negative a) = (p : Ambient) := by
      rw [ha, localCoords_tubeMap]
      rfl
    have hab := localCoords_port_index negative b a (by rw [he]; exact p.2)
    rw [← ho, ← port_coords_agree negative b a hab, he]
  · rw [closedSeamMap_high negative b ⟨p, not_low_mem_high hp⟩] at h
    have he := (isClosedEmbedding_outsideInclusion negative).injective h
    change q = highOutside b ⟨p, not_low_mem_high hp⟩ at he
    rw [he, outsideCoords_highOutside]

theorem preimage_local (negative b : Bool) (V : Set ClosedSource) :
    localInclusion negative ⁻¹' (closedSeamMap negative b '' V) = localCoords negative b ⁻¹' (Subtype.val '' V) := by
  ext q
  constructor
  · rintro ⟨p, hp, he⟩
    exact ⟨p, hp, (local_coordinate_recovery negative b q p he.symm).symm⟩
  · rintro ⟨p, hp, he⟩
    have hq : localCoords negative b q ∈ closedSource := he ▸ p.2
    have hre := local_reconstruction negative b q hq
    have hpq : (⟨localCoords negative b q, hq⟩ : ClosedSource) = p := Subtype.ext he.symm
    rw [hpq] at hre
    exact ⟨p, hp, hre⟩

theorem preimage_outside (negative b : Bool) (V : Set ClosedSource) :
    outsideInclusion negative ⁻¹' (closedSeamMap negative b '' V) = outsideCoords b ⁻¹' (Subtype.val '' V) := by
  ext q
  constructor
  · rintro ⟨p, hp, he⟩
    exact ⟨p, hp, (outside_coordinate_recovery negative b q p he.symm).symm⟩
  · rintro ⟨p, hp, he⟩
    have hq : outsideCoords b q ∈ closedSource := he ▸ p.2
    have hre := outside_reconstruction negative b q hq
    have hpq : (⟨outsideCoords b q, hq⟩ : ClosedSource) = p := Subtype.ext he.symm
    rw [hpq] at hre
    exact ⟨p, hp, hre⟩

/-- **Relative openness.** A source-open set is `closedSource ∩ W` with `W` ambient-open. On both preimages the
normal condition `‖·‖ ≤ r` is automatic, so it may be replaced by the OPEN band. -/
theorem isOpenMap_closedSeamMap (negative b : Bool) : IsOpenMap (closedSeamMap negative b) := by
  intro V hV
  obtain ⟨W, hW, hWV⟩ := isOpen_induced_iff.mp hV
  have himg : (Subtype.val '' V : Set Ambient) = closedSource ∩ W := by
    rw [← hWV, Subtype.image_preimage_coe]
  apply (isQuotientMap_adjunctionMk (localPorts negative) outsidePorts).isCoinducing.isOpen_preimage.mp
  apply isOpen_sum_iff.mpr
  change IsOpen (localInclusion negative ⁻¹' (closedSeamMap negative b '' V)) ∧
    IsOpen (outsideInclusion negative ⁻¹' (closedSeamMap negative b '' V))
  rw [preimage_local, preimage_outside, himg]
  constructor
  · have he : localCoords negative b ⁻¹' (closedSource ∩ W) = localCoords negative b ⁻¹' (band ∩ W) := by
      ext q
      constructor
      · rintro ⟨hs, hw⟩
        exact ⟨⟨hs.1, hs.2.1⟩, hw⟩
      · rintro ⟨hs, hw⟩
        exact ⟨⟨hs.1, hs.2, localCoords_second_le negative b q hs.1⟩, hw⟩
    rw [he]
    exact (isOpen_band.inter hW).preimage (continuous_localCoords negative b)
  · have he : outsideCoords b ⁻¹' (closedSource ∩ W) = outsideCoords b ⁻¹' (band ∩ W) := by
      ext q
      constructor
      · rintro ⟨hs, hw⟩
        exact ⟨⟨hs.1, hs.2.1⟩, hw⟩
      · rintro ⟨hs, hw⟩
        exact ⟨⟨hs.1, hs.2, mem_closedBall_zero_iff.mp q.2.2⟩, hw⟩
    rw [he]
    exact (isOpen_band.inter hW).preimage (continuous_outsideCoords b)

theorem isOpenEmbedding_closedSeamMap (negative b : Bool) : IsOpenEmbedding (closedSeamMap negative b) :=
  IsOpenEmbedding.of_continuous_injective_isOpenMap (continuous_closedSeamMap negative b)
    (injective_closedSeamMap negative b) (isOpenMap_closedSeamMap negative b)

end Open

section Finite
variable {n : ℕ} (sign : Fin n → Bool) (a : FiniteKinkPorts.Label n)

theorem closed_mem_common (p : ClosedSource) :
    (⟨a.1, closedSeamMap (sign a.1) a.2 p⟩ : Σ k, Space (sign k)) ∈ range (FiniteKinkGeneratorTubes.oldMap sign) := by
  by_cases hp : p ∈ lowPiece
  · rw [closedSeamMap_low (sign a.1) a.2 ⟨p, hp⟩]
    exact FiniteKinkGeneratorTubes.local_mem_oldMap sign a.1 _
  · rw [closedSeamMap_high (sign a.1) a.2 ⟨p, not_low_mem_high hp⟩]
    exact FiniteKinkGeneratorTubes.outside_mem_oldMap sign a.1 _ (highBase_mem_corridor a.2 _)

/-- The lift into the SAME `FiniteKinkGeneratorTubes` common quotient. -/
def closedLift (p : ClosedSource) : FiniteKinkGeneratorTubes.CommonSpace sign :=
  (FiniteOrientationTransitions.commonRangeHomeomorph sign).symm ⟨_, closed_mem_common sign a p⟩

theorem oldMap_closedLift (p : ClosedSource) :
    FiniteKinkGeneratorTubes.oldMap sign (closedLift sign a p) = ⟨a.1, closedSeamMap (sign a.1) a.2 p⟩ :=
  congrArg Subtype.val ((FiniteOrientationTransitions.commonRangeHomeomorph sign).apply_symm_apply _)

theorem isOpenEmbedding_closedLift : IsOpenEmbedding (closedLift sign a) := by
  apply IsOpenEmbedding.of_comp _ (FiniteKinkGeneratorTubes.isOpenEmbedding_oldMap sign)
  have he : FiniteKinkGeneratorTubes.oldMap sign ∘ closedLift sign a =
      fun p => (⟨a.1, closedSeamMap (sign a.1) a.2 p⟩ : Σ k, Space (sign k)) :=
    funext (oldMap_closedLift sign a)
  rw [he]
  exact IsOpenEmbedding.sigmaMk.comp (isOpenEmbedding_closedSeamMap (sign a.1) a.2)

theorem closedLift_low (p : lowPiece) :
    closedLift sign a p.1 = adjunctionCell _ FiniteKinkGeneratorTubes.commonPort
      ⟨a.1, GlobalPlumbingSeam.tubeMap (sign a.1) a.2 (lowTube p)⟩ := by
  apply (FiniteKinkGeneratorTubes.isOpenEmbedding_oldMap sign).injective
  rw [oldMap_closedLift, FiniteKinkGeneratorTubes.oldMap_local, closedSeamMap_low]
  rfl

theorem closedLift_high (p : highPiece) :
    closedLift sign a p.1 = adjunctionLower (i := FiniteKinkPlumbing.localPorts sign)
      FiniteKinkGeneratorTubes.commonPort ⟨a.1, highCorridor a.2 p⟩ := by
  apply (FiniteKinkGeneratorTubes.isOpenEmbedding_oldMap sign).injective
  rw [oldMap_closedLift, FiniteKinkGeneratorTubes.oldMap_outside, closedSeamMap_high]
  rfl

theorem finite_low (p : lowPiece) :
    finiteClosedSeamMap sign a p.1 =
      FiniteKinkPlumbing.localInclusion sign a.1 (GlobalPlumbingSeam.tubeMap (sign a.1) a.2 (lowTube p)) := by
  rw [finiteClosedSeamMap, dite_eq_left p.2]

theorem finite_eq_actual (p : ClosedSource) :
    finiteClosedSeamMap sign a p = FiniteKinkGeneratorTubes.actualMap sign (closedLift sign a p) := by
  by_cases hp : p ∈ lowPiece
  · rw [finite_low sign a ⟨p, hp⟩, closedLift_low sign a ⟨p, hp⟩, FiniteKinkGeneratorTubes.actualMap_local]
  · rw [finiteClosedSeamMap, dite_eq_right hp, closedLift_high sign a ⟨p, not_low_mem_high hp⟩,
      FiniteKinkGeneratorTubes.actualMap_outside]

theorem finite_high (p : highPiece) :
    finiteClosedSeamMap sign a p.1 = FiniteKinkPlumbing.outsideInclusion sign
      (FiniteKinkGeneratorTubes.translatedOutside a.1 (highCorridor a.2 p)) := by
  rw [finite_eq_actual, closedLift_high, FiniteKinkGeneratorTubes.actualMap_outside]

theorem isOpenEmbedding_finiteClosedSeamMap : IsOpenEmbedding (finiteClosedSeamMap sign a) := by
  have he : finiteClosedSeamMap sign a = FiniteKinkGeneratorTubes.actualMap sign ∘ closedLift sign a :=
    funext (finite_eq_actual sign a)
  rw [he]
  exact (FiniteKinkGeneratorTubes.isOpenEmbedding_actualMap sign).comp (isOpenEmbedding_closedLift sign a)

theorem finite_high_coordinates (p : highPiece) :
    ((FiniteKinkGeneratorTubes.translatedOutside a.1 (highCorridor a.2 p)).1 : Plane) =
        FiniteKinkPorts.center a + (p.1 : Ambient).1 ∧
      ((FiniteKinkGeneratorTubes.translatedOutside a.1 (highCorridor a.2 p)).2 : Plane) = (p.1 : Ambient).2 :=
  ⟨FiniteKinkGeneratorTubes.translation_hole a.1 a.2 _, rfl⟩

theorem finite_mem_boundary_iff (p : ClosedSource) :
    finiteClosedSeamMap sign a p ∈ FiniteKinkBoundary.boundarySet sign ↔ ‖(p : Ambient).2‖ = normalRadius := by
  by_cases hp : p ∈ lowPiece
  · rw [finite_low sign a ⟨p, hp⟩, FiniteKinkBoundary.localInclusion_mem_iff]
    exact lowTube_mem_localBoundary_iff (sign a.1) a.2 ⟨p, hp⟩
  · have hh := not_low_mem_high hp
    rw [finite_high sign a ⟨p, hh⟩, FiniteKinkBoundary.outsideInclusion_mem_iff]
    obtain ⟨h1, h2⟩ := finite_high_coordinates a ⟨p, hh⟩
    have hw := normal_le p
    have hc := FiniteKinkPorts.norm_center_le a
    have hu := p.2.2.1
    have hbase : ‖FiniteKinkPorts.center a + (p : Ambient).1‖ < FiniteKinkPorts.outerRadius n := by
      have := norm_add_le (FiniteKinkPorts.center a) (p : Ambient).1
      norm_num [FiniteKinkPorts.outerRadius, portRadius, GlobalPlumbingSeam.width] at hu ⊢
      linarith
    change ¬ (‖((FiniteKinkGeneratorTubes.translatedOutside a.1 (highCorridor a.2 ⟨p, hh⟩)).1 : Plane)‖ <
        FiniteKinkPorts.outerRadius n ∧
      ‖((FiniteKinkGeneratorTubes.translatedOutside a.1 (highCorridor a.2 ⟨p, hh⟩)).2 : Plane)‖ < normalRadius) ↔ _
    rw [h1, h2]
    constructor
    · intro h
      exact le_antisymm hw (not_lt.mp fun h' => h ⟨hbase, h'⟩)
    · rintro h ⟨_, h'⟩
      linarith

theorem finite_port (p : Torus) :
    finiteClosedSeamMap sign a (portPoint p) =
        FiniteKinkPlumbing.localInclusion sign a.1 (localPorts (sign a.1) (a.2, p)) ∧
      finiteClosedSeamMap sign a (portPoint p) =
        FiniteKinkPlumbing.outsideInclusion sign (FiniteKinkPorts.outsidePort ⟨a, p⟩) := by
  have hl : finiteClosedSeamMap sign a (portPoint p) =
      FiniteKinkPlumbing.localInclusion sign a.1 (localPorts (sign a.1) (a.2, p)) := by
    rw [finite_low sign a ⟨portPoint p, portPoint_low p⟩]
    rcases a with ⟨k, c⟩
    cases c <;> rfl
  refine ⟨hl, hl.trans ?_⟩
  exact adjunction_coherence (FiniteKinkPlumbing.localPorts sign) FiniteKinkPorts.outsidePort ⟨a, p⟩

end Finite

/-- **The frozen target.** -/
theorem closedNormalSeamTarget_holds : closedNormalSeamTarget := by
  refine ⟨⟨isOpen_band, closedSource_eq, not_isOpen_closedSource⟩, fun negative b => ?_, fun n sign a => ?_⟩
  · refine ⟨continuous_closedSeamMap negative b, injective_closedSeamMap negative b,
      isOpenEmbedding_closedSeamMap negative b, fun p => ⟨closedSeamMap_low negative b p,
        GlobalPlumbingSeam.tubeMap_realization negative b _⟩,
      fun p => ⟨closedSeamMap_high negative b p, rfl, rfl⟩, closedSeamMap_mem_boundary_iff negative b,
      fun p => ⟨portPoint p, rfl, closedSeamMap_port negative b p, closedSeamMap_port_outside negative b p⟩,
      fun s => ⟨strict_mem s, closedSeamMap_strict negative b s⟩,
      fun s => ⟨boundary_mem s, closedSeamMap_boundary negative b s, closedSeamMap_boundary negative b s⟩⟩
  · refine ⟨⟨closedLift sign a, isOpenEmbedding_closedLift sign a, oldMap_closedLift sign a,
        finite_eq_actual sign a⟩, isOpenEmbedding_finiteClosedSeamMap sign a, finite_low sign a,
      fun p => ⟨finite_high sign a p, finite_high_coordinates a p⟩, finite_mem_boundary_iff sign a,
      fun p => ⟨portPoint p, rfl, finite_port sign a p⟩⟩

end Poincare4D.ActualClosedNormalSeamProof

#print axioms Poincare4D.ActualClosedNormalSeamProof.closedNormalSeamTarget_holds
