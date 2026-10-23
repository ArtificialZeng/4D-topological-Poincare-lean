import SeamCornerLocusTarget

/-!
# CL-ACTUAL-SEAM-CORNER-LOCUS: proof

For EVERY original `n`, `sign` and kink `k`, the ORIGINAL explicit attaching tube `ExplicitFiniteGeneratorTubes.tube
sign k`, on its FULL CLOSED normal disk, meets concave plumbing corner tori as follows.

- **Finite transfer** (`tube_mem_corner_iff`). The tube is `actualMap ∘ coordinateLift`, and both `actualMap` and
  `oldMap` are injective (`coordinateLift_spec`, `oldMap_local`, `actualMap_local`). A meeting with kink `j`'s corner
  therefore forces `j = k` (Σ-index), and is equivalent to the protected single-kink tube meeting its own corner. So
  every other corner is excluded.
- **Single-kink locus** (`family_corner_iff`). With `ExplicitProtectedTube.tube_apply`, the tube point is
  `periodicFamily (z, (Re w, Im w))`.
  - First half `z = t/2` (`periodicFamily_first_half`, every transverse `q`): the point is `localInclusion
    (localPoint t q)`, and `closedRealization (localPoint t q) = polarMap (localCoordinates …)`. The ambient norms are
    `firstRadius σ`/`secondRadius σ`, both equal to `normalRadius` iff `σ = 0` (`polar_corner_iff`).
  - Second half `z = (1+t)/2` (`periodicFamily_second_half`): the point is an outside point. It equals a local point
    only at a port (`adjunction_cell_eq_lower_iff`), and port points have a coordinate of norm `portRadius`
    (`port_not_corner`).
  - The port faces `z = 0` and `z = 1/2` are first-half points with `σ = ±gap`.

This is a corner LOCUS only: NOT piecewise smoothness, NOT framing, and no sign-specific counts. NOT claimed: 4.3,
CH, DET.
-/

noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualSeamCornerLocusProof
open Set Metric Topology unitInterval
open DifferentialGeometry.Topology GlobalSelfPlumbing

/-- First half of the periodic family, for EVERY transverse parameter. -/
theorem periodicFamily_first_half (negative : Bool) (t : I) (q : BoundaryPeriodicFamily.Transverse) :
    BoundaryPeriodicFamily.periodicFamily negative ((((t:ℝ)/2:ℝ):loopCircle),q) =
      BoundaryPeriodicFamily.localFamily negative (t,q) := by
  let s : I := ⟨(t:ℝ)/2,by constructor <;> linarith [t.2.1,t.2.2]⟩
  change BoundaryPeriodicFamily.periodicFamily negative (((s:ℝ):loopCircle),q)=_
  rw [BoundaryPeriodicFamily.periodicFamily_interval]
  simp only [ParametricCirclePasting.closedPath,Path.trans_apply]
  rw [dite_eq_left (by change (t:ℝ)/2≤1/2;linarith [t.2.2])]
  apply congrArg (fun a : I=>BoundaryPeriodicFamily.localFamily negative (a,q))
  apply Subtype.ext
  change 2*((t:ℝ)/2)=(t:ℝ)
  ring

/-- Second half, for EVERY transverse parameter. -/
theorem periodicFamily_second_half (negative : Bool) (t : I) (q : BoundaryPeriodicFamily.Transverse) :
    BoundaryPeriodicFamily.periodicFamily negative ((((1+(t:ℝ))/2:ℝ):loopCircle),q) =
      BoundaryPeriodicFamily.outsideFamily negative (unitInterval.symm t,q) := by
  let s : I := ⟨(1+(t:ℝ))/2,by constructor <;> linarith [t.2.1,t.2.2]⟩
  change BoundaryPeriodicFamily.periodicFamily negative (((s:ℝ):loopCircle),q)=_
  rw [BoundaryPeriodicFamily.periodicFamily_interval]
  simp only [ParametricCirclePasting.closedPath,Path.trans_apply]
  split_ifs with h
  · have ht : t=0 := Subtype.ext (by change (t:ℝ)=0;change (1+(t:ℝ))/2≤1/2 at h;linarith [t.2.1])
    subst t
    change BoundaryPeriodicFamily.localFamily negative (⟨2*((1+(0:ℝ))/2),_⟩,q)=_
    have he : (⟨2*((1+(0:ℝ))/2),by norm_num⟩:I)=1 := Subtype.ext (by norm_num)
    rw [he,BoundaryPeriodicFamily.faces_one,unitInterval.symm_zero]
  · apply congrArg (fun a : I=>BoundaryPeriodicFamily.outsideFamily negative (a,q))
    apply Subtype.ext
    change 1-(2*((1+(t:ℝ))/2)-1)=1-(t:ℝ)
    ring

/-- The local-half point in its plumbing patch, for every transverse parameter. -/
def localPoint (negative : Bool) (t : I) (q : BoundaryPeriodicFamily.Transverse) : LocalPatch negative :=
  GlobalPlumbingBoundaryLoop.localBoundaryPoint negative
    (BoundaryPeriodicLocal.physicalPoint
      (BoundaryPeriodicLocal.localCoordinates negative
        (BoundaryPeriodicLocal.longitudinal negative t,(q.1:ℝ),q.2))
      (BoundaryPeriodicLocal.sigma_mem_of_between negative _ _ _
        (BoundaryPeriodicLocal.longitudinal_mem negative t)
        (abs_lt.mpr (BoundaryPeriodicFamily.localTransverse q).1.2)))

theorem localPoint_formula (negative : Bool) (t : I) (q : BoundaryPeriodicFamily.Transverse) :
    localInclusion negative (localPoint negative t q) =
      (BoundaryPeriodicFamily.localFamily negative (t,q) : Space negative) := rfl

theorem localPoint_realization (negative : Bool) (t : I) (q : BoundaryPeriodicFamily.Transverse) :
    KinkyPlumbing.closedRealization negative (by norm_num : normalRadius ≤ portRadius) (localPoint negative t q) =
      BoundaryPeriodicLocal.polarMap (BoundaryPeriodicLocal.localCoordinates negative
        (BoundaryPeriodicLocal.longitudinal negative t,(q.1:ℝ),q.2)) :=
  congrArg Subtype.val ((KinkyPlumbing.closedPlumbingHomeomorph negative
    (by norm_num : normalRadius ≤ portRadius)).apply_symm_apply _)

/-- The single-kink concave corner set (both ambient radii equal `normalRadius`). -/
def cornerSet (negative : Bool) : Set (LocalPatch negative) :=
  {p | ‖(KinkyPlumbing.closedRealization negative (by norm_num : normalRadius ≤ portRadius) p).1‖ = normalRadius ∧
    ‖(KinkyPlumbing.closedRealization negative (by norm_num : normalRadius ≤ portRadius) p).2‖ = normalRadius}

theorem norm_radius_smul (c θ : ℝ) (hc : 0 ≤ c) : ‖c • (Circle.exp θ : Plane)‖ = c := by
  rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg hc,Circle.norm_coe,mul_one]

/-- The canonical boundary polar map is on the corner torus iff its transverse coordinate vanishes. -/
theorem polar_corner_iff (q : BoundaryPeriodicLocal.Coordinates) :
    (‖(BoundaryPeriodicLocal.polarMap q).1‖ = normalRadius ∧ ‖(BoundaryPeriodicLocal.polarMap q).2‖ = normalRadius) ↔
      q.1 = 0 := by
  have h1 : ‖(BoundaryPeriodicLocal.polarMap q).1‖ = LocalPlumbingBoundary.firstRadius normalRadius q.1 :=
    norm_radius_smul _ _ (by unfold LocalPlumbingBoundary.firstRadius; positivity)
  have h2 : ‖(BoundaryPeriodicLocal.polarMap q).2‖ = LocalPlumbingBoundary.secondRadius normalRadius q.1 :=
    norm_radius_smul _ _ (by unfold LocalPlumbingBoundary.secondRadius; positivity)
  rw [h1,h2]
  unfold LocalPlumbingBoundary.firstRadius LocalPlumbingBoundary.secondRadius
  constructor
  · rintro ⟨ha,hb⟩
    have ha' : max q.1 0 = 0 := by linarith
    have hb' : max (-q.1) 0 = 0 := by linarith
    have := le_of_max_le_left ha'.le
    have := le_of_max_le_left hb'.le
    linarith
  · intro h
    rw [h]
    norm_num

theorem localPoint_corner_iff (negative : Bool) (t : I) (q : BoundaryPeriodicFamily.Transverse) :
    localPoint negative t q ∈ cornerSet negative ↔
      (BoundaryPeriodicLocal.localCoordinates negative
        (BoundaryPeriodicLocal.longitudinal negative t,(q.1:ℝ),q.2)).1 = 0 := by
  change (‖(KinkyPlumbing.closedRealization negative _ (localPoint negative t q)).1‖ = normalRadius ∧
    ‖(KinkyPlumbing.closedRealization negative _ (localPoint negative t q)).2‖ = normalRadius) ↔ _
  rw [localPoint_realization]
  exact polar_corner_iff _

theorem planeTwist_norm (negative : Bool) (z : Plane) : ‖KinkyPlumbing.planeTwist negative z‖ = ‖z‖ := by
  cases negative <;> simp [KinkyPlumbing.planeTwist]

/-- A port point of a plumbing patch is never a corner point (one ambient radius is `portRadius`). -/
theorem port_not_corner (negative : Bool) (a : Ports) : localPorts negative a ∉ cornerSet negative := by
  rcases a with ⟨b,τ⟩
  rintro ⟨h1,h2⟩
  have hτ : ‖(τ.1 : Plane)‖ = portRadius := mem_sphere_zero_iff_norm.mp τ.1.2
  cases b
  · change ‖((τ.1 : Plane),(τ.2 : Plane)).1‖ = normalRadius at h1
    rw [show ((τ.1 : Plane),(τ.2 : Plane)).1 = (τ.1 : Plane) from rfl,hτ] at h1
    norm_num at h1
  · change ‖(KinkyPlumbing.signedSwap negative ((τ.1 : Plane),(τ.2 : Plane))).2‖ = normalRadius at h2
    rw [KinkyPlumbing.signedSwap_apply,planeTwist_norm,hτ] at h2
    norm_num at h2

/-- **Single-kink corner locus of the periodic family**, every circle and transverse parameter. -/
theorem family_corner_iff (negative : Bool) (z : loopCircle) (q : BoundaryPeriodicFamily.Transverse) :
    (BoundaryPeriodicFamily.periodicFamily negative (z,q) : Space negative) ∈ localInclusion negative '' cornerSet negative ↔
      ∃ t : I, z = ((((t:ℝ)/2 : ℝ)) : loopCircle) ∧
        (BoundaryPeriodicLocal.localCoordinates negative
          (BoundaryPeriodicLocal.longitudinal negative t,(q.1:ℝ),q.2)).1 = 0 := by
  constructor
  · rintro ⟨c,hc,he⟩
    obtain ⟨s,hs0⟩ := unitInterval_to_loopCircle_surjective z
    have hs1 : ((s:ℝ) : loopCircle) = z := hs0
    by_cases hs : (s:ℝ) ≤ 1/2
    · let t : I := ⟨2*(s:ℝ),by constructor <;> linarith [s.2.1]⟩
      have hz : z = ((((t:ℝ)/2 : ℝ)) : loopCircle) :=
        hs1.symm.trans (congrArg (fun a : ℝ => (a : loopCircle)) (by change (s:ℝ) = 2*(s:ℝ)/2; ring))
      rw [hz,periodicFamily_first_half,← localPoint_formula] at he
      have hc' := (isClosedEmbedding_localInclusion negative).injective he
      subst hc'
      exact ⟨t,hz,(localPoint_corner_iff negative t q).mp hc⟩
    · let t : I := ⟨2*(s:ℝ)-1,by constructor <;> linarith [s.2.2]⟩
      have hz : z = ((((1+(t:ℝ))/2 : ℝ)) : loopCircle) :=
        hs1.symm.trans (congrArg (fun a : ℝ => (a : loopCircle)) (by change (s:ℝ) = (1+(2*(s:ℝ)-1))/2; ring))
      rw [hz,periodicFamily_second_half] at he
      change adjunctionCell (localPorts negative) outsidePorts c =
        adjunctionLower (i := localPorts negative) outsidePorts
          (BoundaryPeriodicFamily.outsidePoint negative (unitInterval.symm t) q) at he
      obtain ⟨a,ha,_⟩ := (adjunction_cell_eq_lower_iff (localPorts negative) outsidePorts injective_outsidePorts
        c _).mp he
      exact absurd (ha ▸ hc) (port_not_corner negative a)
  · rintro ⟨t,rfl,hσ⟩
    rw [periodicFamily_first_half]
    exact ⟨localPoint negative t q,(localPoint_corner_iff negative t q).mpr hσ,localPoint_formula negative t q⟩

/-- **Finite transfer**: the finite tube meets kink `j`'s corner iff `j = k` and the protected single-kink tube meets
its own corner (through the injective `actualMap`/`oldMap`). -/
theorem tube_mem_corner_iff {n : ℕ} (sign : Fin n → Bool) (k j : Fin n)
    (p : ExplicitFiniteGeneratorTubes.SolidTorus sign k) :
    ExplicitFiniteGeneratorTubes.tube sign k p ∈ ActualSeamCornerLocusNext.cornerTorus sign j ↔
      j = k ∧ (ExplicitProtectedTube.tube (sign k) (p.1,ExplicitFiniteGeneratorTubes.diskInclusion sign k p.2) :
        Space (sign k)) ∈ localInclusion (sign k) '' cornerSet (sign k) := by
  constructor
  · rintro ⟨c,hc,he⟩
    have h1 : FiniteKinkGeneratorTubes.actualMap sign
        (adjunctionCell _ FiniteKinkGeneratorTubes.commonPort ⟨j,c⟩) =
        FiniteKinkGeneratorTubes.actualMap sign (ExplicitFiniteGeneratorTubes.coordinateLift sign k p) := he
    have h2 := (FiniteKinkGeneratorTubes.isOpenEmbedding_actualMap sign).injective h1
    have h3 := congrArg (FiniteKinkGeneratorTubes.oldMap sign) h2
    rw [FiniteKinkGeneratorTubes.oldMap_local,ExplicitFiniteGeneratorTubes.coordinateLift_spec] at h3
    obtain ⟨hj,h4⟩ := Sigma.mk.inj h3
    subst hj
    exact ⟨rfl,c,hc,eq_of_heq h4⟩
  · rintro ⟨rfl,c,hc,he⟩
    refine ⟨c,hc,?_⟩
    have h0 : adjunctionCell _ FiniteKinkGeneratorTubes.commonPort ⟨j,c⟩ =
        ExplicitFiniteGeneratorTubes.coordinateLift sign j p := by
      apply (FiniteKinkGeneratorTubes.isOpenEmbedding_oldMap sign).injective
      rw [FiniteKinkGeneratorTubes.oldMap_local,ExplicitFiniteGeneratorTubes.coordinateLift_spec]
      exact congrArg (Sigma.mk j) he
    rw [← FiniteKinkGeneratorTubes.actualMap_local sign j c,h0]
    rfl

/-- **The frozen target.** -/
theorem seamCornerLocusTarget_holds : ActualSeamCornerLocusNext.seamCornerLocusTarget := by
  intro n sign k
  refine ⟨fun j hj => ?_,?_⟩
  · rw [Set.disjoint_left]
    rintro _ ⟨p,rfl⟩ hp
    exact hj ((tube_mem_corner_iff sign k j p).mp hp).1
  · ext p
    change ExplicitFiniteGeneratorTubes.tube sign k p ∈ ActualSeamCornerLocusNext.cornerTorus sign k ↔ _
    rw [tube_mem_corner_iff,ExplicitProtectedTube.tube_apply]
    simp only [true_and]
    exact family_corner_iff (sign k) p.1 _

end Poincare4D.ActualSeamCornerLocusProof

#print axioms Poincare4D.ActualSeamCornerLocusProof.seamCornerLocusTarget_holds
