import Poincare4D.BoundaryPeriodicFamily

/-! The actual zero section of the full-face periodic family is an embedded
circle. Injectivity is proved from physical coordinates and the actual
adjunction relation, rather than assumed as tubular-neighborhood data. -/

noncomputable section

namespace Poincare4D.BoundaryPeriodicCore

open Set Metric Topology ContinuousMap unitInterval
open DifferentialGeometry.Topology
open GlobalSelfPlumbing GlobalPlumbingBoundaryDefs
open BoundaryPeriodicLocal

/-- The norm difference reads the actual longitudinal radial coordinate. -/
theorem polarMap_norm_difference (q : Coordinates) :
    ‖(polarMap q).1‖ - ‖(polarMap q).2‖ = q.1 := by
  have h₁ : 0 < LocalPlumbingBoundary.firstRadius normalRadius q.1 := by
    dsimp [LocalPlumbingBoundary.firstRadius]
    linarith [le_max_right q.1 0, show (0:ℝ) < normalRadius by norm_num [normalRadius]]
  have h₂ : 0 < LocalPlumbingBoundary.secondRadius normalRadius q.1 := by
    dsimp [LocalPlumbingBoundary.secondRadius]
    linarith [le_max_right (-q.1) 0, show (0:ℝ) < normalRadius by norm_num [normalRadius]]
  simp only [polarMap, norm_smul, Real.norm_eq_abs, abs_of_pos h₁, abs_of_pos h₂,
    Circle.norm_coe, mul_one]
  exact LocalPlumbingBoundary.radius_difference normalRadius q.1

/-- The first physical angle stays in a window strictly shorter than a turn. -/
theorem base_angle_mem (negative : Bool) (s : ℝ) :
    (baseHomeomorph negative (s,0)).2 ∈ Icc (Real.pi/2) (3*Real.pi/2) := by
  cases negative
  · change Real.pi/2+0/2 ∈ _
    constructor <;> linarith [Real.pi_pos]
  · change (negativeBaseMap (s,0)).2 ∈ _
    by_cases hl : s ≤ Real.pi/2
    · simp only [negativeBaseMap, zero_div, add_zero, mul_zero,
        BoundaryLocalFlowbox.graph_left hl]
      constructor <;> linarith [Real.pi_pos]
    · by_cases hr : s ≤ 3*Real.pi/2
      · simp only [negativeBaseMap, zero_div, add_zero, mul_zero,
          BoundaryLocalFlowbox.graph_middle (le_of_not_ge hl) hr]
        constructor <;> linarith
      · simp only [negativeBaseMap, zero_div, add_zero, mul_zero,
          BoundaryLocalFlowbox.graph_right (le_of_not_ge hr)]
        constructor <;> linarith [Real.pi_pos]

theorem zero_coordinates_sigma (negative : Bool) (s : ℝ) :
    (localCoordinates negative (s,0,0)).1 = (baseHomeomorph negative (s,0)).1 := rfl

theorem zero_coordinates_first_angle (negative : Bool) (s : ℝ) :
    (localCoordinates negative (s,0,0)).2.1 = (baseHomeomorph negative (s,0)).2 := by
  change (baseHomeomorph negative (s,0)).2 + _ * _ * 0 = _
  simp

/-- The physical zero curve has no repeated points. Both real base
coordinates are recovered from actual physical data. -/
theorem injective_zero_polar (negative : Bool) :
    Function.Injective (fun s : ℝ => polarMap (localCoordinates negative (s,0,0))) := by
  intro s t h
  have hσ := congrArg (fun p : Ambient => ‖p.1‖-‖p.2‖) h
  simp only [polarMap_norm_difference, zero_coordinates_sigma] at hσ
  have hfirst := congrArg Prod.fst h
  change LocalPlumbingBoundary.firstRadius normalRadius (localCoordinates negative (s,0,0)).1 •
      (Circle.exp (localCoordinates negative (s,0,0)).2.1 : Plane) =
    LocalPlumbingBoundary.firstRadius normalRadius (localCoordinates negative (t,0,0)).1 •
      (Circle.exp (localCoordinates negative (t,0,0)).2.1 : Plane) at hfirst
  rw [zero_coordinates_sigma, zero_coordinates_sigma, zero_coordinates_first_angle,
    zero_coordinates_first_angle, hσ] at hfirst
  have ha : LocalPlumbingBoundary.firstRadius normalRadius (baseHomeomorph negative (t,0)).1 ≠ 0 := by
    dsimp [LocalPlumbingBoundary.firstRadius]
    linarith [le_max_right (baseHomeomorph negative (t,0)).1 0,
      show (0:ℝ) < normalRadius by norm_num [normalRadius]]
  have hphase : Circle.exp (baseHomeomorph negative (s,0)).2 =
      Circle.exp (baseHomeomorph negative (t,0)).2 := by
    apply Circle.coe_injective
    exact (smul_right_injective Plane ha) hfirst
  have hθ := Circle.exp_injOn_Icc (a := Real.pi/2) (b := 3*Real.pi/2)
    (by linarith [Real.pi_pos]) (base_angle_mem negative s) (base_angle_mem negative t) hphase
  exact congrArg Prod.fst ((baseHomeomorph negative).injective (Prod.ext hσ hθ))

theorem injective_longitudinal (negative : Bool) : Function.Injective (longitudinal negative) := by
  intro s t h
  apply Subtype.ext
  dsimp [longitudinal, AffineMap.lineMap_apply] at h
  have hlt := left_lt_right negative
  nlinarith

/-- The actual local half of the zero section is an embedded closed arc. -/
theorem injective_local_core (negative : Bool) : Function.Injective
    (fun t : I => BoundaryPeriodicFamily.localFamily negative
      (t, BoundaryPeriodicFamily.zeroTransverse)) := by
  intro s t h
  have hp := GlobalPlumbingBoundaryLoop.injective_localBoundaryMap negative h
  have hv := congrArg Subtype.val hp
  change polarMap (localCoordinates negative (longitudinal negative s,0,0)) =
    polarMap (localCoordinates negative (longitudinal negative t,0,0)) at hv
  exact injective_longitudinal negative (injective_zero_polar negative hv)

/-- The actual outside half has the injective cubic base curve. -/
theorem injective_outside_core (negative : Bool) : Function.Injective
    (fun t : I => BoundaryPeriodicFamily.outsideFamily negative
      (t, BoundaryPeriodicFamily.zeroTransverse)) := by
  intro s t h
  have hp := (isClosedEmbedding_outsideInclusion negative).injective (congrArg Subtype.val h)
  have hb := congrArg (fun p : Outside => (p.1 : Plane)) hp
  exact BoundaryPeriodicOutside.injective_core hb

/-- An outside zero-arc point on any marked solid port is an endpoint. -/
theorem outside_core_eq_port (negative : Bool) (t : I) (a : Ports)
    (h : outsidePorts a = BoundaryPeriodicFamily.outsidePoint negative t
      BoundaryPeriodicFamily.zeroTransverse) : t = 0 ∨ t = 1 := by
  have hb := congrArg (fun p : Outside => (p.1 : Plane)) h
  have hi := congrArg Complex.im hb
  have hc : (GlobalSelfPlumbing.center a.1).im = 0 := by
    cases a.1 <;> norm_num [GlobalSelfPlumbing.center]
  have hn : ‖(a.2.1 : Plane)‖ = portRadius := mem_sphere_zero_iff_norm.mp a.2.1.2
  have him := Complex.im_le_norm (a.2.1 : Plane)
  change (center a.1 + (a.2.1 : Plane)).im = (BoundaryPeriodicOutside.gamma t 0).im at hi
  rw [Complex.add_im, hc, zero_add, BoundaryPeriodicOutside.gamma_core_im] at hi
  rw [hn, hi] at him
  rcases t.2 with ⟨ht₀, ht₁⟩
  by_cases h₀ : (t : ℝ) = 0
  · exact Or.inl (Subtype.ext h₀)
  · right
    apply Subtype.ext
    change (t : ℝ) = 1
    have htpos : 0 < (t : ℝ) := lt_of_le_of_ne ht₀ (Ne.symm h₀)
    norm_num [portRadius] at him
    nlinarith

abbrev localPath (negative : Bool) :=
  ParametricCirclePasting.slice (BoundaryPeriodicFamily.localFamily negative)
    BoundaryPeriodicFamily.zeroTransverse

abbrev returnPath (negative : Bool) :=
  ParametricCirclePasting.returnPath (BoundaryPeriodicFamily.localFamily negative)
    (BoundaryPeriodicFamily.outsideFamily negative) (BoundaryPeriodicFamily.faces_zero negative)
    (BoundaryPeriodicFamily.faces_one negative) BoundaryPeriodicFamily.zeroTransverse

/-- The two actual arcs meet only at their two common endpoints. -/
theorem local_outside_intersection (negative : Bool) :
    range (localPath negative) ∩ range (returnPath negative) ⊆
      {BoundaryPeriodicFamily.localFamily negative (0, BoundaryPeriodicFamily.zeroTransverse),
       BoundaryPeriodicFamily.localFamily negative (1, BoundaryPeriodicFamily.zeroTransverse)} := by
  rintro x ⟨⟨s, hs⟩, ⟨t, ht⟩⟩
  have he : BoundaryPeriodicFamily.localFamily negative (s,BoundaryPeriodicFamily.zeroTransverse) =
      BoundaryPeriodicFamily.outsideFamily negative
        (unitInterval.symm t,BoundaryPeriodicFamily.zeroTransverse) := hs.trans ht.symm
  have hg := congrArg (fun p : BoundarySpace negative => (p : Space negative)) he
  change localInclusion negative
      (GlobalPlumbingBoundaryLoop.localBoundaryPoint negative
        (physicalPoint (localCoordinates negative (longitudinal negative s,0,0)) _)) =
    outsideInclusion negative (BoundaryPeriodicFamily.outsidePoint negative
      (unitInterval.symm t) BoundaryPeriodicFamily.zeroTransverse) at hg
  obtain ⟨a, _, ha⟩ :=
    (adjunction_cell_eq_lower_iff (localPorts negative) outsidePorts injective_outsidePorts _ _).mp hg
  rcases outside_core_eq_port negative (unitInterval.symm t) a ha with h₀ | h₁
  · left
    have hout := BoundaryPeriodicFamily.faces_zero negative BoundaryPeriodicFamily.zeroTransverse
    exact hs.symm.trans (he.trans (h₀ ▸ hout.symm))
  · right
    have hout := BoundaryPeriodicFamily.faces_one negative BoundaryPeriodicFamily.zeroTransverse
    exact hs.symm.trans (he.trans (h₁ ▸ hout.symm))

/-- The constructed, full-face periodic zero section is actually injective. -/
theorem injective_coreCircle (negative : Bool) :
    Function.Injective (BoundaryPeriodicFamily.coreCircle negative) := by
  change Function.Injective (pathToCircle ((localPath negative).trans (returnPath negative)))
  apply pathToCircle_trans_injective (injective_local_core negative) ?_
    (local_outside_intersection negative)
  intro s t h
  have hh := injective_outside_core negative h
  have hv := congrArg (fun x : I => (x : ℝ)) hh
  apply Subtype.ext
  change 1-(s:ℝ) = 1-(t:ℝ) at hv
  linarith

/-- The actual compact source circle is closedly embedded in the boundary. -/
theorem isClosedEmbedding_coreCircle (negative : Bool) :
    IsClosedEmbedding (BoundaryPeriodicFamily.coreCircle negative) :=
  (BoundaryPeriodicFamily.coreCircle negative).continuous.isClosedEmbedding (injective_coreCircle negative)

end Poincare4D.BoundaryPeriodicCore
