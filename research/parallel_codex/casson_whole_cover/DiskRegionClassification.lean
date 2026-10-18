import OutsideInteriorCharts
import LocalInteriorCharts
import OuterRimCharts

/-! Literal closed-tube/cap-seam classification for the OLD actual disk.
No new port chart, flatness assumption, radius choice or disk is introduced. -/
noncomputable section
set_option autoImplicit false
namespace Poincare4D.CassonWholeCover
open Set Metric Topology
open DifferentialGeometry.Topology GlobalSelfPlumbing GlobalPlumbingBoundaryDefs
open CoreFramedTubeBridge GeneratorRadiusChange GeneratorCompression
open GeneratorSeifertSurface GeneratorCompressionSphere GeneratorFiniteSpanningDisk
open Round7ActualUncutBoundary Round7FiniteOuterDiskRead
variable {r : ℝ}

/-- EVERY kept point on the closed tube is one of the two complete original
real-normal cap seams. Open-tube exclusion forces the closed normal edge;
the exact whole-page tube equation forces its imaginary coordinate zero. -/
theorem kept_closedTube_eq_keptAttach (negative : Bool) (hr0 : 0<r)
    (hr : r<ExplicitProtectedTube.radius negative) (hstrip : r≤GeneratorOutsideRibbon.radius)
    (p : KeptSurface negative hr) (hp : p.val∈range (closedTube negative hr)) :
    ∃ a : Bool×loopCircle, keptAttach negative hr hr0 hstrip a=p := by
  obtain ⟨q,hq⟩ := hp
  have hpoint : restrictedTube negative hr q=p.val.val := congrArg Subtype.val hq
  have him : (q.2:Plane).im=0 :=
    (restrictedTube_mem_markedSurfaceSet_iff negative hr hstrip q).mp
      (hpoint.symm ▸ p.property.1)
  have hn : ‖(q.2:Plane)‖=r := by
    apply le_antisymm (mem_closedBall_zero_iff.mp q.2.property)
    by_contra h
    have hlt : ‖(q.2:Plane)‖<r := lt_of_not_ge h
    exact p.property.2 ⟨(q.1,⟨q.2,mem_ball_zero_iff.mpr hlt⟩),hq⟩
  have hreal : (q.2:Plane)=((q.2:Plane).re:Plane) := by
    apply Complex.ext <;> simp [him]
  have habs : |(q.2:Plane).re|=r := by
    rw [hreal,Complex.norm_real,Real.norm_eq_abs] at hn
    exact hn
  have hend : ∃ b : Bool, q.2=endNormal hr0 b := by
    rcases (abs_eq hr0.le).mp habs with h|h
    · refine ⟨true,Subtype.ext ?_⟩
      apply Complex.ext <;> simp [endNormal,him,h]
    · refine ⟨false,Subtype.ext ?_⟩
      apply Complex.ext <;> simp [endNormal,him,h]
  obtain ⟨b,hb⟩ := hend
  refine ⟨(b,q.1),?_⟩
  apply Subtype.ext
  change closedTube negative hr (q.1,endNormal hr0 b)=p.val
  rw [←hb]
  exact hq

/-- The three actual outside base circles and the strict residual region
are exhaustive. The inner circles have the SAME fixed port radius. -/
theorem outside_base_regions (z : outsideBase) :
    ‖(z:Plane)‖=3 ∨ dist (z:Plane) 1=portRadius ∨
      dist (z:Plane) (-1)=portRadius ∨
      (‖(z:Plane)‖<3 ∧ portRadius<dist (z:Plane) 1 ∧
        portRadius<dist (z:Plane) (-1)) := by
  have hn : ‖(z:Plane)‖≤3 := mem_closedBall_zero_iff.mp z.property.1
  have hp : portRadius≤dist (z:Plane) 1 := by
    by_contra h
    exact z.property.2 (Or.inl (mem_ball.mpr (lt_of_not_ge h)))
  have hm : portRadius≤dist (z:Plane) (-1) := by
    by_contra h
    exact z.property.2 (Or.inr (mem_ball.mpr (lt_of_not_ge h)))
  by_cases h : ‖(z:Plane)‖=3
  · exact Or.inl h
  by_cases hpos : dist (z:Plane) 1=portRadius
  · exact Or.inr (Or.inl hpos)
  by_cases hneg : dist (z:Plane) (-1)=portRadius
  · exact Or.inr (Or.inr (Or.inl hneg))
  exact Or.inr (Or.inr (Or.inr ⟨lt_of_le_of_ne hn h,
    lt_of_le_of_ne hp (Ne.symm hpos),lt_of_le_of_ne hm (Ne.symm hneg)⟩))

/-- The full closed local radial parameter is either strict or on one
actual port face. No boundary circle of the annulus is discarded. -/
theorem local_parameter_regions (p : GeneratorCompressionDisk.Annulus) :
    (p.1:ℝ)∈Ioo (-BoundaryPeriodicLocal.gap) BoundaryPeriodicLocal.gap ∨
      ∃ b : Bool, p.1=GeneratorAnnulusCut.portSigma b := by
  by_cases h0 : (p.1:ℝ)= -BoundaryPeriodicLocal.gap
  · exact Or.inr ⟨true,Subtype.ext h0⟩
  by_cases h1 : (p.1:ℝ)=BoundaryPeriodicLocal.gap
  · exact Or.inr ⟨false,Subtype.ext h1⟩
  exact Or.inl ⟨lt_of_le_of_ne p.1.property.1 (Ne.symm h0),
    lt_of_le_of_ne p.1.property.2 h1⟩

/-- A complete actual-disk classification before splitting the three kept
page pieces: every point is on an old cap or is a kept point OFF the WHOLE
closed tube. The actual sphere coordinates and old disk are unchanged. -/
theorem finite_disk_cap_or_uncut (sign : Fin 1→Bool)
    (x : sphere (0:StandardKirbyReference.E4) 1)
    (hx : x∈range (finiteSpanningDisk sign)) :
    (∃ a : CapSource, x=finiteSpanningDisk sign
      (Round6AmbientCapCharts.originalCapParameter sign a)) ∨
    ∃ p : KeptSurface (sign 0) (radius_protected sign),
      ∃ hp : p.val∈uncutSet (sign 0) (radius_protected sign),
        x=sphereParent (sign 0) (radius_protected sign) (radius_pos sign) ⟨p.val,hp⟩ := by
  rw [range_disk] at hx
  obtain ⟨p,rfl⟩ := hx
  have hcap (a : CapSource) :
      finiteSphereCompression sign (adjunctionCell capAttach
        (keptAttach (sign 0) (radius_protected sign) (radius_pos sign) (radius_strip sign)) a)=
      finiteSpanningDisk sign (Round6AmbientCapCharts.originalCapParameter sign a) := by
    change finiteSphereCompression sign _=finiteSphereCompression sign
      ((finiteCompressionHomeomorph sign).symm ((finiteCompressionHomeomorph sign) _))
    rw [Homeomorph.symm_apply_apply]
  induction p using Quot.ind with
  | mk p => cases p with
    | inl a => exact Or.inl ⟨a,hcap a⟩
    | inr p =>
      by_cases hp : p.val∈range (closedTube (sign 0) (radius_protected sign))
      · obtain ⟨a,ha⟩ := kept_closedTube_eq_keptAttach (sign 0) (radius_pos sign)
          (radius_protected sign) (radius_strip sign) p hp
        refine Or.inl ⟨capAttach a,?_⟩
        change finiteSphereCompression sign (adjunctionLower (i:=capAttach)
          (keptAttach (sign 0) (radius_protected sign) (radius_pos sign) (radius_strip sign)) p)=_
        rw [←ha,←adjunction_coherence]
        exact hcap (capAttach a)
      · exact Or.inr ⟨p,hp,rfl⟩

/-- The original finite disk is covered by its entire two old caps and
three actual kept-parent pieces OFF the complete closed tube. Combined
with the two elementary region lemmas, only strict interiors, port circles
and the old full outer annulus remain. No desired cover is an input. -/
theorem finite_disk_representatives (sign : Fin 1→Bool)
    (x : sphere (0:StandardKirbyReference.E4) 1)
    (hx : x∈range (finiteSpanningDisk sign)) :
    (∃ a : CapSource, x=finiteSpanningDisk sign
      (Round6AmbientCapCharts.originalCapParameter sign a)) ∨
    (∃ p : GeneratorAnnulusCut.LocalKept (sign 0) (radius_protected sign),
      ∃ hp : GeneratorAnnulusCut.annulusInclusion (sign 0) p.val∈uncutSet (sign 0) (radius_protected sign),
        x=sphereParent (sign 0) (radius_protected sign) (radius_pos sign)
          ⟨GeneratorAnnulusCut.annulusInclusion (sign 0) p.val,hp⟩) ∨
    (∃ z : GeneratorOutsideCutSource.outsideKeptSet (sign 0) (radius_protected sign),
      ∃ hz : GeneratorOutsideSurface.outsideSurface (sign 0) z.val∈uncutSet (sign 0) (radius_protected sign),
        x=sphereParent (sign 0) (radius_protected sign) (radius_pos sign)
          ⟨GeneratorOutsideSurface.outsideSurface (sign 0) z.val,hz⟩) ∨
    (∃ a : GeneratorCompressionOuterPieces.OuterSource,
      x=Round7OuterRimCharts.oldOuterPoint sign a) := by
  rcases finite_disk_cap_or_uncut sign x hx with h|⟨p,hp,rfl⟩
  · exact Or.inl h
  rcases GeneratorCompressionOuterPieces.kept_cases (sign 0) (radius_protected sign) p with
    ⟨q,rfl⟩|⟨z,rfl⟩|⟨a,rfl⟩
  · exact Or.inr (Or.inl ⟨q,hp,rfl⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨z,hp,rfl⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨a,rfl⟩))

/-- A base point on the original radius-three circle is exactly the
normal-rim endpoint of the OLD entire outer annulus. -/
theorem outside_outer_eq_annulus (negative : Bool) (z : outsideBase)
    (hz : ‖(z:Plane)‖=3) :
    ∃ c : GeneratorOutsideSurface.OuterCircle,
      GeneratorOutsideSurface.outsideSurface negative z=outerAnnulus negative (c,1) := by
  let c : GeneratorOutsideSurface.OuterCircle := ⟨z,mem_sphere_zero_iff_norm.mpr hz⟩
  refine ⟨c,?_⟩
  rw [outerAnnulus_one]
  apply congrArg (GeneratorOutsideSurface.outsideSurface negative)
  exact Subtype.ext rfl

/-- Both local closed port faces are the SAME original outside phase graph
on the SAME fixed port circle. This is the exact input for the port chart
consumer, including all angular phases and both plumbing signs. -/
theorem local_port_is_outside_port (negative b : Bool) (c : Circle) :
    ∃ z : outsideBase, dist (z:Plane) (center b)=portRadius ∧
      GeneratorAnnulusCut.annulusInclusion negative (GeneratorAnnulusCut.portSigma b,c)=
        GeneratorOutsideSurface.outsideSurface negative z := by
  refine ⟨GeneratorLocalPortOutside.basePoint negative b c,?_,
    GeneratorLocalPortOutside.annulus_port_outsideSurface negative b c⟩
  rw [GeneratorLocalPortOutside.basePoint_value,dist_eq_norm,add_sub_cancel_left,
    norm_smul,Real.norm_of_nonneg (by norm_num : (0:ℝ)≤portRadius),Circle.norm_coe,mul_one]

end Poincare4D.CassonWholeCover
