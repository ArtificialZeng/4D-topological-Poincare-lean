import Poincare4D.ClosedCrossBall

/-! Complete ambient frontier identification and full boundary formulas for
the actual radial four-ball comparison, including the concave corners. -/
noncomputable section
set_option autoImplicit false

namespace Poincare4D.ClosedCrossBall
open Set Metric Topology
open KinkyPlumbing

theorem mem_interior_closedCrossSet_iff {r R:ℝ} (hr:0<r) (hrR:r≤R) (p:Ambient) :
    p∈interior (closedCrossSet r R) ↔ crossGauge r R p<1 := by
  constructor
  · intro hp
    have hle := (mem_closedCrossSet_iff hr hrR p).mp (interior_subset hp)
    by_contra hnot
    have hg:crossGauge r R p=1:=le_antisymm hle (le_of_not_gt hnot)
    obtain ⟨ε,hε,hball⟩ := Metric.isOpen_iff.mp isOpen_interior p hp
    let δ:=ε/(2*(‖p‖+1))
    have hd:0<δ:=div_pos hε (by positivity)
    have heq:δ*(2*(‖p‖+1))=ε:=div_mul_cancel₀ _ (by positivity)
    have hdist : dist ((1+δ)•p) p<ε := by
      rw [dist_eq_norm,show (1+δ)•p-p=δ•p by module,
        norm_smul,Real.norm_eq_abs,abs_of_pos hd]
      nlinarith [norm_nonneg p]
    have hmem:=hball hdist
    have hq:crossGauge r R ((1+δ)•p)≤1 :=
      (mem_closedCrossSet_iff hr hrR _).mp (interior_subset hmem)
    rw [crossGauge_smul _ _ _ (by positivity),hg,mul_one] at hq
    linarith
  · intro hp
    apply mem_interior.mpr
    refine ⟨{q|crossGauge r R q<1},?_,isOpen_lt (continuous_crossGauge r R) continuous_const,hp⟩
    intro q hq
    exact (mem_closedCrossSet_iff hr hrR q).mpr hq.le

theorem mem_frontier_closedCrossSet_iff {r R:ℝ} (hr:0<r) (hrR:r≤R) (p:Ambient) :
    p∈frontier (closedCrossSet r R) ↔ crossGauge r R p=1 := by
  rw [(isCompact_closedCrossSet r R).isClosed.frontier_eq]
  change (p∈closedCrossSet r R ∧ p∉interior (closedCrossSet r R))↔_
  rw [mem_closedCrossSet_iff hr hrR,mem_interior_closedCrossSet_iff hr hrR,not_lt]
  exact ⟨fun h=>le_antisymm h.1 h.2,fun h=>⟨h.le,h.ge⟩⟩

theorem radialMap_boundary_formula (r R:ℝ) (p:Ambient) (hp:crossGauge r R p=1) :
    radialMap r R p=‖coordinates p‖⁻¹ • coordinates p := by
  rw [radialMap,hp,one_div]

theorem radialInverse_sphere_formula (r R:ℝ) (y:sphere (0:E4) 1) :
    radialInverse r R y=(crossGauge r R (coordinates.symm y))⁻¹ • coordinates.symm y := by
  rw [radialInverse,mem_sphere_zero_iff_norm.mp y.property,one_div]

theorem radialMap_image_frontier {r R:ℝ} (hr:0<r) (hrR:r≤R) :
    radialMap r R '' frontier (closedCrossSet r R)=sphere (0:E4) 1 := by
  ext y
  constructor
  · rintro ⟨p,hp,rfl⟩
    rw [mem_sphere_zero_iff_norm,norm_radialMap hr hrR]
    exact (mem_frontier_closedCrossSet_iff hr hrR p).mp hp
  · intro hy
    refine ⟨radialInverse r R y,?_,radialMap_radialInverse hr hrR y⟩
    rw [mem_frontier_closedCrossSet_iff hr hrR,crossGauge_radialInverse hr hrR]
    exact mem_sphere_zero_iff_norm.mp hy

theorem homeomorph_mem_sphere_iff {r R:ℝ} (hr:0<r) (hrR:r≤R)
    (p:closedCrossSet r R) :
    (homeomorph hr hrR p:E4)∈sphere (0:E4) 1 ↔
      (p:Ambient)∈frontier (closedCrossSet r R) := by
  rw [mem_sphere_zero_iff_norm,homeomorph_norm,mem_frontier_closedCrossSet_iff hr hrR]

theorem homeomorph_mem_ball_iff {r R:ℝ} (hr:0<r) (hrR:r≤R)
    (p:closedCrossSet r R) :
    (homeomorph hr hrR p:E4)∈ball (0:E4) 1 ↔
      (p:Ambient)∈interior (closedCrossSet r R) := by
  rw [mem_ball_zero_iff,homeomorph_norm,mem_interior_closedCrossSet_iff hr hrR]

theorem homeomorph_boundary_formula {r R:ℝ} (hr:0<r) (hrR:r≤R)
    (p:closedCrossSet r R) (hp:(p:Ambient)∈frontier (closedCrossSet r R)) :
    (homeomorph hr hrR p:E4)=‖coordinates p‖⁻¹ • coordinates p :=
  radialMap_boundary_formula r R p ((mem_frontier_closedCrossSet_iff hr hrR p).mp hp)

theorem crossGauge_outer_left {r R:ℝ} (hr:0<r) (hrR:r≤R) (p:Ambient)
    (hfirst:‖p.1‖=R) (hsecond:‖p.2‖≤r) : crossGauge r R p=1 := by
  have hR:=hr.trans_le hrR
  have hb : ‖p.2‖/r≤1:=(div_le_one hr).mpr hsecond
  have ha : 1≤R/r:=(le_div_iff₀ hr).mpr (by simpa using hrR)
  rw [crossGauge,hfirst,div_self hR.ne',max_eq_left hb,
    min_eq_left (ha.trans (le_max_left _ _))]

theorem crossGauge_signedSwap (r R:ℝ) (negative:Bool) (p:Ambient) :
    crossGauge r R (signedSwap negative p)=crossGauge r R p := by
  simp only [crossGauge,signedSwap_apply,norm_planeTwist]
  rw [max_comm (‖p.2‖/R),max_comm (‖p.2‖/r),min_comm]

/-- Composition with the existing actual signed quotient realization. -/
def plumbingHomeomorph (negative:Bool) {r R:ℝ} (hr:0<r) (hrR:r≤R) :
    ClosedPlumbing negative hrR ≃ₜ closedBall (0:E4) 1 :=
  (closedPlumbingHomeomorph negative hrR).trans (homeomorph hr hrR)

theorem plumbingHomeomorph_apply (negative:Bool) {r R:ℝ} (hr:0<r) (hrR:r≤R)
    (p:ClosedPlumbing negative hrR) :
    (plumbingHomeomorph negative hr hrR p:E4)=radialMap r R (closedRealization negative hrR p) := rfl

/-- Every point of the whole actual outer solid torus has its explicit unit
sphere value, including the closed normal-disk edge. -/
theorem plumbingHomeomorph_outerSolidTorus (negative:Bool) {r R:ℝ} (hr:0<r) (hrR:r≤R)
    (p:sphere (0:Plane) R × closedBall (0:Plane) r) :
    (plumbingHomeomorph negative hr hrR (outerSolidTorus hrR negative p):E4)=
      ‖coordinates ((p.1:Plane),(p.2:Plane))‖⁻¹ • coordinates ((p.1:Plane),(p.2:Plane)) := by
  rw [plumbingHomeomorph_apply,closedRealization_outerSolidTorus]
  exact radialMap_boundary_formula r R _ (crossGauge_outer_left hr hrR _
    (mem_sphere_zero_iff_norm.mp p.1.property) (mem_closedBall_zero_iff.mp p.2.property))

end Poincare4D.ClosedCrossBall
