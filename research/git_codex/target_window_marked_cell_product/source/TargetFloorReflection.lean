import TargetFloorBandReflection

noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualBoundaryPsi.TargetWindowMarkedCellProduct
open Complex Set Metric Topology
open Poincare4D.ActualBoundaryPsi.TorusCore

theorem floor_reflect_re (c : Bool) {x : ℝ × ℂ} (hx : x ∈ floorSurf c) :
    physicalReflect true false x ∈ floorSurf c ∧
      surfChart c (physicalReflect true false x) = reflectTor true false (surfChart c x) := by
  rcases hx with hp | ⟨p, hp, rfl⟩
  · have hr : physicalReflect true false x ∈ pagePart :=
      ⟨hp.1, reflect_mem_floorPage true false hp.2⟩
    refine ⟨Or.inl hr, ?_⟩
    rw [surfChart_page hr, surfChart_page hp]
    exact floorChart_reflect true false hp.2
  · have hm := bandMirrorRe_mem hp
    refine ⟨Or.inr ⟨bandMirrorRe p, hm, bandPt_mirrorRe c hp⟩, ?_⟩
    rw [← bandPt_mirrorRe c hp, surfChart_band c hm, surfChart_band c hp]
    exact bandChart_mirrorRe c p

theorem floor_reflect_im (c : Bool) {x : ℝ × ℂ} (hx : x ∈ floorSurf c) :
    physicalReflect false true x ∈ floorSurf c ∧
      surfChart c (physicalReflect false true x) = reflectTor false true (surfChart c x) := by
  rcases hx with hp | ⟨p, hp, rfl⟩
  · have hr : physicalReflect false true x ∈ pagePart :=
      ⟨hp.1, reflect_mem_floorPage false true hp.2⟩
    refine ⟨Or.inl hr, ?_⟩
    rw [surfChart_page hr, surfChart_page hp]
    exact floorChart_reflect false true hp.2
  · have hm := bandMirrorIm_mem hp
    refine ⟨Or.inr ⟨bandMirrorIm p, hm, bandPt_mirrorIm c hp⟩, ?_⟩
    rw [← bandPt_mirrorIm c hp, surfChart_band c hm, surfChart_band c hp]
    exact bandChart_mirrorIm c p

/-- The two opposite coordinate reflections needed by the quarter rotation. -/
theorem floor_reflect_switch (c b : Bool) {x : ℝ × ℂ} (hx : x ∈ floorSurf c) :
    physicalReflect b (!b) x ∈ floorSurf c ∧
      surfChart c (physicalReflect b (!b) x) = reflectTor b (!b) (surfChart c x) := by
  cases b
  · exact floor_reflect_im c hx
  · exact floor_reflect_re c hx

/-- Read the inverse of the original, fully glued floor chart. -/
theorem floorSurfHomeo_symm_reflected (c b : Bool) (f : floorSurf c) (m : torSurf)
    (hm : (m : Tor) = reflectTor b (!b) ((floorSurfHomeo c f : torSurf) : Tor)) :
    ((floorSurfHomeo c).symm m : ℝ × ℂ) = physicalReflect b (!b) f := by
  have h := floor_reflect_switch c b f.property
  let g : floorSurf c := ⟨physicalReflect b (!b) f, h.1⟩
  have he : floorSurfHomeo c g = m := by
    apply Subtype.ext
    change surfChart c (physicalReflect b (!b) f) = (m : Tor)
    exact h.2.trans hm.symm
  have hi := congrArg (fun n => (floorSurfHomeo c).symm n) he
  have hi' : g = (floorSurfHomeo c).symm m := by simpa using hi
  exact congrArg Subtype.val hi'.symm

end Poincare4D.ActualBoundaryPsi.TargetWindowMarkedCellProduct
