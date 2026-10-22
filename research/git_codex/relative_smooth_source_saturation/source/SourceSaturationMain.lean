import RadialSaturationBounds

noncomputable section
set_option autoImplicit false
open Set Function Metric
open scoped ContDiff
namespace Poincare4D.NativeInteriorWorkingRegion

/-- The unchanged raw producer. All radii and the globally smooth map are
constructed here from R>1; no successful cutoff or source is an input. -/
theorem sourceSaturationTarget_holds : sourceSaturationTarget := by
  intro R hR
  let a := (1+R^2)/2
  let b := (a+R^2)/2
  have ha : 1<a := by dsimp [a]; nlinarith
  have hab : a<b := by dsimp [a,b]; nlinarith
  have hb : b<R^2 := by dsimp [a,b]; nlinarith
  have hsm := radialSaturation_smooth a b (by linarith) hab
  obtain ⟨ε,hε,hfix⟩ := radialSaturation_open_disk_fixed a b ha hab
  exact ⟨radialSaturation a b,hsm,hsm.continuous,
    radialSaturation_norm_lt R a b hR ha hab hb,
    ε,hε,hfix,radialSaturation_norm_gt_one a b ha hab⟩

#print axioms sourceSaturationTarget_holds
end Poincare4D.NativeInteriorWorkingRegion
