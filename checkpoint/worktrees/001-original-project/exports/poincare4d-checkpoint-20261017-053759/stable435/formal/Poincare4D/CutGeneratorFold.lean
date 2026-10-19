import Poincare4D.CutGeneratorPath

/-! Exact folding of the cut generator family, retaining the original
positive circle parameter and the entire transverse parameter. -/
noncomputable section
set_option autoImplicit false
namespace Poincare4D.CutGeneratorLift
open Set Metric Topology ContinuousMap unitInterval
open DifferentialGeometry.Topology GlobalSelfPlumbing GlobalPlumbingBoundaryDefs
open ActualParentKirbyBridge BoundaryPeriodicFamily

private theorem quarter1 (negative : Bool) (q : Transverse) (t : I)
    (ht : (t:ℝ) ≤ 1/4) :
    cutFamily negative (t,q) =
      firstLift negative (⟨4*(t:ℝ),by constructor <;> linarith [t.2.1]⟩,q) := by
  change cutPath negative q t = _
  unfold cutPath
  rw [Path.trans_apply,dite_eq_left (show (t:ℝ) ≤ 1/2 by linarith)]
  rw [Path.trans_apply,dite_eq_left (show 2*(t:ℝ) ≤ 1/2 by linarith)]
  change firstLift negative (⟨2*(2*(t:ℝ)),_⟩,q) = _
  congr 1
  apply Prod.ext
  · apply Subtype.ext; dsimp; ring
  · rfl

private theorem quarter2 (negative : Bool) (q : Transverse) (t : I)
    (hl : 1/4 < (t:ℝ)) (hr : (t:ℝ) ≤ 1/2) :
    cutFamily negative (t,q) =
      localLift negative (⟨2*(t:ℝ)-1/2,by constructor <;> linarith⟩,q) := by
  change cutPath negative q t = _
  unfold cutPath
  rw [Path.trans_apply,dite_eq_left hr]
  rw [Path.trans_apply,dite_eq_right (show ¬ 2*(t:ℝ) ≤ 1/2 by linarith)]
  change localLift negative (firstLocalTime ⟨2*(2*(t:ℝ))-1,_⟩,q) = _
  congr 1
  apply Prod.ext
  · apply Subtype.ext; dsimp [firstLocalTime]; ring
  · rfl

private theorem quarter3 (negative : Bool) (q : Transverse) (t : I)
    (hl : 1/2 < (t:ℝ)) (hr : (t:ℝ) ≤ 3/4) :
    cutFamily negative (t,q) =
      localLift negative (⟨2*(t:ℝ)-1/2,by constructor <;> linarith⟩,q) := by
  change cutPath negative q t = _
  unfold cutPath
  rw [Path.trans_apply,dite_eq_right (not_le.mpr hl)]
  rw [Path.trans_apply,dite_eq_left (show 2*(t:ℝ)-1 ≤ 1/2 by linarith)]
  change localLift negative (lastLocalTime ⟨2*(2*(t:ℝ)-1),_⟩,q) = _
  congr 1
  apply Prod.ext
  · apply Subtype.ext; dsimp [lastLocalTime]; ring
  · rfl

private theorem quarter4 (negative : Bool) (q : Transverse) (t : I)
    (ht : 3/4 < (t:ℝ)) :
    cutFamily negative (t,q) =
      lastLift negative (⟨4*(t:ℝ)-3,by constructor <;> linarith [t.2.2]⟩,q) := by
  change cutPath negative q t = _
  unfold cutPath
  rw [Path.trans_apply,dite_eq_right (show ¬ (t:ℝ) ≤ 1/2 by linarith)]
  rw [Path.trans_apply,dite_eq_right (show ¬ 2*(t:ℝ)-1 ≤ 1/2 by linarith)]
  change lastLift negative (⟨2*(2*(t:ℝ)-1)-1,_⟩,q) = _
  congr 1
  apply Prod.ext
  · apply Subtype.ext; dsimp; ring
  · rfl

private theorem circle_phase (t : ℝ) :
    ((t-1/4:ℝ):loopCircle) = ((3/4+t:ℝ):loopCircle) := by
  rw [show 3/4+t = (t-1/4)+1 by ring,AddCircle.coe_add_period]

/-- The complete folding identity is the original periodic family rotated
by exactly its actual co-core crossing time; there is no reparametrization. -/
theorem fold_cutFamily (negative : Bool) (t : I) (q : Transverse) :
    fold negative (cutFamily negative (t,q)) =
      (periodicFamily negative ((((3/4+(t:ℝ)):ℝ):loopCircle),q) : Space negative) := by
  by_cases h1 : (t:ℝ) ≤ 1/4
  · rw [quarter1 negative q t h1,fold_firstLift]
    have h := congrArg Subtype.val (BoundaryPeriodicSeamInjectivity.periodicFamily_outside_time
      negative (firstTime ⟨4*(t:ℝ),by constructor <;> linarith [t.2.1]⟩) q)
    have he : 1-((firstTime ⟨4*(t:ℝ),by constructor <;> linarith [t.2.1]⟩:I):ℝ)/2 = 3/4+(t:ℝ) := by
      dsimp [firstTime]; ring
    rw [he] at h
    exact h.symm
  · by_cases h2 : (t:ℝ) ≤ 1/2
    · rw [quarter2 negative q t (lt_of_not_ge h1) h2,fold_localLift]
      have h := congrArg Subtype.val (BoundaryPeriodicSeamInjectivity.periodicFamily_local_time
        negative ⟨2*(t:ℝ)-1/2,by constructor <;> linarith⟩ q)
      have he : (2*(t:ℝ)-1/2)/2 = (t:ℝ)-1/4 := by ring
      change (periodicFamily negative ((((2*(t:ℝ)-1/2)/2:ℝ):loopCircle),q) : Space negative) = _ at h
      rw [he,circle_phase] at h
      exact h.symm
    · by_cases h3 : (t:ℝ) ≤ 3/4
      · rw [quarter3 negative q t (lt_of_not_ge h2) h3,fold_localLift]
        have h := congrArg Subtype.val (BoundaryPeriodicSeamInjectivity.periodicFamily_local_time
          negative ⟨2*(t:ℝ)-1/2,by constructor <;> linarith⟩ q)
        have he : (2*(t:ℝ)-1/2)/2 = (t:ℝ)-1/4 := by ring
        change (periodicFamily negative ((((2*(t:ℝ)-1/2)/2:ℝ):loopCircle),q) : Space negative) = _ at h
        rw [he,circle_phase] at h
        exact h.symm
      · rw [quarter4 negative q t (lt_of_not_ge h3),fold_lastLift]
        have h := congrArg Subtype.val (BoundaryPeriodicSeamInjectivity.periodicFamily_outside_time
          negative (lastTime ⟨4*(t:ℝ)-3,by constructor <;> linarith [t.2.2]⟩) q)
        have he : 1-((lastTime ⟨4*(t:ℝ)-3,by constructor <;> linarith [t.2.2]⟩:I):ℝ)/2 = (t:ℝ)-1/4 := by
          dsimp [lastTime]; ring
        rw [he,circle_phase] at h
        exact h.symm

end Poincare4D.CutGeneratorLift
