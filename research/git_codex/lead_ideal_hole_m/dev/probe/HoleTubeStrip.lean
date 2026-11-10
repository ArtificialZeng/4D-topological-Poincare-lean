import HoleTubeLift
import HoleStripLocal

noncomputable section
set_option autoImplicit false
namespace Poincare4D.IdealDesign.HoleParam
open Set Topology Filter
open Poincare4D.BingShrinking.Whitehead

def diskLift (p : ℝ × ℝ) : Strip := (p.1, 0, (p.2 : ℂ))

theorem continuous_diskLift : Continuous diskLift := by unfold diskLift; fun_prop

def tubeStrip (H : ℝ × ℝ → ℝ) (x : TubeDomain) (h : ℝ) : Strip :=
  let s := tubeAngleLift x
  let z := (tubeChart x).2 / WI s
  (s, h - H (s, z.re), z)

theorem continuous_tubeStrip {H : ℝ × ℝ → ℝ} (hH : Continuous H) :
    Continuous (fun p : TubeDomain × ℝ => tubeStrip H p.1 p.2) := by
  have hs : Continuous (fun p : TubeDomain × ℝ => tubeAngleLift p.1) :=
    tubeAngleLift.continuous.comp continuous_fst
  have hz : Continuous (fun p : TubeDomain × ℝ => (tubeChart p.1).2 / WI (tubeAngleLift p.1)) :=
    (continuous_snd.comp (continuous_tubeDomain.comp continuous_fst)).div
      (continuous_WI.comp hs) (fun p => WI_ne_zero _)
  exact hs.prodMk ((continuous_snd.sub (hH.comp (hs.prodMk (Complex.continuous_re.comp hz)))).prodMk hz)

theorem stripMap_diskLift (H : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    stripMap H (diskLift p) = heightLift H p := by
  simp [stripMap, diskLift, angleCover, flatShear, heightLift]

theorem stripMap_tubeStrip (H : ℝ × ℝ → ℝ) (x : TubeDomain) (h : ℝ) :
    stripMap H (tubeStrip H x h) = ((tubeChart x).1, h, (tubeChart x).2) := by
  simp only [stripMap, Function.comp_apply, tubeStrip, angleCover, flatShear,
    tubeAngleLift_coe, sub_add_cancel, div_mul_cancel₀ _ (WI_ne_zero _)]

theorem tubeStrip_edge (H : ℝ × ℝ → ℝ) (u : Real.Angle) :
    tubeStrip H (edgeSource u) (H (innerCircleMap 2 u)) = diskLift (innerCircleMap 2 u) := by
  have he := congrArg Prod.snd (spanMap_innerCircleMap (by norm_num : (0 : ℝ) < 2) le_rfl u)
  rw [spanMap_apply] at he
  rw [show ((2 : ℝ) : ℂ) = (2 : ℂ) by norm_num] at he
  have hz : (tubeChart (edgeSource u)).2 / WI ((innerCircleMap 2 u).1) = ((innerCircleMap 2 u).2 : ℂ) := by
    change (tubeChart (u, (2 : ℂ) * collarNormal u)).2 / _ = _
    rw [← he, mul_div_cancel_right₀ _ (WI_ne_zero _)]
  simp only [tubeStrip, tubeAngleLift_edge, hz, Complex.ofReal_re, sub_self, diskLift]

/-- The lifted tube coordinates are injective, since tubeChart is injective on radius < 3. -/
theorem injective_tubeStrip (H : ℝ × ℝ → ℝ) :
    Function.Injective (fun p : TubeDomain × ℝ => tubeStrip H p.1 p.2) := by
  intro p q hpq
  have he := congrArg (stripMap H) hpq
  rw [stripMap_tubeStrip, stripMap_tubeStrip] at he
  have ha : (tubeChart p.1).1 = (tubeChart q.1).1 := congrArg (fun x : Ambient => x.1) he
  have hw : (tubeChart p.1).2 = (tubeChart q.1).2 := congrArg (fun x : Ambient => x.2.2) he
  have hs : tubeChart p.1 = tubeChart q.1 := Prod.ext ha hw
  have hx : p.1 = q.1 := Subtype.ext (tubeChart.injOn
    (mem_tubeChart_source (by simpa [wtR] using p.1.property))
    (mem_tubeChart_source (by simpa [wtR] using q.1.property)) hs)
  exact Prod.ext hx (congrArg (fun x : Ambient => x.2.1) he)

/-- The strip map is injective on the entire lifted tube, including arbitrary heights. -/
theorem stripMap_injOn_tubeStrip (H : ℝ × ℝ → ℝ) :
    InjOn (stripMap H) (Set.range (fun p : TubeDomain × ℝ => tubeStrip H p.1 p.2)) := by
  rintro _ ⟨p, rfl⟩ _ ⟨q, rfl⟩ he
  rw [stripMap_tubeStrip, stripMap_tubeStrip] at he
  have ha : (tubeChart p.1).1 = (tubeChart q.1).1 := congrArg (fun x : Ambient => x.1) he
  have hw : (tubeChart p.1).2 = (tubeChart q.1).2 := congrArg (fun x : Ambient => x.2.2) he
  have hs : tubeChart p.1 = tubeChart q.1 := Prod.ext ha hw
  have hx : p.1 = q.1 := Subtype.ext (tubeChart.injOn
    (mem_tubeChart_source (by simpa [wtR] using p.1.property))
    (mem_tubeChart_source (by simpa [wtR] using q.1.property)) hs)
  have hh : p.2 = q.2 := congrArg (fun x : Ambient => x.2.1) he
  exact congrArg (fun p : TubeDomain × ℝ => tubeStrip H p.1 p.2) (Prod.ext hx hh)


end Poincare4D.IdealDesign.HoleParam
