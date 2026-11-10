import HoleTubeRays

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 500000
namespace Poincare4D.IdealDesign.HoleParam
open Set Topology
open Poincare4D.BingShrinking.Whitehead
open Poincare4D.ActualDesignOpenCharts (gaugeH twistH angleH)
open Poincare4D.BingShrinking.Whitehead.CantorExit (gapCentre gapHalfWidth gapHalfWidth_pos)

theorem twist_gauge_hom (s : Bool) (u : Real.Angle) (w : ℂ) (t : ℝ) :
    twistH (gaugeH s (u, lonW s u + (t : ℂ) * (w - lonW s u))) =
      (-u, (2 : ℂ) * collarNormal (-u) + (t : ℂ) *
        ((twistH (gaugeH s (u,w))).2 - (2 : ℂ) * collarNormal (-u))) := by
  have hn := congrArg (fun z : Real.Angle × ℂ => z.2) (twist_gauge_lonW s u)
  simp only [gaugeH_apply, twistH_apply] at hn ⊢
  apply Prod.ext
  · rfl
  change _ = _ at hn
  cases s <;> simp [cIf] at hn ⊢ <;> rw [← hn] <;> ring

theorem norm_tubeHom_lt_three {t : ℝ} (ht : 0 ≤ t) (ht' : t < 9 / 8)
    (x : TubeDomain) (hw : ‖x.val.2‖ ≤ 2) : ‖(tubeHom t x).2‖ < 3 := by
  have he : ‖(2 : ℂ) * collarNormal x.val.1‖ = 2 := by simp [norm_mul, norm_collarNormal]
  have hid : (tubeHom t x).2 = (t : ℂ) * x.val.2 + ((1-t : ℝ) : ℂ) * ((2 : ℂ) * collarNormal x.val.1) := by
    simp only [tubeHom, Complex.ofReal_sub, Complex.ofReal_one]
    ring
  have hn : ‖(tubeHom t x).2‖ ≤ t * 2 + |1-t| * 2 := by
    rw [hid]
    exact (norm_add_le _ _).trans (by
      rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
        abs_of_nonneg ht, he]
      exact add_le_add (mul_le_mul_of_nonneg_left hw ht) le_rfl)
  by_cases h : t ≤ 1
  · rw [abs_of_nonneg (sub_nonneg.mpr h)] at hn
    linarith
  · rw [abs_of_nonpos (by linarith : 1-t ≤ 0)] at hn
    linarith

def frameTube (s : Bool) (X : Ambient) (hw : ‖X.2.2‖ ≤ 2) : TubeDomain :=
  ⟨twistH (gaugeH s (X.1,X.2.2)), by rw [norm_twist_gauge]; linarith⟩

def rayTube (s : Bool) (X : Ambient) (hw : ‖X.2.2‖ ≤ 2) (t : Nonneg) (ht : t.val < 9/8) : TubeDomain :=
  ⟨tubeHom t.val (frameTube s X hw), norm_tubeHom_lt_three t.property ht _ (by rw [frameTube, norm_twist_gauge]; exact hw)⟩

theorem placed_holeRay (q : List Step) (st : Step) (e : List Bool) (X : Ambient)
    (hw : ‖X.2.2‖ ≤ 2) (t : Nonneg) (ht : t.val < 9/8) :
    holeRay e (q ++ [st]) t.val X =
      lift4 (placeMap q st) (bundleAmbient (tubeBundle (rayTube st.s X hw t ht)
        (gapCentre e + t.val * (X.2.1 - gapCentre e)))) := by
  rw [bundleAmbient_tube]
  have hf := twist_gauge_hom st.s X.1 X.2.2 t.val
  change twistH (gaugeH st.s ((holeHom st.s (gapCentre e) t.val X).1,
    (holeHom st.s (gapCentre e) t.val X).2.2)) = (rayTube st.s X hw t ht).val at hf
  have hs : pathMap (q ++ [st]) ((holeHom st.s (gapCentre e) t.val X).1,
      (holeHom st.s (gapCentre e) t.val X).2.2) =
      placeMap q st (tubeChart (rayTube st.s X hw t ht)) := by
    rw [pathMap_append]
    change pathMap q (stepMap st _) = _
    rw [stepMap_eq]
    change pathMap q (outer st (tubeChart (twistH (gaugeH st.s
      ((holeHom st.s (gapCentre e) t.val X).1, (holeHom st.s (gapCentre e) t.val X).2.2))))) = _
    rw [hf]
    rfl
  unfold holeRay
  rw [lastSign_concat]
  have hs1 := congrArg (fun z : Real.Angle × ℂ => z.1) hs
  have hs2 := congrArg (fun z : Real.Angle × ℂ => z.2) hs
  exact Prod.ext hs1 (Prod.ext rfl hs2)

theorem radius_holeRay_model {H : ℝ × ℝ → ℝ} {e : List Bool}
    (hH : ∀ p ∈ truncEdge 2, H p = gapCentre e)
    (s : Bool) (X : Ambient) (hX : X ∈ faceModel e) (t : Nonneg) (ht : t.val < 9/8) :
    bundleRadius H (gapHalfWidth e) (tubeBundle (rayTube s X hX.1 t ht)
      (gapCentre e + t.val * (X.2.1 - gapCentre e))) = t.val := by
  apply radius_tubeHom_face (gapHalfWidth_pos e) hH t ht (frameTube s X hX.1)
  · rw [frameTube, norm_twist_gauge]
    exact hX.1
  · rcases face_height hX with h | h <;> rw [h] <;> simp [abs_of_pos (gapHalfWidth_pos e)]
  · rfl

end Poincare4D.IdealDesign.HoleParam
