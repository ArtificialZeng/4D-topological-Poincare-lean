import B7ExteriorShellSlide

/-! Homotopy equivalence of the positive-depth overlap with the actual added shell. -/

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096

open Set Topology
open scoped ContinuousMap
namespace Poincare4D.B7Exterior
open FiniteBranchingPlumbingTower (LevelTree)
open PlacementContractR3 (Stage)
open SmoothStageLead SeamCompression B7BBranch

variable {Q : LevelTree} {m : ℕ} {B : StageBase Q (m + 1)} {s : SeamIndex Q (m + 1)}
variable {h lam : ℝ}
variable (C : SeamCollar B s) (hh : 0 < h) (hhε : h < C.ε) (hp : 0 < lam) (hl : lam < 1)

private def slideRead (h lam : ℝ) (p : unitInterval × (ℂ × ℂ)) : Stage Q (m + 1) :=
  C.Γ (slideCoord s.delta h lam p)

include hh hhε hp hl

private theorem slideRead_agrees (u : unitInterval) ⦃p q : ℂ × ℂ⦄
    (h₁ : p ∈ shellCoords s.delta h lam) (h₂ : q ∈ shellCoords s.delta h lam) (he : C.Γ p = C.Γ q) :
    slideRead C h lam (u,p) = slideRead C h lam (u,q) := by
  have hm {q : ℂ × ℂ} (hq : q ∈ shellCoords s.delta h lam) : q ∈ seamModel s.delta C.ε :=
    strip_subset_seamModel C hhε (shellCoords_subset_strip s.delta h lam hq)
  obtain ⟨hz,ht,n,hr⟩ := C.inj p (hm h₁) q (hm h₂) he
  symm
  apply gamma_eq_phase C (hm (slide_in_shell (delta_pos C) hh hp hl h₁ u)) (n := n)
  · have h₃ : slideDepth h (u,q) = slideDepth h (u,p) := by simp only [slideDepth,ht]
    have h₄ : normalizedRadius s.delta h lam q = normalizedRadius s.delta h lam p := by
      simp only [normalizedRadius,inner,ht,hz]
    simp only [slideCoord,h₃,h₄,hz]
  · simp only [slideCoord,slideDepth,ht]
  · exact hr

omit hh hhε hp hl in
/-- The literal normalized radial slide descended to the actual shell. -/
def slideValue (h lam : ℝ) : unitInterval × Stage Q (m + 1) → Stage Q (m + 1) :=
  descend C (shellCoords s.delta h lam) (slideRead C h lam)

theorem slideValue_gamma {q : ℂ × ℂ} (hq : q ∈ shellCoords s.delta h lam) (u : unitInterval) :
    slideValue C h lam (u,C.Γ q) = C.Γ (slideCoord s.delta h lam (u,q)) :=
  descend_apply C (slideRead_agrees C hh hhε hp hl) u hq

theorem continuousOn_slideValue : ContinuousOn (slideValue C h lam) (univ ×ˢ shell C h lam) := by
  have hm {q : ℂ × ℂ} (hq : q ∈ shellCoords s.delta h lam) : q ∈ seamModel s.delta C.ε :=
    strip_subset_seamModel C hhε (shellCoords_subset_strip s.delta h lam hq)
  have hinv ⦃p q : ℂ × ℂ⦄ (hq : p ∈ shellCoords s.delta h lam) (hz : q.2 = p.2)
      (ht : q.1.im = p.1.im) : q ∈ shellCoords s.delta h lam := by
    simpa only [shellCoords,mem_ofPred_eq,hz,ht] using hq
  have hc : ContinuousOn (slideRead C h lam) (univ ×ˢ shellCoords s.delta h lam) :=
    (continuousOn_gamma C).comp (continuousOn_slideCoord (delta_pos C) hh hp hl)
      fun p hp' => hm (slide_in_shell (delta_pos C) hh hp hl hp'.2 p.1)
  exact continuousOn_descend C (fun _ hq => hm hq) hinv (slideRead_agrees C hh hhε hp hl) hc

theorem slideValue_mem_shell (u : unitInterval) {x : Stage Q (m + 1)} (hx : x ∈ shell C h lam) :
    slideValue C h lam (u,x) ∈ shell C h lam := by
  obtain ⟨q,hq,rfl⟩ := hx
  rw [slideValue_gamma C hh hhε hp hl hq]
  exact ⟨_, slide_in_shell (delta_pos C) hh hp hl hq u,rfl⟩

theorem slideValue_mem_positive (u : unitInterval) {x : Stage Q (m + 1)} (hx : x ∈ positiveShell C h lam) :
    slideValue C h lam (u,x) ∈ positiveShell C h lam := by
  obtain ⟨q,⟨hq,ht⟩,rfl⟩ := hx
  rw [slideValue_gamma C hh hhε hp hl hq]
  exact ⟨_,⟨slide_in_shell (delta_pos C) hh hp hl hq u,slideDepth_pos hh ht u⟩,rfl⟩

theorem slideValue_zero {x : Stage Q (m + 1)} (hx : x ∈ shell C h lam) :
    slideValue C h lam (0,x) = x := by
  obtain ⟨q,hq,rfl⟩ := hx
  rw [slideValue_gamma C hh hhε hp hl hq,slide_zero (delta_pos C) hh hp hl hq]

theorem slideValue_one {x : Stage Q (m + 1)} (hx : x ∈ shell C h lam) :
    slideValue C h lam (1,x) ∈ positiveShell C h lam := by
  obtain ⟨q,hq,rfl⟩ := hx
  rw [slideValue_gamma C hh hhε hp hl hq]
  refine ⟨_,⟨slide_in_shell (delta_pos C) hh hp hl hq 1,?_⟩,rfl⟩
  change 0 < slideDepth h (1,q)
  simpa [slideDepth] using half_pos hh

/-- The homotopy inverse of the overlap-to-shell inclusion is the genuine
slide to depth `h / 2` in the original chart. -/
def shellHomotopyEquiv : ↥(positiveShell C h lam) ≃ₕ ↥(shell C h lam) := by
  let A := positiveShell C h lam
  let D := shell C h lam
  let hAD : A ⊆ D := image_mono inter_subset_left
  let i := ContinuousMap.inclusion hAD
  let f := fun p : unitInterval × D => slideValue C h lam (p.1,p.2.val)
  have hf : Continuous f := (continuousOn_slideValue C hh hhε hp hl).comp_continuous
    (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd)) fun p => ⟨mem_univ _,p.2.property⟩
  let r : C(D,A) := ⟨fun x => ⟨f (1,x), slideValue_one C hh hhε hp hl x.property⟩,
    (hf.comp (continuous_const.prodMk continuous_id)).subtype_mk _⟩
  refine ⟨i,r,?_,?_⟩
  · let H : (ContinuousMap.id A).Homotopy (r.comp i) := {
      toFun := fun p => ⟨f (p.1,i p.2),slideValue_mem_positive C hh hhε hp hl p.1 p.2.property⟩
      continuous_toFun := (hf.comp (continuous_id.prodMap i.continuous)).subtype_mk _
      map_zero_left := fun x => Subtype.ext (slideValue_zero C hh hhε hp hl (hAD x.property))
      map_one_left := fun _ => rfl }
    exact ⟨H.symm⟩
  · let H : (ContinuousMap.id D).Homotopy (i.comp r) := {
      toFun := fun p => ⟨f p,slideValue_mem_shell C hh hhε hp hl p.1 p.2.property⟩
      continuous_toFun := hf.subtype_mk _
      map_zero_left := fun x => Subtype.ext (slideValue_zero C hh hhε hp hl x.property)
      map_one_left := fun _ => rfl }
    exact ⟨H.symm⟩

theorem shellHomotopyEquiv_toFun : (shellHomotopyEquiv C hh hhε hp hl).toFun =
    ContinuousMap.inclusion (image_mono inter_subset_left : positiveShell C h lam ⊆ shell C h lam) := rfl

end Poincare4D.B7Exterior
