import GPLAvoidance

noncomputable section
set_option autoImplicit false
open Set Metric
open scoped ContDiff
namespace Poincare4D.GPL

/-- A literal smooth isotopy with honest compact support and displacement bound. -/
theorem identity_small : SmallIsotopy (fun _ => Homeomorph.refl E) ∅ 1 := by
  constructor
  · exact isCompact_empty
  · change ContDiff ℝ ∞ (fun p : ℝ × E => p.2)
    exact contDiff_snd
  · change ContDiff ℝ ∞ (fun p : ℝ × E => p.2)
    exact contDiff_snd
  · intro t ht; rfl
  · intro t ht; rfl
  · intro t x hx; exact ⟨rfl, rfl⟩
  · intro t x; simp

def constantLoop (_ : ℝ) : E := (0, 1)
def flatSurface (p : ℝ × ℝ) : E := ((p.1 : ℂ) + (p.2 : ℂ) * Complex.I, 0)

theorem constantLoop_smooth : ContDiff ℝ ∞ constantLoop := contDiff_const
theorem flatSurface_smooth : ContDiff ℝ ∞ flatSurface := by
  exact ((Complex.ofRealCLM.contDiff.comp contDiff_fst).add
    ((Complex.ofRealCLM.contDiff.comp contDiff_snd).mul contDiff_const)).prodMk contDiff_const

/-- Nonempty domains and obstacle; the stationary loop lies above the flat plane. -/
theorem constantLoop_disjoint :
    Disjoint (constantLoop '' Icc 0 1) (flatSurface '' (univ : Set (ℝ × ℝ))) := by
  apply Set.disjoint_left.mpr
  rintro x ⟨s, hs, rfl⟩ ⟨p, hp, he⟩
  have h := congrArg Prod.snd he
  norm_num [constantLoop, flatSurface] at h

/-- A concrete nonvacuous instance of the proved free-loop producer. -/
theorem constantLoop_push (ε : ℝ) (hε : 0 < ε) :
    ∃ v : E, ‖v‖ < ε ∧
      Disjoint ((fun s => constantLoop s + v) '' Icc 0 1)
        (flatSurface '' (univ : Set (ℝ × ℝ))) := by
  obtain ⟨v, hv, _, _, _, hd⟩ := freeLoopAvoidanceTarget_holds Unit constantLoop
    (fun _ => flatSurface) (fun _ => univ) rfl
    (constantLoop_smooth.differentiable (by simp)).differentiableOn
    (fun _ => (flatSurface_smooth.differentiable (by simp)).differentiableOn) ε hε
  exact ⟨v, hv, by simpa only [iUnion_const] using hd⟩

def plane2 (z : ℂ) : E := (z, 0)
def plane3 (p : ℝ × ℂ) : E := ((p.1 : ℂ), p.2)

theorem plane2_smooth : ContDiff ℝ ∞ plane2 := by unfold plane2; fun_prop
theorem plane3_smooth : ContDiff ℝ ∞ plane3 :=
  (Complex.ofRealCLM.contDiff.comp contDiff_fst).prodMk contDiff_snd

/-- Dimension 2+3>4: complementary linear directions force an incidence for
EVERY translation. The witness is z=-v.1 and p=(0,v.2), at image (0,v.2). -/
theorem false_dimension_variant_rejected (v : E) :
    ¬ Disjoint ((fun z => plane2 z + v) '' (univ : Set ℂ))
      (plane3 '' (univ : Set (ℝ × ℂ))) := by
  intro hd
  have hl : (0, v.2) ∈ (fun z => plane2 z + v) '' (univ : Set ℂ) := by
    refine ⟨-v.1, mem_univ _, ?_⟩
    ext <;> simp [plane2]
  have hr : (0, v.2) ∈ plane3 '' (univ : Set (ℝ × ℂ)) :=
    ⟨(0, v.2), mem_univ _, by simp [plane3]⟩
  exact Set.disjoint_left.mp hd hl hr

end Poincare4D.GPL
