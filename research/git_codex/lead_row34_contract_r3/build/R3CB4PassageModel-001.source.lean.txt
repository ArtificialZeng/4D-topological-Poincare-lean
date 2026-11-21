import R3CB4WhitneyPassage

noncomputable section
set_option autoImplicit false
open Set Metric Topology
namespace Poincare4D.Row34R3.B4PassageModel
open Thm51Rows34.R2 (FourSpace)
open ReferenceWhitneyIsotopy
open CoreReembedding.BoundaryWhitneyMove
open CoreReembedding.SingularWhitneyMove (Patch Domain Space)
open CoreReembedding.FiniteWhitneyCancellation (BoundaryData)

def width : ℝ := 1/8

theorem width_pos : 0 < width := by norm_num [width]

def stationarySheet : Set FourSpace := {x | Complex.normSq x.1 = 1 ∧ x.2.re = 0}

def movingSheet : C(↥(Patch width),FourSpace) :=
  ⟨fun y => ((basePoint width_pos ⟨y.val,y.property.2⟩).val,
      (normalPoint width_pos ⟨y.val,y.property.2⟩).val),
    (continuous_subtype_val.comp ((continuous_basePoint width_pos).comp
      (continuous_subtype_val.subtype_mk _))).prodMk
    (continuous_subtype_val.comp ((continuous_normalPoint width_pos).comp
      (continuous_subtype_val.subtype_mk _)))⟩

/-- The reference Whitney data have a real moving sheet and stationary
sheet, with both crossings in the open source patch. -/
def boundaryData : BoundaryData stationarySheet movingSheet where
  η := width
  positive := width_pos
  U := univ
  open_U := isOpen_univ
  contains_boundary := subset_univ _
  disk := ⟨fun p => (p.val,0),continuous_subtype_val.prodMk continuous_const⟩
  collar := ⟨fun p => (p.1.val.val,p.2.val),
    (continuous_subtype_val.comp (continuous_subtype_val.comp continuous_fst)).prodMk
      (continuous_subtype_val.comp continuous_snd)⟩
  zero _ := rfl
  stationary _ _ := Iff.rfl
  interior _ h := (h (mem_univ _)).elim
  patch := id
  open_patch := (Homeomorph.refl _).isOpenEmbedding
  moving _ := rfl

def sourceCrossing (b : Bool) : ↥(Patch width) :=
  ⟨whitneyPt 4 (if b then 1 else -1),by
    constructor
    · constructor
      · simp [coordN,whitneyPt]
      · intro j hj
        dsimp [coordN]
        split
        · have hn : j ≠ 0 := by omega
          simp [whitneyPt,hn]
        · rfl
    · refine ⟨?_,?_,?_⟩
      · cases b <;> norm_num [coordN,whitneyPt,width]
      · norm_num [coordN,whitneyPt,width]
      · intro j hj
        have hn : j ≠ 0 := by omega
        simp only [coordN]
        split <;> norm_num [whitneyPt,width,hn]⟩

theorem crossing_ne : sourceCrossing false ≠ sourceCrossing true := by
  intro h
  have he := congrArg (fun x : ↥(Patch width) => x.val (0 : Fin 4)) h
  norm_num [sourceCrossing,whitneyPt] at he

theorem crossing_incidence (b : Bool) : movingSheet (sourceCrossing b) ∈ stationarySheet := by
  cases b <;> norm_num [movingSheet,sourceCrossing,stationarySheet,whitneyPt,basePoint,
    normalPoint,Complex.normSq_mk]

theorem moving_incidence_read (z : ↥(Patch width)) :
    movingSheet z ∈ stationarySheet ↔ z = sourceCrossing false ∨ z = sourceCrossing true := by
  constructor
  · intro h
    have h₁ : z.val 1 = 0 := by simpa [coordN] using z.property.1.1
    have h₃ : z.val 3 = 0 := by simpa [coordN] using z.property.1.2 3 (by decide)
    have h₂ : z.val 2 = 0 := h.2
    have hs : z.val 0 ^ 2 = 1 := by
      have ht : Complex.normSq ⟨z.val 0,z.val 1⟩ = 1 := h.1
      simpa [Complex.normSq_mk,h₁,pow_two] using ht
    have hz : (z.val 0 - 1)*(z.val 0 + 1) = 0 := by nlinarith
    rcases mul_eq_zero.mp hz with hz | hz
    · right
      apply Subtype.ext
      funext i
      fin_cases i <;> simp [sourceCrossing,whitneyPt,h₁,h₂,h₃,sub_eq_zero.mp hz]
    · left
      have hn : z.val 0 = -1 := by linarith
      apply Subtype.ext
      funext i
      fin_cases i <;> simp [sourceCrossing,whitneyPt,h₁,h₂,h₃,hn]
  · rintro (rfl | rfl)
    · exact crossing_incidence false
    · exact crossing_incidence true

/-- Exercise the exact passage on its two actual, distinct source crossings. -/
theorem actual_two_crossing_passage :
    ∃ (g : C(↥(Patch width),FourSpace)) (H : movingSheet.Homotopy g) (C : Set ↥(Patch width)),
      IsCompact C ∧ (∀ t z, z ∉ C → H (t,z) = movingSheet z) ∧
      (∀ b, movingSheet (sourceCrossing b) ∈ stationarySheet) ∧
      ∀ z, g z ∉ stationarySheet := by
  obtain ⟨g,H,C,hC,_,hfix,hread⟩ := weak_passage_exact_incidence boundaryData
  refine ⟨g,H,C,hC,hfix,crossing_incidence,fun z hz => ?_⟩
  have h := (hread z (g z) hz).mp rfl
  exact h.1 ⟨z,rfl⟩

end Poincare4D.Row34R3.B4PassageModel
