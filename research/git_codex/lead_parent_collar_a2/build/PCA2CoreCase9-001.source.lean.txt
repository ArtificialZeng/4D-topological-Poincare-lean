import PCA2Boundary
import PCA2ReadoutLocalRegion

noncomputable section
set_option autoImplicit false
open Set Metric
namespace Poincare4D.ParentCollarLead.PCA2
open ThreeStageSmoothAtlas
open GlobalSelfPlumbing (normalRadius portRadius)
open DifferentialGeometry.Topology (loopCircle)

theorem core_local_formula {n : ℕ} {sign : Fin n → Bool} {k : Fin n}
    (C : PieceParameters sign k) (N : ℕ) (q : ℂ × ℂ)
    (hq : q ∈ parentSide (ExplicitFiniteGeneratorTubes.radius sign k) C.ε)
    (hc : q.1.im = 0 ∧ ‖q.2‖ ≤ ExplicitFiniteGeneratorTubes.radius sign k)
    (ht : q.1.re ∈ Icc (0 : ℝ) (1/2)) :
    ∃ hm : collarRealR (sign k) C.lam (toCollar q) ∈ KinkyPlumbing.closedCrossSet normalRadius portRadius,
      pieceMap C N q = localPoint sign k C.lam q hm := by
  obtain ⟨a,ha,hζ,he⟩ := pieceMap_trace C N q hq hc.1 hc.2
  have hb : (ExplicitFiniteGeneratorTubes.radius sign k/normalRadius) • (a.2 : ℂ) = q.2 := by
    rw [hζ,smul_smul,div_mul_div_cancel₀ (by norm_num [normalRadius]),
      div_self (ExplicitFiniteGeneratorTubes.radius_pos sign k).ne',one_smul]
  obtain ⟨h,hattach⟩ := localArcFormula sign (fun _ => N) k q.1.re ht a.2
  simp only [hb] at h hattach
  have hR : collarRealR (sign k) C.lam (toCollar q) = collarReal (sign k) ((q.1.re,q.2),0) := by
    rw [Poincare4D.RevPC.collarRealR_core (sign k) C.lam C.profile (toCollar q)
      (neg_nonneg.mpr hq.2) hc.2]
    simp only [toCollar,hc.1,neg_zero]
  have hm : collarRealR (sign k) C.lam (toCollar q) ∈ KinkyPlumbing.closedCrossSet normalRadius portRadius := by
    rw [hR]; exact h
  refine ⟨hm,?_⟩
  have ha0 : a = ((FiniteOuterCoordinates.circleCoordinate N).symm (q.1.re : loopCircle),a.2) := Prod.ext ha rfl
  rw [he,ha0,hattach]
  unfold localPoint
  congr 2
  exact Subtype.ext hR.symm

theorem core_outside_formula {n : ℕ} {sign : Fin n → Bool} {k : Fin n}
    (C : PieceParameters sign k) (N : ℕ) (q : ℂ × ℂ)
    (hq : q ∈ parentSide (ExplicitFiniteGeneratorTubes.radius sign k) C.ε)
    (hc : q.1.im = 0 ∧ ‖q.2‖ ≤ ExplicitFiniteGeneratorTubes.radius sign k)
    (ht : q.1.re ∈ Icc (1/2 : ℝ) 1) :
    ∃ o : FiniteKinkPorts.Outside n, ((o.1 : ℂ),(o.2 : ℂ)) = parentCoord sign k q ∧
      pieceMap C N q = FiniteKinkPlumbing.outsideInclusion sign o := by
  obtain ⟨a,ha,hζ,he⟩ := pieceMap_trace C N q hq hc.1 hc.2
  have hb : (ExplicitFiniteGeneratorTubes.radius sign k/normalRadius) • (a.2 : ℂ) = q.2 := by
    rw [hζ,smul_smul,div_mul_div_cancel₀ (by norm_num [normalRadius]),
      div_self (ExplicitFiniteGeneratorTubes.radius_pos sign k).ne',one_smul]
  obtain ⟨o,hattach,hcoord⟩ := outsideArcFormula_holds n sign (fun _ => N) k q.1.re ht a.2
  rw [hb] at hcoord
  have hq0 : ((q.1.re : ℂ),q.2) = q := by
    apply Prod.ext
    · apply Complex.ext <;> simp [hc.1]
    · rfl
  rw [hq0] at hcoord
  refine ⟨o,hcoord,?_⟩
  have ha0 : a = ((FiniteOuterCoordinates.circleCoordinate N).symm (q.1.re : loopCircle),a.2) := Prod.ext ha rfl
  rw [he,ha0,hattach]

/-- The full core/local case, for every sign, including the zero-depth annulus. -/
theorem core_ne_local {n : ℕ} {sign : Fin n → Bool} {k : Fin n}
    (C : PieceParameters sign k) (N : ℕ) (q q' : ℂ × ℂ)
    (hq : q ∈ parentSide (ExplicitFiniteGeneratorTubes.radius sign k) C.ε)
    (hq' : q' ∈ parentSide (ExplicitFiniteGeneratorTubes.radius sign k) C.ε)
    (ht : 0 ≤ q.1.re ∧ q.1.re < 1)
    (hc : q.1.im = 0 ∧ ‖q.2‖ ≤ ExplicitFiniteGeneratorTubes.radius sign k)
    (hc' : ¬(q'.1.im = 0 ∧ ‖q'.2‖ ≤ ExplicitFiniteGeneratorTubes.radius sign k))
    (hlo : C.η ≤ q'.1.re) (hhi : q'.1.re ≤ 1/2-C.η) :
    pieceMap C N q ≠ pieceMap C N q' := by
  intro heq
  have hd' := parent_noncore_depth C q' hq' hc'
  by_cases hl : q.1.re ≤ 1/2
  · obtain ⟨h,he⟩ := core_local_formula C N q hq hc ⟨ht.1,hl⟩
    obtain ⟨h',he'⟩ := pieceMap_local_formula C N q' hq' hd' hlo hhi
    have hs := (FiniteKinkPlumbing.isClosedEmbedding_localInclusion sign k).injective
      (he.symm.trans (heq.trans he'))
    have hr := congrArg (fun p => KinkyPlumbing.closedRealization (sign k)
      (by norm_num : normalRadius ≤ portRadius) p) hs
    rw [realization_symm,realization_symm] at hr
    have hh := congrArg (localAmbientReadout (sign k) C.lam) hr
    rw [localAmbientReadout_left C q hq,localAmbientReadout_left C q' hq'] at hh
    exact hc' (hh ▸ hc)
  · obtain ⟨o,_,he⟩ := core_outside_formula C N q hq hc ⟨(lt_of_not_ge hl).le,ht.2.le⟩
    exact pieceMap_local_ne_outside C N q' hq' hd' hlo hhi o (heq.symm.trans he)

/-- Boundary alone excludes every zero-depth/negative-depth pair of actual produced values. -/
theorem zero_ne_negative {n : ℕ} {sign : Fin n → Bool} {k : Fin n} {ε₀ : ℝ}
    (T : PreparedTube sign k ε₀) (N : ℕ) (q q' : ℂ × ℂ)
    (hq : q ∈ parentSide (ExplicitFiniteGeneratorTubes.radius sign k) T.coordinates.ε)
    (hq' : q' ∈ parentSide (ExplicitFiniteGeneratorTubes.radius sign k) T.coordinates.ε)
    (hz : q.1.im = 0) (hn : q'.1.im < 0) : pieceMap T.coordinates N q ≠ pieceMap T.coordinates N q' := by
  intro he
  have h := (pieceMap_boundary T N q hq).mpr hz
  rw [he] at h
  have hh := (pieceMap_boundary T N q' hq').mp h
  linarith

end Poincare4D.ParentCollarLead.PCA2
