import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage3CleanExternalMerge4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage3CleanRebase4D

set_option maxSynthPendingDepth 3

noncomputable section


/-! Restrict an actual clean Whitney state to a compact support avoiding
the fixed obstacle and every still-pending protected guide neighborhood.
This preserves its exact core and all external probes and is compatible
with the full-guide master, whose broad rectangles need not shrink. -/
noncomputable section
set_option autoImplicit false
namespace Poincare4DModern.Core
open Set Metric Topology Filter Function
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff

section
variable {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ,Euc4)) ∞ M]
  {m : ℤ} {rW rt : ℝ} {Φ : Euc4 → M} {Q : Set M}
  {n : ℕ} {surf : Fin n → Euc 2 → M} {dom : Fin n → Set (Euc 2)}
  (C : CleanWhitneyState m rW rt Φ Q surf dom)

/-- Choose every future perturbation's compact carrier inside an
arbitrarily prescribed open neighborhood of the full active core. -/
theorem CleanWhitneyState.exists_thin_support
    {L : Set M} (hL : IsClosed L)
    (hcore : ∀ p ∈ parabLens2D, C.coreMap p ∉ L) :
    ∃ a : ℝ, ∃ C' : CleanWhitneyState m a a Φ Q surf dom,
      0 < a ∧ a ≤ rt ∧ a < rW ∧
      C'.Ψ_W = C.Ψ_W ∧ C'.img_sub = C.Ψ_W '' Metric.cthickening a parabLens4D ∧
      IsCompact C'.img_sub ∧ C'.img_sub ⊆ C.img_sub ∧ Disjoint C'.img_sub L := by
  let U := Metric.thickening rW parabLens4D ∩ C.Ψ_W ⁻¹' Lᶜ
  have hU : IsOpen U :=
    C.sm.continuousOn.isOpen_inter_preimage Metric.isOpen_thickening hL.isOpen_compl
  have hLU : parabLens4D ⊆ U := by
    intro z hz
    refine ⟨Metric.self_subset_thickening C.rW_pos _ hz,?_⟩
    let p : Euc 2 := WithLp.toLp 2 ![z 1,z 2]
    have hp : p ∈ parabLens2D := ⟨hz.2.2.1,hz.2.2.2.1,hz.2.2.2.2⟩
    have he : (WithLp.toLp 2 ![(0:ℝ),p 0,p 1,0] : Euc4) = z := by
      ext i; fin_cases i <;> simp [p,hz.1,hz.2.1]
    have h := hcore p hp
    change C.Ψ_W (WithLp.toLp 2 ![(0:ℝ),p 0,p 1,0]) ∉ L at h
    rwa [he] at h
  obtain ⟨d,hd,hds⟩ := isCompact_parabLens4D.exists_thickening_subset_open hU hLU
  let a := min (d/2) (min (rW/2) rt)
  have ha : 0 < a := lt_min (half_pos hd) (lt_min (half_pos C.rW_pos) C.rtop_pos)
  have haD : a < d := (min_le_left _ _).trans_lt (half_lt_self hd)
  have haW : a < rW := ((min_le_right _ _).trans (min_le_left _ _)).trans_lt
    (half_lt_self C.rW_pos)
  have hat : a ≤ rt := (min_le_right _ _).trans (min_le_right _ _)
  have hclU : Metric.cthickening a parabLens4D ⊆ U :=
    (Metric.cthickening_subset_thickening' hd haD _).trans hds
  let T := C.Ψ_W '' Metric.cthickening a parabLens4D
  have hT : IsCompact T := isCompact_parabLens4D.cthickening.image_of_continuousOn
    (C.sm.continuousOn.mono fun z hz => (hclU hz).1)
  have hTsub : T ⊆ C.img_sub :=
    (Set.image_mono fun z hz => (hclU hz).1).trans C.img_in
  have hTdis : Disjoint T L := by
    rw [Set.disjoint_left]
    rintro z ⟨w,hw,rfl⟩ h
    exact (hclU hw).2 h
  let C' : CleanWhitneyState m a a Φ Q surf dom :=
    { rW_pos := ha
      rtop_pos := ha
      rtop_le := le_rfl
      rtop_lt := hat.trans_lt C.rtop_lt
      Ψ_W := C.Ψ_W
      sm := C.sm.mono (Metric.thickening_mono haW.le _)
      bij := fun z hz => C.bij z (Metric.thickening_mono haW.le _ hz)
      eq_top := fun z hz => C.eq_top z (Metric.thickening_mono hat _ hz)
      img_sub := T
      img_in := Set.image_mono (Metric.thickening_subset_cthickening _ _)
      disj_K := C.disj_K
      F_disj_int := fun p hp q h0 h1 => C.F_disj_int p hp q (by linarith) (by linarith)
      self_tr := C.self_tr
      dp_fin := C.dp_fin
      dp_int := C.dp_int
      ext_int := C.ext_int
      ext_dom_int := C.ext_dom_int
      ext_tr := C.ext_tr
      ext_fin := C.ext_fin
      ext_no_dp_on_W := C.ext_no_dp_on_W }
  exact ⟨a,C',ha,hat,haW,rfl,rfl,hT,hTsub,hTdis⟩

/-- The old moving G patch of sufficiently small source width already
lies in the chosen clean Whitney carrier. Together with the full master
image bound, this gives two-sided support for the actual source edit. -/
theorem CleanWhitneyState.old_G_guideRect_subset_support
    (q : Euc 2) (h1 : |q 1| ≤ 1+rt/8) (h0 : |q 0| ≤ rt/8) :
    Φ (parabSheetG q) ∈ C.img_sub := by
  have hq : (WithLp.toLp 2 ![q 0,q 1] : Euc 2) = q := by ext i; fin_cases i <;> rfl
  have hmem : parabSheetG q ∈ Metric.thickening rt parabLensBdry4D := by
    rw [← hq]
    exact stage3_parabSheetG_mem_bdryThickening C.rtop_pos (by linarith [C.rtop_lt]) _ _ h1 h0
  have hFix : topTwistDiffeo m (parabSheetG q) = parabSheetG q := by
    rw [← hq,topTwistDiffeo_fixes_parabSheetG]
  have hbdry : parabLensBdry4D ⊆ parabLens4D := by
    rintro z ⟨h0,h3,hs,hlo|hhi⟩
    · have hsq : z 1^2 ≤ 1 := by rw [← sq_abs]; nlinarith [abs_nonneg (z 1)]
      exact ⟨h0,h3,hs,hlo.ge,by rw [hlo]; linarith⟩
    · have hsq : z 1^2 ≤ 1 := by rw [← sq_abs]; nlinarith [abs_nonneg (z 1)]
      exact ⟨h0,h3,hs,by rw [hhi]; linarith,hhi.le⟩
  have hmemW : parabSheetG q ∈ Metric.thickening rW parabLens4D :=
    Metric.thickening_mono C.rtop_le _ (Metric.thickening_subset_of_subset rt hbdry hmem)
  have he := C.eq_top _ hmem
  rw [hFix] at he
  rw [← he]
  exact C.img_in ⟨parabSheetG q,hmemW,rfl⟩

end
#print axioms CleanWhitneyState.exists_thin_support
#print axioms CleanWhitneyState.old_G_guideRect_subset_support
end Poincare4DModern.Core
