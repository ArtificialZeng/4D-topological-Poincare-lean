import RGCFlatDiskHelpers
import RGCConsumerTheorems
import RGXActual

/-!
# T3 (Part 1): Non-Degenerate Explicit-Atlas Inhabitant of `BetaPresentationR4`

Constructs an explicit non-degenerate `BetaPresentationR4 (ActualStableStage.definingData T hT)`
for every nonterminal `T` with embedded open collar, disjoint flat 2-disks, and nonempty
`Unexplored`, `support`, and `Interior`.
-/

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false
open Set Metric Topology
open scoped ContinuousMap
namespace Poincare4D.ActualBetaDesignR4
open FiniteBranchingPlumbingTower PlacementContractR3 PlacementContractR4
open CoreCassonTarget (NoTerminalVertices rootKinks)
open GlobalSelfPlumbing (normalRadius)
open CorrectedPresentation (rawRetained actualRetainedHomeomorph isOpen_retained
  finiteModel_not_mem_limit quotient_singleton_off_limit)
open ActualStableStage (definingData)
open BingShrinking (E4)
section ExplicitWitness
variable (T : LevelTree) (hT : NoTerminalVertices T)

private lemma exists_limit_avoiding_cut :
    ∃ cut₀ : ℝ, 0 < cut₀ ∧ cut₀ < FiniteKinkPorts.outerRadius (rootKinks T) ∧
      ∀ z : FullHandle T, cut₀ ≤ ‖(z.1 : ℂ)‖ → z ∉ (definingData T hT).limitSet := by
  classical
  let D := definingData T hT
  have hpos := FiniteKinkPorts.outerRadius_pos (rootKinks T)
  have hclosed : IsClosed D.limitSet :=
    isClosed_iInter fun n => isClosed_iUnion_of_finite fun v => (D.compact n v).isClosed
  by_cases hn : D.limitSet.Nonempty
  · obtain ⟨z, hz, hm⟩ := hclosed.isCompact.exists_isMaxOn hn
      (show ContinuousOn (fun z : FullHandle T => ‖(z.1 : ℂ)‖) _ by fun_prop)
    have hlt : ‖(z.1 : ℂ)‖ < FiniteKinkPorts.outerRadius (rootKinks T) := by
      refine lt_of_le_of_ne (mem_closedBall_zero_iff.mp z.1.property) fun he => ?_
      let a : RootTorus T := (⟨z.1.val, mem_sphere_zero_iff_norm.mpr he⟩, z.2)
      have hroot : (D.finiteModel 0 (rootMark T 0 a)).val = z := D.finite_root 0 a
      exact finiteModel_not_mem_limit D 0 (rootMark T 0 a) (hroot.symm ▸ hz)
    obtain ⟨b, hb, hbR⟩ := exists_between (max_lt hpos hlt)
    refine ⟨b, (le_max_left _ _).trans_lt hb, hbR, fun x hx hxl => ?_⟩
    exact not_lt_of_ge (hx.trans (hm hxl)) ((le_max_right _ _).trans_lt hb)
  · refine ⟨_, half_pos hpos, half_lt_self hpos, fun z _ hzl => hn ⟨z, hzl⟩⟩

private def cut₀ : ℝ := Classical.choose (exists_limit_avoiding_cut T hT)
private lemma cut₀_spec :
    0 < cut₀ T hT ∧ cut₀ T hT < FiniteKinkPorts.outerRadius (rootKinks T) ∧
      ∀ z : FullHandle T, cut₀ T hT ≤ ‖(z.1 : ℂ)‖ → z ∉ (definingData T hT).limitSet :=
  Classical.choose_spec (exists_limit_avoiding_cut T hT)
private def betaCut : ℝ := (cut₀ T hT + FiniteKinkPorts.outerRadius (rootKinks T)) / 2
private lemma betaCut_bounds :
    0 < cut₀ T hT ∧ cut₀ T hT < betaCut T hT ∧
      betaCut T hT < FiniteKinkPorts.outerRadius (rootKinks T) := by
  have h := cut₀_spec T hT
  exact ⟨h.1, by dsimp [betaCut]; linarith [h.2.1], by dsimp [betaCut]; linarith [h.2.1]⟩
private def diskDelta : ℝ :=
  min ((FiniteKinkPorts.outerRadius (rootKinks T) - betaCut T hT) / 4) (normalRadius / 2)
private lemma diskDelta_pos : 0 < diskDelta T hT :=
  lt_min (by linarith [(betaCut_bounds T hT).2.2]) (by norm_num [normalRadius])
private def diskCenter (n : ℕ) : ℂ :=
  (((betaCut T hT + FiniteKinkPorts.outerRadius (rootKinks T)) / 2 +
    diskDelta T hT / (n + 2 : ℝ) : ℝ) : ℂ)
private def diskRad (n : ℕ) : ℝ := diskDelta T hT / (4 * (n + 2 : ℝ) ^ 2)
private lemma diskRad_pos (n : ℕ) : 0 < diskRad T hT n := by
  have hδ := diskDelta_pos T hT; dsimp [diskRad]; positivity
private def rawChartCC (n : ℕ) (v : E4) : ℂ × ℂ :=
  affineCC (diskCenter T hT n) (diskRad T hT n) (diskRad_pos T hT n) (e4ToCC (squashE4 v).val)
private lemma rawChartCC_openEmb (n : ℕ) : IsOpenEmbedding (rawChartCC T hT n) :=
  ((affineCC _ _ _).isOpenEmbedding.comp e4ToCC.isOpenEmbedding).comp
    (isOpen_ball.isOpenEmbedding_subtypeVal.comp squashE4.isOpenEmbedding)

private lemma rawChartCC_bounds (n : ℕ) (v : E4) :
    betaCut T hT < ‖(rawChartCC T hT n v).1‖ ∧
    ‖(rawChartCC T hT n v).1‖ < FiniteKinkPorts.outerRadius (rootKinks T) ∧
    ‖(rawChartCC T hT n v).2‖ < normalRadius ∧
    ‖(rawChartCC T hT n v).1 - diskCenter T hT n‖ < diskRad T hT n := by
  have hR := (betaCut_bounds T hT).2.2
  have hδp := diskDelta_pos T hT
  have hδ1 : diskDelta T hT ≤ (FiniteKinkPorts.outerRadius (rootKinks T) - betaCut T hT) / 4 :=
    min_le_left _ _
  have hδ2 : diskDelta T hT ≤ normalRadius / 2 := min_le_right _ _
  have hρp := diskRad_pos T hT n
  have hsv : ‖(squashE4 v).val‖ < 1 := mem_ball_zero_iff.mp (squashE4 v).property
  have hf1 : ‖(e4ToCC (squashE4 v).val).1‖ < 1 := (e4ToCC_norm_fst_le _).trans_lt hsv
  have hf2 : ‖(e4ToCC (squashE4 v).val).2‖ < 1 := (e4ToCC_norm_snd_le _).trans_lt hsv
  have hdiff : ‖(rawChartCC T hT n v).1 - diskCenter T hT n‖ < diskRad T hT n := by
    have he : (rawChartCC T hT n v).1 - diskCenter T hT n =
        (diskRad T hT n : ℂ) * (e4ToCC (squashE4 v).val).1 := by
      simp [rawChartCC, affineCC]
    rw [he, norm_mul, Complex.norm_real, Real.norm_of_nonneg hρp.le]; nlinarith
  have hn2 : (2 : ℝ) ≤ (n + 2 : ℝ) := by exact_mod_cast Nat.le_add_left 2 n
  have hρle : diskRad T hT n ≤ diskDelta T hT / 16 :=
    div_le_div_of_nonneg_left hδp.le (by positivity) (by nlinarith)
  have hcle : diskDelta T hT / (n + 2 : ℝ) ≤ diskDelta T hT / 2 :=
    div_le_div_of_nonneg_left hδp.le (by positivity) hn2
  have hcpos : 0 < diskDelta T hT / (n + 2 : ℝ) := by positivity
  have hcnorm : ‖diskCenter T hT n‖ =
      (betaCut T hT + FiniteKinkPorts.outerRadius (rootKinks T)) / 2 +
        diskDelta T hT / (n + 2 : ℝ) := by
    rw [diskCenter, Complex.norm_real,
      Real.norm_of_nonneg (by linarith [(betaCut_bounds T hT).1, (betaCut_bounds T hT).2.1])]
  have hlo : ‖diskCenter T hT n‖ - ‖(rawChartCC T hT n v).1 - diskCenter T hT n‖ ≤
      ‖(rawChartCC T hT n v).1‖ := by
    have := norm_sub_norm_le (diskCenter T hT n) (rawChartCC T hT n v).1
    rw [norm_sub_rev] at this; linarith
  have hhi : ‖(rawChartCC T hT n v).1‖ ≤
      ‖diskCenter T hT n‖ + ‖(rawChartCC T hT n v).1 - diskCenter T hT n‖ := by
    have := norm_add_le (diskCenter T hT n) ((rawChartCC T hT n v).1 - diskCenter T hT n)
    simpa [add_sub_cancel] using this
  have h2 : ‖(rawChartCC T hT n v).2‖ < normalRadius := by
    change ‖(diskRad T hT n : ℂ) * (e4ToCC (squashE4 v).val).2‖ < normalRadius
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hρp.le]
    have hlt : diskRad T hT n * ‖(e4ToCC (squashE4 v).val).2‖ < diskRad T hT n := by
      simpa using mul_lt_mul_of_pos_left hf2 hρp
    have hlt1 : diskDelta T hT / 16 < diskDelta T hT := div_lt_self hδp (by norm_num)
    have hlt2 : normalRadius / 2 < normalRadius := half_lt_self (by norm_num [normalRadius])
    exact hlt.trans (hρle.trans_lt (hlt1.trans (hδ2.trans_lt hlt2)))
  exact ⟨by linarith, by linarith, h2, hdiff⟩

private def diskChartRet (n : ℕ) (v : E4) : (definingData T hT).Retained :=
  let hb := rawChartCC_bounds T hT n v
  let z : FullHandle T :=
    (⟨(rawChartCC T hT n v).1, mem_closedBall_zero_iff.mpr hb.2.1.le⟩,
     ⟨(rawChartCC T hT n v).2, mem_closedBall_zero_iff.mpr hb.2.2.1.le⟩)
  actualRetainedHomeomorph (definingData T hT) rfl ⟨z, by
    rintro (hrim | hlim)
    · exact hb.2.2.1.ne hrim
    · exact (cut₀_spec T hT).2.2 z ((betaCut_bounds T hT).2.1.le.trans hb.1.le) hlim⟩

private lemma diskChartRet_openEmb (n : ℕ) : IsOpenEmbedding (diskChartRet T hT n) := by
  let g : (definingData T hT).Retained → ℂ × ℂ :=
    fun y => let w := (actualRetainedHomeomorph (definingData T hT) rfl).symm y
      ((w.val.1 : ℂ), (w.val.2 : ℂ))
  have hg : IsEmbedding g :=
    ((IsEmbedding.subtypeVal.prodMap IsEmbedding.subtypeVal).comp IsEmbedding.subtypeVal).comp
      (actualRetainedHomeomorph (definingData T hT) rfl).symm.isEmbedding
  have hcomp : g ∘ diskChartRet T hT n = rawChartCC T hT n := by funext v; simp [g, diskChartRet]
  exact isOpenEmbedding_of_comp_embedding hg (hcomp ▸ rawChartCC_openEmb T hT n)

private def excludedOpen : Set (rawRetained (definingData T hT)) :=
  {z | cut₀ T hT < ‖(z.val.1 : ℂ)‖ ∧ ‖(z.val.1 : ℂ)‖ < betaCut T hT}
private def excludedK : Set (definingData T hT).K :=
  Subtype.val '' (actualRetainedHomeomorph (definingData T hT) rfl '' excludedOpen T hT)
private lemma isOpen_excludedK : IsOpen (excludedK T hT) := by
  have ho : IsOpen (excludedOpen T hT) :=
    (isOpen_lt continuous_const (continuous_norm.comp
      (continuous_subtype_val.comp (continuous_fst.comp continuous_subtype_val)))).inter
    (isOpen_lt (continuous_norm.comp
      (continuous_subtype_val.comp (continuous_fst.comp continuous_subtype_val))) continuous_const)
  exact (isOpen_retained (definingData T hT) rfl).isOpenMap_subtype_val _
    ((actualRetainedHomeomorph (definingData T hT) rfl).isOpenMap _ ho)

private lemma diskCenter_sep {a b : ℕ} (hab : a < b) :
    diskRad T hT a + diskRad T hT b ≤ ‖diskCenter T hT a - diskCenter T hT b‖ := by
  have hδ := diskDelta_pos T hT
  have ha : (0 : ℝ) < (a + 2 : ℝ) := by positivity
  have hb : (a + 3 : ℝ) ≤ (b + 2 : ℝ) := by exact_mod_cast (by omega : a + 3 ≤ b + 2)
  have hdiff : ‖diskCenter T hT a - diskCenter T hT b‖ =
      diskDelta T hT / (a + 2 : ℝ) - diskDelta T hT / (b + 2 : ℝ) := by
    have he : diskCenter T hT a - diskCenter T hT b =
        ((diskDelta T hT / (a + 2 : ℝ) - diskDelta T hT / (b + 2 : ℝ) : ℝ) : ℂ) := by
      simp [diskCenter, Complex.ofReal_sub, Complex.ofReal_add]
    rw [he, Complex.norm_real, Real.norm_of_nonneg]
    exact sub_nonneg.mpr (div_le_div_of_nonneg_left hδ.le ha (by linarith))
  rw [hdiff]
  have h1' : diskDelta T hT / (b + 2 : ℝ) ≤ diskDelta T hT / (a + 3 : ℝ) :=
    div_le_div_of_nonneg_left hδ.le (by positivity) hb
  have h2' : diskDelta T hT / (a + 2 : ℝ) - diskDelta T hT / (a + 3 : ℝ) =
      diskDelta T hT / ((a + 2 : ℝ) * (a + 3 : ℝ)) := by field_simp; ring
  have hr : diskRad T hT b ≤ diskRad T hT a :=
    div_le_div_of_nonneg_left hδ.le (by positivity) (by nlinarith)
  have h2r : 2 * diskRad T hT a = diskDelta T hT / (2 * (a + 2 : ℝ) ^ 2) := by
    dsimp [diskRad]; field_simp; ring
  have hcmp : diskDelta T hT / (2 * (a + 2 : ℝ) ^ 2) ≤
      diskDelta T hT / ((a + 2 : ℝ) * (a + 3 : ℝ)) :=
    div_le_div_of_nonneg_left hδ.le (by positivity) (by nlinarith)
  linarith

private def collarRaw (x : ThreadingContract.OpenCollar T (betaCut T hT)) :
    rawRetained (definingData T hT) :=
  ⟨(x.val.1, ⟨x.val.2.val, ball_subset_closedBall x.val.2.property⟩), by
    rintro (hrim | hlim)
    · exact (mem_ball_zero_iff.mp x.val.2.property).ne hrim
    · exact (cut₀_spec T hT).2.2 _ ((betaCut_bounds T hT).2.1.le.trans x.property.le) hlim⟩

private lemma collarRaw_continuous : Continuous (collarRaw T hT) :=
  (show Continuous (fun x : ThreadingContract.OpenCollar T (betaCut T hT) =>
    ((x.val.1, ⟨x.val.2.val, ball_subset_closedBall x.val.2.property⟩) : FullHandle T)) from
      (continuous_fst.comp continuous_subtype_val).prodMk
        ((continuous_subtype_val.comp (continuous_snd.comp continuous_subtype_val)).subtype_mk _)).subtype_mk
    (fun x => (collarRaw T hT x).property)

/-- Explicit non-degenerate inhabitant of `BetaPresentationR4 (ActualStableStage.definingData T hT)`. -/
def actualBetaPresentationR4 : BetaPresentationR4 (definingData T hT) where
  design := (excludedK T hT)ᶜ
  design_closed := (isOpen_excludedK T hT).isClosed_compl
  frontier_in_design := by rintro x hx ⟨y, _, rfl⟩; exact y.property hx
  negative_in_design := by
    rintro _ ⟨a, rfl⟩ ⟨_, ⟨z, hz, rfl⟩, he⟩
    have hzx := (quotient_singleton_off_limit (definingData T hT) rfl
      (fun hl => z.property (Or.inr hl)) (standardMark _ a)).mp he.symm
    have hnorm : ‖(z.val.1 : ℂ)‖ = FiniteKinkPorts.outerRadius (rootKinks T) := by
      rw [← hzx]; exact mem_sphere_zero_iff_norm.mp a.1.property
    linarith [hz.2, (betaCut_bounds T hT).2.2]
  disk n := ⟨fun x => diskChartRet T hT n (planeEmb x),
    (diskChartRet_openEmb T hT n).continuous.comp planeEmb_continuous⟩
  disk_embedding n := (diskChartRet_openEmb T hT n).isEmbedding.comp planeEmb_embedding
  disk_flat n := ⟨diskChartRet T hT n, diskChartRet_openEmb T hT n, by
    rw [← planeEmb_range, ← Set.range_comp]; rfl⟩
  disk_disjoint := by
    intro n m hnm
    refine Set.disjoint_left.mpr ?_
    rintro _ ⟨x, rfl⟩ ⟨y, hxy⟩
    have hcc1 : (rawChartCC T hT n (planeEmb x)).1 = (rawChartCC T hT m (planeEmb y)).1 :=
      congrArg (fun w => (w.val.1 : ℂ))
        ((actualRetainedHomeomorph (definingData T hT) rfl).injective hxy.symm)
    have h1 := (rawChartCC_bounds T hT n (planeEmb x)).2.2.2
    have h2 := (rawChartCC_bounds T hT m (planeEmb y)).2.2.2
    have htri : ‖diskCenter T hT n - diskCenter T hT m‖ < diskRad T hT n + diskRad T hT m := by
      have he : diskCenter T hT n - diskCenter T hT m =
          (diskCenter T hT n - (rawChartCC T hT n (planeEmb x)).1) +
            ((rawChartCC T hT m (planeEmb y)).1 - diskCenter T hT m) := by rw [hcc1]; ring
      rw [he]
      exact (norm_add_le _ _).trans_lt (add_lt_add (by rwa [norm_sub_rev]) h2)
    rcases lt_or_gt_of_ne hnm with h | h
    · linarith [diskCenter_sep T hT h]
    · rw [norm_sub_rev] at htri; linarith [diskCenter_sep T hT h]
  disk_in_design n x := by
    rintro ⟨_, ⟨z, hz, rfl⟩, he⟩
    have hinj := (actualRetainedHomeomorph (definingData T hT) rfl).injective (Subtype.ext he.symm)
    have hnorm : ‖(rawChartCC T hT n (planeEmb x)).1‖ = ‖(z.val.1 : ℂ)‖ :=
      congrArg (fun w => ‖(w.val.1 : ℂ)‖) hinj
    linarith [(rawChartCC_bounds T hT n (planeEmb x)).1, hz.2]
  cut := betaCut T hT
  cut_pos := (betaCut_bounds T hT).1.trans (betaCut_bounds T hT).2.1
  cut_lt := (betaCut_bounds T hT).2.2
  collar := ⟨fun x => actualRetainedHomeomorph (definingData T hT) rfl (collarRaw T hT x),
    (actualRetainedHomeomorph (definingData T hT) rfl).continuous.comp (collarRaw_continuous T hT)⟩
  collar_embedding := by
    refine (actualRetainedHomeomorph (definingData T hT) rfl).isEmbedding.comp ?_
    apply IsEmbedding.of_comp (g := fun z : rawRetained (definingData T hT) =>
      ((z.val.1 : ℂ), (z.val.2 : ℂ))) (collarRaw_continuous T hT) (by fun_prop)
    have hopen : IsEmbedding (fun z : ThreadingContract.OpenHandle T => ((z.1 : ℂ), (z.2 : ℂ))) :=
      IsEmbedding.subtypeVal.prodMap IsEmbedding.subtypeVal
    exact hopen.comp IsEmbedding.subtypeVal
  collar_root a x hx := by
    change (definingData T hT).q (x.val.1, ⟨x.val.2.val, _⟩) =
      (definingData T hT).q (standardMark _ (fullParameter _ a))
    congr 1; apply Prod.ext
    · exact congrArg (fun z : ThreadingContract.OpenHandle T => z.1) hx
    · apply Subtype.ext; exact congrArg (fun z : ThreadingContract.OpenHandle T => (z.2 : ℂ)) hx
  collar_in_design x := by
    rintro ⟨_, ⟨z, hz, rfl⟩, he⟩
    have hinj := (actualRetainedHomeomorph (definingData T hT) rfl).injective (Subtype.ext he.symm)
    have hnorm : ‖(x.val.1 : ℂ)‖ = ‖(z.val.1 : ℂ)‖ :=
      congrArg (fun w => ‖(w.val.1 : ℂ)‖) hinj
    have hx : betaCut T hT < ‖(x.val.1 : ℂ)‖ := x.property
    linarith [hx, hz.2]

theorem nonempty_betaPresentationR4_explicit :
    Nonempty (BetaPresentationR4 (definingData T hT)) := ⟨actualBetaPresentationR4 T hT⟩

theorem actualBetaPresentationR4_unexplored_nonempty :
    (actualBetaPresentationR4 T hT).Unexplored.Nonempty := by
  have hb := betaCut_bounds T hT
  let rmid := (cut₀ T hT + betaCut T hT) / 2
  have hrpos : 0 < rmid := by dsimp [rmid]; linarith [hb.1, hb.2.1]
  have hnorm : ‖(rmid : ℂ)‖ = rmid := by rw [Complex.norm_real, Real.norm_of_nonneg hrpos.le]
  let z : FullHandle T :=
    (⟨(rmid : ℂ), mem_closedBall_zero_iff.mpr (by rw [hnorm]; dsimp [rmid]; linarith [hb.2.1, hb.2.2])⟩,
     ⟨0, mem_closedBall_self (by norm_num [normalRadius])⟩)
  let zr : rawRetained (definingData T hT) := ⟨z, by
    rintro (hrim | hlim)
    · simp [z, normalRadius] at hrim
    · exact (cut₀_spec T hT).2.2 z (by change cut₀ T hT ≤ ‖(rmid : ℂ)‖; rw [hnorm]; dsimp [rmid]; linarith [hb.2.1]) hlim⟩
  refine ⟨actualRetainedHomeomorph (definingData T hT) rfl zr, fun h => ?_⟩
  have hn : (actualRetainedHomeomorph (definingData T hT) rfl zr).val ∉ excludedK T hT := h
  exact hn ⟨_, ⟨zr, ⟨by change cut₀ T hT < ‖(rmid : ℂ)‖; rw [hnorm]; dsimp [rmid]; linarith [hb.2.1],
    by change ‖(rmid : ℂ)‖ < betaCut T hT; rw [hnorm]; dsimp [rmid]; linarith [hb.2.1]⟩, rfl⟩, rfl⟩

theorem actualBetaPresentationR4_support_nonempty :
    (actualBetaPresentationR4 T hT).support.Nonempty :=
  ⟨(actualBetaPresentationR4 T hT).disk 0 ⟨0, mem_closedBall_self zero_le_one⟩,
    Or.inr (mem_iUnion.mpr ⟨0, mem_range_self _⟩)⟩

theorem actualBetaPresentationR4_interior_nonempty :
    (actualBetaPresentationR4 T hT).Interior.Nonempty := by
  obtain ⟨x, hx⟩ := actualBetaPresentationR4_unexplored_nonempty T hT
  refine ⟨x, fun hneg => ?_⟩
  obtain ⟨a, ha⟩ := hneg
  exact hx ((actualBetaPresentationR4 T hT).negative_in_design ⟨fullParameter _ a, ha⟩)

end ExplicitWitness
end Poincare4D.ActualBetaDesignR4
