import PCA2CoreReduce10

noncomputable section
set_option autoImplicit false
open Set Topology Metric
namespace Poincare4D.ParentCollarLead.PCA2
open ThreeStageSmoothAtlas
open GlobalSelfPlumbing (normalRadius portRadius Ambient)

private def depthColumn (q : ℂ × ℂ) (t : ℝ) : ℂ × ℂ :=
  (⟨q.1.re,-t⟩, q.2)

private theorem depthColumn_zero (q : ℂ × ℂ) (h : q.1.im = 0) : depthColumn q 0 = q := by
  exact Prod.ext (Complex.ext rfl (by simpa [depthColumn] using h.symm)) rfl

private theorem depthColumn_parent {n : ℕ} {sign : Fin n → Bool} {k : Fin n} {ε₀ : ℝ}
    (T : PreparedTube sign k ε₀) (q : ℂ × ℂ) (hq : ParentCond T q) (t : ℝ)
    (ht : 0 ≤ t) (hε : t < T.coordinates.ε) : ParentCond T (depthColumn q t) := by
  exact ⟨⟨by simpa [depthColumn,abs_of_nonneg ht] using hε,hq.1.2.1,Or.inl (neg_nonpos.mpr ht)⟩,
    neg_nonpos.mpr ht⟩

/-- On a sufficiently shallow closed-disk column in a strict cone phase, the actual map
is the old local collar in the local inclusion. -/
private theorem core_column_cone {n : ℕ} {sign : Fin n → Bool} {k : Fin n} {ε₀ : ℝ}
    (T : PreparedTube sign k ε₀) (N : ℕ) (j : Bool) (p : ℂ × ℂ)
    (hp : ParentCond T p) (hn : p.1.im < 0) (hζ : ‖p.2‖ ≤ ExplicitFiniteGeneratorTubes.radius sign k)
    (hs : ConeCond T j p) (hpos : 0 < jSide j*(p.1.re-jTau j))
    (hd : -p.1.im ≤ 2*(jSide j*(p.1.re-jTau j))) :
    ∃ hm : crossParent (sign k) p ∈ KinkyPlumbing.closedCrossSet normalRadius portRadius,
      pieceMap T.coordinates N p = FiniteKinkPlumbing.localInclusion sign k ((homeo sign k).symm ⟨_,hm⟩) := by
  let C := T.coordinates
  obtain ⟨hm,h⟩ := pieceMap_cone_formula C N j p hp
    (parent_noncore_depth C p hp (fun he => hn.ne he.1)) hs.1 hs.2
  let y := jPolarR2 (sign k) j C.lam C.η p
  let P : cReg (k,j) := ⟨jDisk (sign k) (FiniteKinkPorts.center (k,j)) y,hm⟩
  have hy : y = jLocal (sign k) j p := by
    change jPolarR2 (sign k) j C.lam C.η p = _
    rw [jPolarR2_core (sign k) j C.lam C.profile C.η p hp.2 hζ]
    unfold jPolarC
    rw [jWC_loc j hpos hd,zero_smul,add_zero]
  have hB : 0 < y.1.re :=
    (by norm_num [normalRadius] : (0 : ℝ) < normalRadius).trans
      (cone_angles_produced T j p hp hs.1 hs.2).1
  have hdP : dist (P : Ambient).1 (FiniteKinkPorts.center (k,j)) ≤ portRadius := by
    simpa [P,jDisk,dist_eq_norm,Real.norm_eq_abs,norm_expI,abs_of_pos hB] using
      (cone_base_port T j p hp hs).1
  have hpatch : patchCoord sign (k,j) P = crossParent (sign k) p := by
    change patchCoord sign (k,j) (jDisk (sign k) (FiniteKinkPorts.center (k,j)) y) = _
    rw [hy,patchCoord_jLocal]
  have hmem := patchCoord_mem_le sign (k,j) P.2.2.2 hdP
  refine ⟨hpatch ▸ hmem,?_⟩
  change pieceMap C N p = _
  rw [show pieceMap C N p = cdisk sign (k,j) P from h, cdisk_le sign (k,j) P hdP]
  congr 2
  exact Subtype.ext hpatch

private theorem core_column_formula {n : ℕ} {sign : Fin n → Bool} {k : Fin n} {ε₀ : ℝ}
    (T : PreparedTube sign k ε₀) (N : ℕ) (p : ℂ × ℂ)
    (hp : ParentCond T p) (hζ : ‖p.2‖ ≤ ExplicitFiniteGeneratorTubes.radius sign k)
    (ht : p.1.re ∈ Ioo (0 : ℝ) (1/2))
    (hd₁ : -p.1.im ≤ 2*p.1.re) (hd₂ : -p.1.im ≤ 2*(1/2-p.1.re)) :
    ∃ hm : crossParent (sign k) p ∈ KinkyPlumbing.closedCrossSet normalRadius portRadius,
      pieceMap T.coordinates N p = FiniteKinkPlumbing.localInclusion sign k ((homeo sign k).symm ⟨_,hm⟩) := by
  let C := T.coordinates
  have hR : collarRealR (sign k) C.lam (toCollar p) = crossParent (sign k) p :=
    RevPC.collarRealR_core (sign k) C.lam C.profile (toCollar p) (neg_nonneg.mpr hp.2) hζ
  have conv (hm : collarRealR (sign k) C.lam (toCollar p) ∈
      KinkyPlumbing.closedCrossSet normalRadius portRadius)
      (hf : pieceMap C N p = localPoint sign k C.lam p hm) :
      ∃ h : crossParent (sign k) p ∈ KinkyPlumbing.closedCrossSet normalRadius portRadius,
        pieceMap C N p = FiniteKinkPlumbing.localInclusion sign k ((homeo sign k).symm ⟨_,h⟩) := by
    refine ⟨hR ▸ hm,?_⟩
    rw [hf]
    unfold localPoint
    congr 2
    exact Subtype.ext hR
  rcases lt_or_eq_of_le (show p.1.im ≤ 0 from hp.2) with hn | hz
  · by_cases hl : p.1.re < C.η
    · apply core_column_cone T N false p hp hn hζ
      · simpa [ConeCond,jSide,jTau] using And.intro ht.1.le hl
      · simpa [jSide,jTau] using ht.1
      · simpa [jSide,jTau] using hd₁
    · by_cases hr : p.1.re ≤ 1/2-C.η
      · obtain ⟨hm,hf⟩ := pieceMap_local_formula C N p hp
          (parent_noncore_depth C p hp (fun h => hn.ne h.1)) (le_of_not_gt hl) hr
        exact conv hm hf
      · apply core_column_cone T N true p hp hn hζ
        · simp only [ConeCond,jSide,jTau,ite_true,neg_one_mul]
          constructor <;> linarith [ht.2]
        · simp only [jSide,jTau,ite_true,neg_one_mul]
          linarith [ht.2]
        · simpa only [jSide,jTau,ite_true,neg_one_mul,neg_sub] using hd₂
  · obtain ⟨hm,hf⟩ := core_local_formula C N p hp ⟨hz,hζ⟩ ⟨ht.1.le,ht.2.le⟩
    exact conv hm hf

/-- The image of a local-interior core point is in the closure of the images of actual
negative-depth parent-side points over the closed normal disk, with the same phase. -/
theorem core_mem_closure_negative_column {n : ℕ} {sign : Fin n → Bool} {k : Fin n} {ε₀ : ℝ}
    (T : PreparedTube sign k ε₀) (N : ℕ) (q : ℂ × ℂ)
    (hq : ParentCond T q) (hc : CoreCond sign k q) (ht : q.1.re ∈ Ioo (0 : ℝ) (1/2)) :
    pieceMap T.coordinates N q ∈ closure (pieceMap T.coordinates N ''
      {p | ParentCond T p ∧ p.1.re = q.1.re ∧ p.1.im < 0 ∧
        ‖p.2‖ ≤ ExplicitFiniteGeneratorTubes.radius sign k}) := by
  let b := min T.coordinates.ε (min q.1.re (1/2-q.1.re)) / 2
  have hb : 0 < b := half_pos (lt_min T.coordinates.ε_pos (lt_min ht.1 (sub_pos.mpr ht.2)))
  have hb₁ : b ≤ T.coordinates.ε / 2 := div_le_div_of_nonneg_right (min_le_left _ _) (by norm_num)
  have hb₂ : b ≤ q.1.re / 2 := div_le_div_of_nonneg_right
    ((min_le_right _ _).trans (min_le_left _ _)) (by norm_num)
  have hb₃ : b ≤ (1/2-q.1.re) / 2 := div_le_div_of_nonneg_right
    ((min_le_right _ _).trans (min_le_right _ _)) (by norm_num)
  have hpar (t : ℝ) (h : t ∈ Icc 0 b) : ParentCond T (depthColumn q t) :=
    depthColumn_parent T q hq t h.1 (by linarith [h.2,T.coordinates.ε_pos])
  have hform (t : ℝ) (h : t ∈ Icc 0 b) :
      ∃ hm : crossParent (sign k) (depthColumn q t) ∈
        KinkyPlumbing.closedCrossSet normalRadius portRadius,
        pieceMap T.coordinates N (depthColumn q t) =
          FiniteKinkPlumbing.localInclusion sign k ((homeo sign k).symm ⟨_,hm⟩) := by
    apply core_column_formula T N _ (hpar t h) hc.2 ht
    · change - -t ≤ _
      change - -t ≤ 2*q.1.re
      linarith [h.2,ht.1]
    · change - -t ≤ 2*(1/2-q.1.re)
      linarith [h.2,ht.2]
  have hcont : ContinuousOn (fun t => pieceMap T.coordinates N (depthColumn q t)) (Icc 0 b) := by
    rw [continuousOn_iff_continuous_domRestrict]
    let z (t : Icc (0 : ℝ) b) : KinkyPlumbing.closedCrossSet normalRadius portRadius :=
      ⟨crossParent (sign k) (depthColumn q t), (hform t t.2).choose⟩
    have hz : Continuous z := by
      apply Continuous.subtype_mk (p := fun v => v ∈ KinkyPlumbing.closedCrossSet normalRadius portRadius)
      change Continuous (fun t : Icc (0 : ℝ) b => collarReal (sign k) ((q.1.re,q.2), - - (t : ℝ)))
      exact (continuous_collarReal _).comp (continuous_const.prodMk continuous_subtype_val.neg.neg)
    have he : (Icc (0 : ℝ) b).domRestrict (fun t => pieceMap T.coordinates N (depthColumn q t)) =
        fun t => FiniteKinkPlumbing.localInclusion sign k ((homeo sign k).symm (z t)) := by
      funext t
      exact (hform t t.2).choose_spec
    rw [he]
    exact ((FiniteKinkPlumbing.isClosedEmbedding_localInclusion sign k).continuous.comp
      (homeo sign k).symm.continuous).comp hz
  let f := fun t => pieceMap T.coordinates N (depthColumn q t)
  have hcl : closure (Ioo (0 : ℝ) b) = Icc 0 b := closure_Ioo hb.ne
  have hc0 : (0 : ℝ) ∈ closure (Ioo 0 b) := hcl ▸ ⟨le_rfl,hb.le⟩
  have him : f 0 ∈ closure (f '' Ioo 0 b) :=
    ContinuousOn.image_closure (hcl.symm ▸ hcont) (mem_image_of_mem f hc0)
  rw [show f 0 = pieceMap T.coordinates N q by simp only [f,depthColumn_zero q hc.1]] at him
  apply closure_mono _ him
  rintro _ ⟨t,ht',rfl⟩
  exact ⟨depthColumn q t,
    ⟨hpar t ⟨ht'.1.le,ht'.2.le⟩,rfl,neg_lt_zero.mpr ht'.1,hc.2⟩,rfl⟩

end Poincare4D.ParentCollarLead.PCA2
