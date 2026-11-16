import PCTSEdgeFormula
import PCTSPortInverse

noncomputable section
set_option autoImplicit false
open Set Metric Topology
open scoped ContDiff
namespace Poincare4D.ParentCollarLead
namespace PCTS
open ThreeStageSmoothAtlas PCA2
open GlobalSelfPlumbing (Ambient normalRadius portRadius)

def coneBoth (j : Bool) (δ ε η τ₀ : ℝ) : Set Ambient := negWindow δ ε τ₀ ∩ {q | |q.1.re-jTau j| < η}
def coneDiskF {n : ℕ} (sign : Fin n → Bool) (k : Fin n) (j : Bool) (lam : ℝ → ℝ) (η : ℝ)
    (q : Ambient) : Ambient := jDisk (sign k) (FiniteKinkPorts.center (k,j)) (jPolarR2 (sign k) j lam η q)

theorem isOpen_coneBoth (j : Bool) (δ ε η τ₀ : ℝ) : IsOpen (coneBoth j δ ε η τ₀) :=
  (isOpen_negWindow δ ε τ₀).inter
    (isOpen_lt ((contDiff_re_fst.continuous.sub continuous_const).abs) continuous_const)

/-- A genuine two-sided cone around each original junction slice. The outside half
is read through the SAME canonical disk chart, using the exact outside formula and periodicity. -/
theorem cone_both_data {n : ℕ} {sign : Fin n → Bool} {k : Fin n} {ε₀ : ℝ}
    (T : PreparedTube sign k ε₀) (N : ℕ) (j : Bool) (τ₀ : ℝ) (q : Ambient)
    (hq : q ∈ coneBoth j (ExplicitFiniteGeneratorTubes.radius sign k) T.coordinates.ε T.coordinates.η τ₀) :
    let y := jPolarR2 (sign k) j T.coordinates.lam T.coordinates.η q
    0 < y.1.re ∧ 0 < y.1.im ∧
    ∃ hd : coneDiskF sign k j T.coordinates.lam T.coordinates.η q ∈ diskSource (k,j),
      pieceMap T.coordinates N q = diskChart sign (k,j) ⟨_,hd⟩ := by
  have hp := hq.1.1.1
  have hn : q.1.im < 0 := hq.1.2
  have hx : |q.1.re-jTau j| < T.coordinates.η := hq.2
  have hη := T.coordinates.η_pos
  have hcap : T.coordinates.η ≤ 1/128 := T.small.eta_cap
  by_cases hs : 0 ≤ jSide j*(q.1.re-jTau j)
  · have hhi : jSide j*(q.1.re-jTau j) < T.coordinates.η := by
      rw [← nonneg_side_abs j q hs]
      exact hx
    have hOK := prepared_cone_OK T j q hp hn hs hhi
    refine ⟨(by norm_num [normalRadius] : (0:ℝ)<normalRadius).trans hOK.1,hOK.2.2.1,?_⟩
    exact cone_disk_formula T N j q hp hn hs hhi
  · have hs' : jSide j*(q.1.re-jTau j) < 0 := lt_of_not_ge hs
    have hy := edge_outside_polar (sign k) j T.coordinates.lam T.coordinates.η q hs'.le
    have hbase := (edge_control_rows T j q hp (hx.trans (by linarith))).2
    have hb : normalRadius < (jOut (sign k) j q).1.re ∧ (jOut (sign k) j q).1.re < 1/2 := by
      rw [abs_lt] at hbase
      norm_num [normalRadius,portRadius] at *
      constructor <;> linarith
    have hρ : 0 < (jOut (sign k) j q).1.im := by
      simpa only [jOut] using prepared_depth_pos T q hp
    have hρ' : (jOut (sign k) j q).1.im < normalRadius := by
      change normalRadius+q.1.im < normalRadius
      linarith
    have hdisk : coneDiskF sign k j T.coordinates.lam T.coordinates.η q ∈ diskSource (k,j) := by
      unfold coneDiskF
      rw [hy]
      refine ⟨?_,?_⟩
      · simpa only [jDisk,dist_eq_norm,add_sub_cancel_left,norm_smul,Real.norm_eq_abs,norm_expI,
          mul_one,abs_of_pos ((by norm_num [normalRadius] : (0:ℝ)<normalRadius).trans hb.1)] using hb.2
      · simpa only [jDisk,norm_smul,Real.norm_eq_abs,norm_expI,mul_one,abs_of_pos hρ] using hρ'
    have hpl : q+jLift j ∈ parentSide (ExplicitFiniteGeneratorTubes.radius sign k) T.coordinates.ε := by
      cases j <;> simpa [jLift,parentSide,SmoothStageLead.seamModel] using hp
    have hnl : (q+jLift j).1.im < 0 := by cases j <;> simpa [jLift] using hn
    have ht : 1/2 < (q+jLift j).1.re ∧ (q+jLift j).1.re < 1 := by
      obtain ⟨hxl,hxu⟩ := abs_lt.mp hx
      cases j <;> simp only [jSide,jTau,Bool.false_eq_true,↓reduceIte,one_mul,neg_one_mul,sub_zero] at hs' hxl hxu
      · simp only [jLift,Bool.false_eq_true,↓reduceIte,Prod.fst_add,Complex.add_re,Complex.one_re]
        constructor <;> linarith
      · simpa [jLift] using (show 1/2 < q.1.re ∧ q.1.re < 1 from ⟨by linarith,by linarith⟩)
    obtain ⟨hout,hmap⟩ := outside_disk_formula T N (q+jLift j) hpl hnl ht
    have hF : coneDiskF sign k j T.coordinates.lam T.coordinates.η q = parentCoord sign k (q+jLift j) := by
      unfold coneDiskF
      rw [hy,jDisk_jOut]
    have hport : portRadius ≤ dist (coneDiskF sign k j T.coordinates.lam T.coordinates.η q).1 (FiniteKinkPorts.center (k,j)) := by
      rw [hF]
      exact (hout.1.2 (k,j)).le
    have hchart : diskChart sign (k,j) ⟨_,hdisk⟩ = FiniteNormalGerms.outsideChart sign ⟨_,hout⟩ := by
      rw [diskChart_out sign (k,j) _ hport]
      change FiniteKinkPlumbing.outsideInclusion sign _ = FiniteKinkPlumbing.outsideInclusion sign _
      apply congrArg (FiniteKinkPlumbing.outsideInclusion sign)
      apply Prod.ext
      · apply Subtype.ext
        exact congrArg Prod.fst hF
      · apply Subtype.ext
        exact congrArg Prod.snd hF
    have hshift : pieceMap T.coordinates N (q+jLift j) = pieceMap T.coordinates N q := by
      cases j
      · have he : q+jLift false = (q.1+1,q.2) := by ext <;> simp [jLift]
        rw [he]
        exact pieceMap_periodic T.coordinates N q
      · rw [show jLift true = (0 : Ambient) from rfl,add_zero]
    refine ⟨?_,?_,hdisk,hshift.symm.trans (hmap.trans hchart.symm)⟩
    · rw [hy]
      exact (by norm_num [normalRadius] : (0:ℝ)<normalRadius).trans hb.1
    · rw [hy]
      exact hρ

/-- The exact same cone chart is a local diffeomorphism on the FULL two-sided negative box. -/
theorem coneBoth_chart (hJ : junctionSmallTarget) (hI : FundamentalInjectivityProduced hJ)
    {n : ℕ} (sign : Fin n → Bool) (k : Fin n) (N : ℕ) (ε₀ : ℝ) (hε₀ : 0 < ε₀) (τ₀ : ℝ) (j : Bool) :
    let T := chosenTube hJ sign k ε₀ hε₀
    let S := coneBoth j (ExplicitFiniteGeneratorTubes.radius sign k) T.coordinates.ε T.coordinates.η τ₀
    let f := fun q : S => producedMap hJ sign k N ε₀ hε₀ q
    IsOpenEmbedding f ∧ ∀ i : Option (FiniteKinkPorts.Label n),
      compatOn f (fun p : blockSrc i => (blockMap sign i p : FiniteKinkPlumbing.Space sign)) ∧
      compatOn (fun p : blockSrc i => (blockMap sign i p : FiniteKinkPlumbing.Space sign)) f := by
  let T := chosenTube hJ sign k ε₀ hε₀
  let S := coneBoth j (ExplicitFiniteGeneratorTubes.radius sign k) T.coordinates.ε T.coordinates.η τ₀
  have hbox : ∀ q ∈ S, q ∈ jBoxR2 j (ExplicitFiniteGeneratorTubes.radius sign k) T.ρ T.coordinates.η := by
    intro q hq
    refine ⟨hq.2,?_,hq.1.1.1.1.2.1.trans T.disk_lt,Or.inl hq.1.2⟩
    have hh := T.small.epsilon_bound
    exact hq.1.1.1.1.1.trans_le (by change T.small.data.ε ≤ T.small.data.η; linarith [T.small.data.η_pos])
  have hF : ContDiffOn ℝ ∞ (coneDiskF sign k j T.coordinates.lam T.coordinates.η) S := by
    intro q hq
    exact ((contDiff_jDisk _ _).contDiffAt.comp q ((T.small.data.good j).1.contDiffAt
      ((isOpen_jBoxR2 _ _ _ _).mem_nhds (hbox q hq)))).contDiffWithinAt
  have hd : ∀ q ∈ S, coneDiskF sign k j T.coordinates.lam T.coordinates.η q ∈ diskSource (k,j) :=
    fun q hq => (cone_both_data T N j τ₀ q hq).2.2.choose
  have hform : ∀ q : S, producedMap hJ sign k N ε₀ hε₀ q = diskChart sign (k,j) ⟨_,hd q q.2⟩ :=
    fun q => (cone_both_data T N j τ₀ q q.2).2.2.choose_spec
  have hder : ∀ q ∈ S, (fderiv ℝ (coneDiskF sign k j T.coordinates.lam T.coordinates.η) q).IsInvertible := by
    intro q hq
    obtain ⟨hr,hρ,_⟩ := cone_both_data T N j τ₀ q hq
    have hn : q.1.im < 0 := hq.1.2
    obtain ⟨eP,heP⟩ := (T.small.data.good j).2.2.1 q ⟨hbox q hq,hn.le⟩
    obtain ⟨eD,heD⟩ := jDisk_invertible (sign k) (FiniteKinkPorts.center (k,j)) _ hr hρ
    have hP : ContDiffAt ℝ ∞ (jPolarR2 (sign k) j T.coordinates.lam T.coordinates.η) q :=
      (T.small.data.good j).1.contDiffAt ((isOpen_jBoxR2 _ _ _ _).mem_nhds (hbox q hq))
    change eP.toContinuousLinearMap = fderiv ℝ (jPolarR2 (sign k) j T.coordinates.lam T.coordinates.η) q at heP
    refine ⟨eP.trans eD,?_⟩
    change eD.toContinuousLinearMap.comp eP.toContinuousLinearMap = fderiv ℝ
      (jDisk (sign k) (FiniteKinkPorts.center (k,j)) ∘ jPolarR2 (sign k) j T.coordinates.lam T.coordinates.η) q
    rw [fderiv_comp q ((contDiff_jDisk _ _).differentiable (by simp) _) (hP.differentiableAt (by simp)),← heP,← heD]
  have hinj : Function.Injective (fun q : S => producedMap hJ sign k N ε₀ hε₀ q) := by
    intro q q' he
    have hh := negWindow_injective hJ hI sign k N ε₀ hε₀ τ₀ (a₁ := ⟨q,q.2.1⟩) (a₂ := ⟨q',q'.2.1⟩) he
    exact Subtype.ext (congrArg (fun x : negWindow (ExplicitFiniteGeneratorTubes.radius sign k) T.coordinates.ε τ₀ => (x : Ambient)) hh)
  refine ⟨openEmbedding_of_chart sign S (isOpen_coneBoth _ _ _ _ _) _ hinj (some (k,j)) _ hF hder hd hform,?_⟩
  intro i
  exact canonical_compat_of_chart sign S (isOpen_coneBoth _ _ _ _ _) _ hinj (some (k,j)) _ hF hder hd hform i

end PCTS
end Poincare4D.ParentCollarLead
