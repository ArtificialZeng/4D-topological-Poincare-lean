import PCTSEdgeCoords
import PCTSEdgeMembership

noncomputable section
set_option autoImplicit false
open Set Metric Topology
open scoped ContDiff
namespace Poincare4D.ParentCollarLead
namespace PCTS
open ThreeStageSmoothAtlas PCA2
open GlobalSelfPlumbing (Ambient)

def outsideEdge (j : Bool) (δ ε η τ₀ : ℝ) : Set Ambient :=
  negWindow δ ε τ₀ ∩ {q | -5*η/4 < jSide j*(q.1.re-jTau j) ∧ jSide j*(q.1.re-jTau j) < -3*η/4}

def localEdge (j : Bool) (δ ε η τ₀ : ℝ) : Set Ambient :=
  negWindow δ ε τ₀ ∩ {q | 3*η/4 < jSide j*(q.1.re-jTau j) ∧ jSide j*(q.1.re-jTau j) < 5*η/4}

def edgeDiskF {n : ℕ} (sign : Fin n → Bool) (k : Fin n) (j : Bool) (lam : ℝ → ℝ) (η : ℝ)
    (q : Ambient) : Ambient := jDisk (sign k) (FiniteKinkPorts.center (k,j)) (jLocalR2 (sign k) j lam η q)

theorem nonneg_side_abs (j : Bool) (q : Ambient) (h : 0 ≤ jSide j*(q.1.re-jTau j)) :
    |q.1.re-jTau j| = jSide j*(q.1.re-jTau j) := by
  cases j
  · simp only [jSide,Bool.false_eq_true,↓reduceIte,one_mul] at h ⊢
    exact abs_of_nonneg h
  · simp only [jSide,↓reduceIte,neg_one_mul] at h ⊢
    exact abs_of_nonpos (by linarith)

/-- A: the ACTUAL map is the lifted outside formula on BOTH sides of signed X=-eta. -/
theorem outside_edge_formula {n : ℕ} {sign : Fin n → Bool} {k : Fin n} {ε₀ : ℝ}
    (T : PreparedTube sign k ε₀) (N : ℕ) (j : Bool) (τ₀ : ℝ) (q : Ambient)
    (hq : q ∈ outsideEdge j (ExplicitFiniteGeneratorTubes.radius sign k) T.coordinates.ε T.coordinates.η τ₀) :
    ∃ hd : parentCoord sign k (q+jLift j) ∈ FiniteNormalGerms.outsideSource n,
      pieceMap T.coordinates N q = FiniteNormalGerms.outsideChart sign ⟨_,hd⟩ := by
  have hp := hq.1.1.1
  have hn : q.1.im < 0 := hq.1.2
  have hlo := hq.2.1
  have hhi := hq.2.2
  have hη := T.coordinates.η_pos
  have hcap : T.coordinates.η ≤ 1/128 := T.small.eta_cap
  have hpl : q+jLift j ∈ parentSide (ExplicitFiniteGeneratorTubes.radius sign k) T.coordinates.ε := by
    cases j <;> simpa [jLift,parentSide,SmoothStageLead.seamModel] using hp
  have hnl : (q+jLift j).1.im < 0 := by cases j <;> simpa [jLift] using hn
  have ht : 1/2 < (q+jLift j).1.re ∧ (q+jLift j).1.re < 1 := by
    cases j <;> simp only [jSide,jTau,Bool.false_eq_true,↓reduceIte,one_mul,neg_one_mul,sub_zero] at hlo hhi
    · simp only [jLift,Bool.false_eq_true,↓reduceIte,Prod.fst_add,Complex.add_re,Complex.one_re]
      constructor <;> linarith
    · simpa [jLift] using (show 1/2 < q.1.re ∧ q.1.re < 1 from ⟨by linarith,by linarith⟩)
  obtain ⟨hd,he⟩ := outside_disk_formula T N (q+jLift j) hpl hnl ht
  have hs : pieceMap T.coordinates N (q+jLift j) = pieceMap T.coordinates N q := by
    cases j
    · have hq' : q+jLift false = (q.1+1,q.2) := by ext <;> simp [jLift]
      rw [hq']
      exact pieceMap_periodic T.coordinates N q
    · rw [show jLift true = (0 : Ambient) from rfl,add_zero]
  exact ⟨hd,hs.symm.trans he⟩

/-- B: the ACTUAL map has ONE redesigned canonical formula on the explicit two-sided
interval 3eta/4 < signed X < 5eta/4. This includes signed X=eta. -/
theorem local_edge_formula {n : ℕ} {sign : Fin n → Bool} {k : Fin n} {ε₀ : ℝ}
    (T : PreparedTube sign k ε₀) (N : ℕ) (j : Bool) (τ₀ : ℝ) (q : Ambient)
    (hq : q ∈ localEdge j (ExplicitFiniteGeneratorTubes.radius sign k) T.coordinates.ε T.coordinates.η τ₀) :
    ∃ hd : edgeDiskF sign k j T.coordinates.lam T.coordinates.η q ∈ diskSource (k,j),
      pieceMap T.coordinates N q = diskChart sign (k,j) ⟨_,hd⟩ := by
  have hp := hq.1.1.1
  have hn : q.1.im < 0 := hq.1.2
  have hlo := hq.2.1
  have hhi := hq.2.2
  have hη := T.coordinates.η_pos
  have hcap : T.coordinates.η ≤ 1/128 := T.small.eta_cap
  have hs0 : 0 ≤ jSide j*(q.1.re-jTau j) := by linarith
  have habs := nonneg_side_abs j q hs0
  have hx2 : |q.1.re-jTau j| < 2*T.coordinates.η := by rw [habs]; linarith
  have hdisk := edge_disk_mem T j q hp hn hx2
  refine ⟨hdisk,?_⟩
  by_cases hi : jSide j*(q.1.re-jTau j) < T.coordinates.η
  · have hreg : 0 < regDepth T.coordinates.lam (-q.1.im) q.2 := by
      unfold regDepth
      apply Real.sqrt_pos.2
      nlinarith [sq_nonneg (T.coordinates.lam ‖q.2‖)]
    have hregBound : regDepth T.coordinates.lam (-q.1.im) q.2 < T.coordinates.η/8 := by
      have hD : 0 ≤ -q.1.im := neg_nonneg.mpr hp.2
      have hh := (neg_le_abs q.1.im).trans_lt hp.1.1
      exact (regDepth_le_add T.coordinates.profile hD q.2).trans_lt (by linarith [prepared_edge_fits T])
    have hpolar := edge_local_polar (sign k) j T.coordinates.lam T.coordinates.η q hreg (by linarith)
    obtain ⟨hc,he⟩ := cone_disk_formula T N j q hp hn hs0 hi
    have hpoint : (⟨jDisk (sign k) (FiniteKinkPorts.center (k,j))
        (jPolarR2 (sign k) j T.coordinates.lam T.coordinates.η q),hc⟩ : diskSource (k,j)) =
        ⟨edgeDiskF sign k j T.coordinates.lam T.coordinates.η q,hdisk⟩ :=
      Subtype.ext (congrArg (jDisk (sign k) (FiniteKinkPorts.center (k,j))) hpolar)
    exact he.trans (congrArg (diskChart sign (k,j)) hpoint)
  · have hfar : T.coordinates.η ≤ |q.1.re-jTau j| := by rw [habs]; exact le_of_not_gt hi
    have htime : T.coordinates.η ≤ q.1.re ∧ q.1.re ≤ 1/2-T.coordinates.η := by
      cases j <;> simp only [jSide,jTau,Bool.false_eq_true,↓reduceIte,one_mul,neg_one_mul,sub_zero] at hlo hhi hi
      · constructor <;> linarith
      · constructor <;> linarith
    have hreg : 0 < regDepth T.coordinates.lam (-q.1.im) q.2 := by
      unfold regDepth
      apply Real.sqrt_pos.2
      nlinarith [sq_nonneg (T.coordinates.lam ‖q.2‖)]
    obtain ⟨hm,he⟩ := pieceMap_local_formula T.coordinates N q hp hreg htime.1 htime.2
    let p : GlobalSelfPlumbing.LocalPatch (sign k) := (homeo sign k).symm ⟨_,hm⟩
    have hF : edgeDiskF sign k j T.coordinates.lam T.coordinates.η q = diskPoint sign (k,j) p := by
      unfold edgeDiskF
      rw [jLocalR2_far (sign k) j T.coordinates.lam hη q hfar,jDisk_jLocalR]
      simp only [localDiskF,diskPoint,p,Homeomorph.apply_symm_apply]
    have hs : diskPoint sign (k,j) p ∈ diskSource (k,j) := hF ▸ hdisk
    have hc : (⟨edgeDiskF sign k j T.coordinates.lam T.coordinates.η q,hdisk⟩ : diskSource (k,j)) =
        ⟨diskPoint sign (k,j) p,hs⟩ := Subtype.ext hF
    rw [hc]
    exact he.trans (diskChart_diskPoint sign (k,j) p hs).symm

end PCTS
end Poincare4D.ParentCollarLead
