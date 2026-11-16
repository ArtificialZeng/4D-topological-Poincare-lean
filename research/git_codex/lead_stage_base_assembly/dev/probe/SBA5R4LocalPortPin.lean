import SBA5R4EndpointSigma
import SBA5R4LocalPolarDeriv
/- Algebraic coordinate calculation adapted from the read-only PCTS edge source. -/
noncomputable section
set_option autoImplicit false
open Set Metric
namespace Poincare4D.SBA5.R4
open ThreeStageSmoothAtlas SmoothStageLead ParentCollarLead
open GlobalSelfPlumbing (Ambient normalRadius portRadius)
open FiniteKinkPorts (center Label)
open BoundaryPeriodicLocal (epsilon phaseConstant)
theorem local_polar_patchCoord {n : ℕ} (sign : Fin n → Bool) (k : Fin n) (j : Bool)
    (lam : ℝ → ℝ) (q : Ambient) :
    patchCoord sign (k,j) (jDisk (sign k) (center ((k,j) : Label n)) (jLocalR (sign k) j lam q)) =
      collarRealR (sign k) lam (toCollar q) := by
  have he := epsilon_sq (sign k)
  unfold patchCoord portMap jDisk jLocalR collarRealR collarCoordR toCollar collarAngle
  cases j
  · simp only [Bool.false_eq_true,ite_false,ContinuousLinearMap.id_apply,add_sub_cancel_left]
    refine Prod.ext rfl ?_
    change _ • expI _ = _ • expI _
    congr 2
    linear_combination (-(smoothWeight (regDepth lam (-q.1.im) q.2) _ * q.2.im))*he
  · simp only [ite_true,add_sub_cancel_left]
    change KinkyPlumbing.signedSwap (sign k) _ = _
    rw [KinkyPlumbing.signedSwap_apply]
    cases hs : sign k
    · simp only [KinkyPlumbing.planeTwist,Bool.false_eq_true,ite_false,ContinuousLinearEquiv.refl_apply]
      refine Prod.ext ?_ ?_
      · change _ • expI _ = _ • expI _
        congr 2
        simp [epsilon,phaseConstant]; ring
      · change _ • expI _ = _ • expI _
        congr 2
        simp [epsilon,phaseConstant]
    · simp only [KinkyPlumbing.planeTwist,ite_true,Complex.conjCLE_apply]
      refine Prod.ext ?_ ?_
      · change (starRingEnd ℂ) (_ • expI _) = _ • expI _
        rw [conj_smul_expI]
        congr 1
        apply expI_eq_of_sub _ _ (-1)
        simp [epsilon,phaseConstant]; ring
      · change (starRingEnd ℂ) (_ • expI _) = _ • expI _
        rw [conj_smul_expI]
        congr 1
        apply expI_eq_of_sub _ _ (-1)
        simp [epsilon,phaseConstant]; ring


theorem fullPortRep_of_patch {n : ℕ} (sign : Fin n → Bool) (a : Label n) (y : Ambient)
    (hy : y ∈ SBase.fullPortSource a) (hb : dist y.1 (center a) ≤ portRadius)
    (x : SBase.Block sign) (hx : SBase.LocalRep sign a.1 (patchCoord sign a y) x) :
    SBase.FullPortRep sign a y x := by
  let p : SBase.fullPortSource a := ⟨y,hy⟩
  refine ⟨p,rfl,?_⟩
  have hp : SBase.LocalRep sign a.1 (patchCoord sign a y) (SBase.fullPortMap sign a p) := by
    rw [SBase.fullPortMap_le sign a p hb]
    exact ⟨(homeo sign a.1).symm _,realization_symm sign a.1 _,rfl⟩
  exact localRep_unique a.1 hx hp

theorem local_polar_fullPortRep {n : ℕ} {sign : Fin n → Bool} {k : Fin n} {N : ℕ}
    (P : ParentCollarR2 sign k N) (j : Bool) (q : Ambient)
    (hq : q ∈ parentPiece (ExplicitFiniteGeneratorTubes.radius sign k) P.ε)
    (hl : P.η₀ ≤ q.1.re) (hu : q.1.re ≤ 1/2-P.η₀)
    (hσ : if j then (collarCoordR (sign k) P.lam (toCollar q)).2.1 < 0
      else 0 < (collarCoordR (sign k) P.lam (toCollar q)).2.1)
    (hr₁ : 0 < collarRadius1 (-q.1.im) (collarCoordR (sign k) P.lam (toCollar q)).2.1)
    (hr₂ : 0 < collarRadius2 (-q.1.im) (collarCoordR (sign k) P.lam (toCollar q)).2.1) :
    SBase.FullPortRep sign (k,j)
      (jDisk (sign k) (center (k,j)) (jLocalR (sign k) j P.lam q)) (P.G q) := by
  let σ := (collarCoordR (sign k) P.lam (toCollar q)).2.1
  let r₁ := collarRadius1 (-q.1.im) σ
  let r₂ := collarRadius2 (-q.1.im) σ
  obtain ⟨hreg,hg⟩ := P.local_formula q ⟨hq.1,RevPC.parentPiece_im hq⟩ (parent_regular P hq) hl hu
  have hn₁ : ‖(collarRealR (sign k) P.lam (toCollar q)).1‖ = r₁ := by
    change ‖r₁ • (Circle.exp _ : ℂ)‖ = r₁
    rw [norm_smul,Circle.norm_coe,mul_one,Real.norm_of_nonneg hr₁.le]
  have hn₂ : ‖(collarRealR (sign k) P.lam (toCollar q)).2‖ = r₂ := by
    change ‖r₂ • (Circle.exp _ : ℂ)‖ = r₂
    rw [norm_smul,Circle.norm_coe,mul_one,Real.norm_of_nonneg hr₂.le]
  have hb : (r₁ ≤ portRadius ∧ r₂ ≤ normalRadius) ∨ (r₁ ≤ normalRadius ∧ r₂ ≤ portRadius) := by
    simpa only [KinkyPlumbing.closedCrossSet,KinkyPlumbing.closedTube,mem_union,mem_setOf_eq,hn₁,hn₂] using hreg
  have hdiff : r₁-r₂ = σ := by dsimp [r₁,r₂,collarRadius1,collarRadius2]; ring
  have hnrR : normalRadius ≤ portRadius := by norm_num [normalRadius,portRadius]
  have hbound : (if j then r₂ else r₁) ≤ portRadius ∧ (if j then r₁ else r₂) ≤ normalRadius := by
    cases j <;> simp only [Bool.false_eq_true,↓reduceIte] at hσ ⊢
    · rcases hb with hb|hb
      · exact hb
      · exact ⟨hb.1.trans hnrR,by linarith [hb.1]⟩
    · rcases hb with hb|hb
      · exact ⟨hb.2.trans hnrR,by linarith [hb.2]⟩
      · exact ⟨hb.2,hb.1⟩
  let y := jDisk (sign k) (center (k,j)) (jLocalR (sign k) j P.lam q)
  have hbase : dist y.1 (center (k,j)) = if j then r₂ else r₁ := by
    dsimp only [y,jDisk]
    rw [dist_eq_norm,add_sub_cancel_left,norm_smul,norm_expI,mul_one]
    cases j
    · change ‖r₁‖ = r₁; exact Real.norm_of_nonneg hr₁.le
    · change ‖r₂‖ = r₂; exact Real.norm_of_nonneg hr₂.le
  have hnormal : ‖y.2‖ = if j then r₁ else r₂ := by
    dsimp only [y,jDisk]
    rw [norm_smul,norm_expI,mul_one]
    cases j
    · change ‖r₂‖ = r₂; exact Real.norm_of_nonneg hr₂.le
    · change ‖r₁‖ = r₁; exact Real.norm_of_nonneg hr₁.le
  have hy : y ∈ SBase.fullPortSource (k,j) := by
    refine ⟨?_,?_⟩
    · rw [hbase]
      exact hbound.1.trans_lt (by norm_num [portRadius])
    · rw [hnormal]
      exact hbound.2
  apply fullPortRep_of_patch sign (k,j) y hy (by rw [hbase]; exact hbound.1)
  dsimp only [y]
  rw [local_polar_patchCoord]
  exact ⟨(homeo sign k).symm ⟨_,hreg⟩,realization_symm sign k ⟨_,hreg⟩,hg⟩
end Poincare4D.SBA5.R4
