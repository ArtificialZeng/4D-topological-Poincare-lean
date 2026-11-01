import GenuineTorusCountTarget

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace Poincare4D.ActualUnitCapGenuineTorusCount
open Set Function Filter Metric Topology
open ActualIntegerFrequencyTwistPatch ActualUnitCapCurvedTorusIncidence
open ActualCurvedTorusPhaseReduction ActualCurvedPhaseLocalImplicit ActualCurvedPhaseGlobalRoot
open ActualIntegerGeneralPhaseFibers

theorem torusReading_factor (beta : ℂ) (epsilon : ℝ) (m : ℤ) (q : Plane) :
    torusReading beta epsilon m q =
      q.2 • phaseLift beta epsilon (angle_m m q.1,q.2) := by
  rw [phaseLift_exp]
  apply Prod.ext
  · exact patch_first_factor beta epsilon m q
  · exact normal_expression_factor beta epsilon m q

theorem torusReading_zero_iff (beta : ℂ) (epsilon : ℝ) (m : ℤ) (q : Plane) :
    torusReading beta epsilon m q=(0,0) ↔
      q.2=0 ∨ phaseReduced beta epsilon (Circle.exp (angle_m m q.1)) q.2=(0,0) := by
  simpa only [torusReading,Prod.mk.injEq,curvedTorusEquation] using
    curved_equation_phase beta epsilon m q

theorem modelTorusHits_eq_fibre {beta : ℂ} (L : PhaseLocalRootData beta)
    (delta : ℝ) (hG : globalBranchControl L delta)
    (epsilon : ℝ) (he : |epsilon|<delta) (m : ℤ) :
    modelTorusHits beta epsilon m =
      (fun u : ℝ => (u,(L.branch epsilon).2)) ''
        phaseClockFibre m (L.branch epsilon).1 := by
  have hD := hG.2.2 epsilon he
  have hvbox := hD.2.1
  have hUnique := hD.2.2.2.2
  ext q
  constructor
  · rintro ⟨hq,hv,hzero⟩
    have hz := (torusReading_zero_iff beta epsilon m q).mp hzero
    have hzphase := hz.resolve_left (ne_of_gt hv)
    have hphase := (hUnique (Circle.exp (angle_m m q.1)) q.2 hq.2).mp hzphase
    refine ⟨q.1,⟨hq.1,hphase.1⟩,Prod.ext rfl hphase.2.symm⟩
  · rintro ⟨u,hu,rfl⟩
    have hv : (L.branch epsilon).2∈Icc (0 : ℝ) 2 :=
      ⟨by linarith [hvbox.1],by linarith [hvbox.2]⟩
    refine ⟨⟨hu.1,hv⟩,by linarith [hvbox.1],?_⟩
    apply (torusReading_zero_iff beta epsilon m (u,(L.branch epsilon).2)).mpr
    exact Or.inr ((hUnique _ _ hv).mpr ⟨hu.2,rfl⟩)

theorem modelTorusHits_coordinates {beta : ℂ} (L : PhaseLocalRootData beta)
    (delta : ℝ) (hG : globalBranchControl L delta)
    (epsilon : ℝ) (he : |epsilon|<delta) (m : ℤ)
    (q : modelTorusHits beta epsilon m) :
    q.val.2=(L.branch epsilon).2 ∧ q.val.1∈phaseClockFibre m (L.branch epsilon).1 := by
  have hq : q.val∈(fun u : ℝ => (u,(L.branch epsilon).2)) ''
      phaseClockFibre m (L.branch epsilon).1 :=
    (modelTorusHits_eq_fibre L delta hG epsilon he m) ▸ q.property
  obtain ⟨u,hu,heq⟩ := hq
  have h1 := congrArg Prod.fst heq
  have h2 := congrArg Prod.snd heq
  exact ⟨h2.symm,h1 ▸ hu⟩

/-- Actual same-source pair map, with a literal first-coordinate inverse. -/
def modelPhaseFibreEquiv {beta : ℂ} (L : PhaseLocalRootData beta)
    (delta : ℝ) (hG : globalBranchControl L delta)
    (epsilon : ℝ) (he : |epsilon|<delta) (m : ℤ) :
    phaseClockFibre m (L.branch epsilon).1 ≃ modelTorusHits beta epsilon m where
  toFun u := ⟨(u.val,(L.branch epsilon).2),by
    rw [modelTorusHits_eq_fibre L delta hG epsilon he m]
    exact ⟨u.val,u.property,rfl⟩⟩
  invFun q := ⟨q.val.1,(modelTorusHits_coordinates L delta hG epsilon he m q).2⟩
  left_inv u := Subtype.ext rfl
  right_inv q := Subtype.ext (Prod.ext rfl
    (modelTorusHits_coordinates L delta hG epsilon he m q).1.symm)

end Poincare4D.ActualUnitCapGenuineTorusCount
