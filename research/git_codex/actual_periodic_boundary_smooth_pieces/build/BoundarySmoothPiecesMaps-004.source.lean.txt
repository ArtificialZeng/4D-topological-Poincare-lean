import BoundarySmoothPiecesCells

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace Poincare4D.ActualPeriodicBoundarySmoothPieces
open Set Topology
open scoped ContDiff
open GlobalSelfPlumbing

def weightBranch (negative : Bool) (i j : Fin 3) (p : Coordinates) : ℝ :=
  if j = 0 then 0 else if j = 1 then rawWeight negative i p else 1

def firstAngle (negative : Bool) (i j : Fin 3) (p : Coordinates) : ℝ :=
  thetaBranch negative i p + BoundaryPeriodicLocal.epsilon negative * weightBranch negative i j p * p.2.2

def secondAngle (negative : Bool) (i j : Fin 3) (p : Coordinates) : ℝ :=
  -BoundaryPeriodicLocal.epsilon negative * thetaBranch negative i p +
    BoundaryPeriodicLocal.phaseConstant negative + (1-weightBranch negative i j p)*p.2.2

def extension (negative : Bool) (k : Piece) (p : Coordinates) : Ambient :=
  ((normalRadius + if k.2.2 then sigmaBranch negative k.1 p else 0) •
      (Circle.exp (firstAngle negative k.1 k.2.1 p) : Plane),
    (normalRadius + if k.2.2 then 0 else -sigmaBranch negative k.1 p) •
      (Circle.exp (secondAngle negative k.1 k.2.1 p) : Plane))

theorem contDiff_weightBranch (negative : Bool) (i j : Fin 3) :
    ContDiff ℝ ∞ (weightBranch negative i j) := by
  change ContDiff ℝ ∞ (fun p => weightBranch negative i j p)
  fin_cases j
  · simpa [weightBranch] using (contDiff_const : ContDiff ℝ ∞ (fun _ : Coordinates => (0 : ℝ)))
  · simpa [weightBranch] using contDiff_rawWeight negative i
  · simpa [weightBranch] using (contDiff_const : ContDiff ℝ ∞ (fun _ : Coordinates => (1 : ℝ)))

theorem contDiff_firstAngle (negative : Bool) (i j : Fin 3) :
    ContDiff ℝ ∞ (firstAngle negative i j) :=
  (contDiff_thetaBranch negative i).add
    ((contDiff_const.mul (contDiff_weightBranch negative i j)).mul (contDiff_snd.snd))

theorem contDiff_secondAngle (negative : Bool) (i j : Fin 3) :
    ContDiff ℝ ∞ (secondAngle negative i j) :=
  ((contDiff_const.mul (contDiff_thetaBranch negative i)).add contDiff_const).add
    ((contDiff_const.sub (contDiff_weightBranch negative i j)).mul contDiff_snd.snd)

theorem contDiff_phase {f : Coordinates → ℝ} (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (fun p => (Circle.exp (f p) : Plane)) := by
  simp only [Circle.coe_exp]
  exact Complex.contDiff_exp.comp ((Complex.ofRealCLM.contDiff.comp hf).mul contDiff_const)

theorem extension_contDiff (negative : Bool) (k : Piece) : ContDiff ℝ ∞ (extension negative k) := by
  have hr : ContDiff ℝ ∞ (fun _ : Coordinates => normalRadius) := contDiff_const
  have hs := contDiff_sigmaBranch negative k.1
  have h1 := contDiff_phase (contDiff_firstAngle negative k.1 k.2.1)
  have h2 := contDiff_phase (contDiff_secondAngle negative k.1 k.2.1)
  change ContDiff ℝ ∞ (fun p => extension negative k p)
  cases hb : k.2.2
  · simpa only [extension, hb, Bool.false_eq_true, ite_false, add_zero, Pi.smul_apply'] using
      (hr.smul h1).prodMk ((hr.add hs.neg).smul h2)
  · simpa only [extension, hb, ite_true, add_zero, Pi.smul_apply'] using
      ((hr.add hs).smul h1).prodMk (hr.smul h2)

theorem base_eq_branch (negative : Bool) (i : Fin 3) (p : Coordinates)
    (hp : graphArgument p ∈ scalarCell (Real.pi/2) (3*Real.pi/2) i) :
    BoundaryPeriodicLocal.baseHomeomorph negative (p.1,p.2.1) =
      (sigmaBranch negative i p,thetaBranch negative i p) := by
  cases negative
  · simp [BoundaryPeriodicLocal.baseHomeomorph, BoundaryPeriodicLocal.positiveBaseHomeomorph,
      sigmaBranch,thetaBranch]
  · change BoundaryPeriodicLocal.negativeBaseMap (p.1,p.2.1) = _
    fin_cases i
    · have h : graphArgument p ≤ Real.pi/2 := by simpa [scalarCell] using hp
      have hg := BoundaryLocalFlowbox.graph_left h
      simp only [graphArgument] at hg
      simp only [BoundaryPeriodicLocal.negativeBaseMap, hg]
      ext <;> simp [sigmaBranch,thetaBranch]
      all_goals ring
    · have h : Real.pi/2 ≤ graphArgument p ∧ graphArgument p ≤ 3*Real.pi/2 := by
        simpa [scalarCell] using hp
      have hg := BoundaryLocalFlowbox.graph_middle h.1 h.2
      simp only [graphArgument] at hg
      simp only [BoundaryPeriodicLocal.negativeBaseMap, hg]
      ext <;> simp [sigmaBranch,thetaBranch]
      all_goals ring
    · have h : 3*Real.pi/2 ≤ graphArgument p := by simpa [scalarCell] using hp
      have hg := BoundaryLocalFlowbox.graph_right h
      simp only [graphArgument] at hg
      simp only [BoundaryPeriodicLocal.negativeBaseMap, hg]
      ext <;> simp [sigmaBranch,thetaBranch]
      all_goals ring

theorem weight_eq_branch (negative : Bool) (i j : Fin 3) (p : Coordinates)
    (hp : rawWeight negative i p ∈ scalarCell 0 1 j) :
    BoundaryPeriodicLocal.weight (sigmaBranch negative i p) = weightBranch negative i j p := by
  change min 1 (max 0 (rawWeight negative i p)) = _
  fin_cases j
  · have h : rawWeight negative i p ≤ 0 := by simpa [scalarCell] using hp
    simp [weightBranch, max_eq_left h]
  · have h : 0 ≤ rawWeight negative i p ∧ rawWeight negative i p ≤ 1 := by
      simpa [scalarCell] using hp
    simp [weightBranch, max_eq_right h.1, min_eq_right h.2]
  · have h : 1 ≤ rawWeight negative i p := by simpa [scalarCell] using hp
    simp [weightBranch, max_eq_right (le_trans zero_le_one h), min_eq_left h]

theorem localCoordinates_eq_branch (negative : Bool) (k : Piece) (p : Coordinates)
    (hp : p ∈ cell negative k) :
    BoundaryPeriodicLocal.localCoordinates negative p =
      (sigmaBranch negative k.1 p, firstAngle negative k.1 k.2.1 p,
        secondAngle negative k.1 k.2.1 p) := by
  change BoundaryPeriodicLocal.angleMap negative
    ((BoundaryPeriodicLocal.baseHomeomorph negative (p.1,p.2.1)).1,
      (BoundaryPeriodicLocal.baseHomeomorph negative (p.1,p.2.1)).2,p.2.2) = _
  rw [base_eq_branch negative k.1 p hp.1.1]
  dsimp only [BoundaryPeriodicLocal.angleMap]
  rw [weight_eq_branch negative k.1 k.2.1 p hp.1.2]
  rfl

theorem extension_agrees (negative : Bool) (k : Piece) :
    EqOn (extension negative k) (localPhysical negative) (cell negative k) := by
  intro p hp
  rw [localPhysical, localCoordinates_eq_branch negative k p hp]
  have hs := hp.2
  cases hb : k.2.2
  · have h : sigmaBranch negative k.1 p ≤ 0 := by simpa only [hb, Bool.false_eq_true, ite_false, Set.mem_preimage, Set.mem_Iic] using hs
    simp [extension, hb, BoundaryPeriodicLocal.polarMap, LocalPlumbingBoundary.firstRadius,
      LocalPlumbingBoundary.secondRadius,max_eq_right h,max_eq_left (neg_nonneg.mpr h)]
  · have h : 0 ≤ sigmaBranch negative k.1 p := by simpa only [hb, ite_true, Set.mem_preimage, Set.mem_Ici] using hs
    simp [extension, hb, BoundaryPeriodicLocal.polarMap, LocalPlumbingBoundary.firstRadius,
      LocalPlumbingBoundary.secondRadius,max_eq_left h,max_eq_right (neg_nonpos.mpr h)]

theorem outsidePhysical_contDiff (negative : Bool) : ContDiff ℝ ∞ (outsidePhysical negative) := by
  have hg : ContDiff ℝ ∞ (fun p : Coordinates => BoundaryPeriodicOutside.gamma p.1 p.2.1) :=
    BoundaryPeriodicOutside.contDiff_gamma.comp (contDiff_fst.prodMk contDiff_snd.fst)
  have ha : ContDiff ℝ ∞ (fun p : Coordinates =>
      BoundaryPeriodicFamily.normalAngle negative p.1 p.2.1 p.2.2) := by
    unfold BoundaryPeriodicFamily.normalAngle BoundaryPeriodicOutside.smoothstep
    fun_prop
  have hr : ContDiff ℝ ∞ (fun _ : Coordinates => normalRadius) := contDiff_const
  exact hg.prodMk (hr.smul (contDiff_phase ha))

end Poincare4D.ActualPeriodicBoundarySmoothPieces
