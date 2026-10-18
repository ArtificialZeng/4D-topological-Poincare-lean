import BoundaryModelCrossing

/-! A literal topological square-normal change for the full five-dimensional
boundary model. At the boundary it is a homeomorphism, not a diffeomorphism. -/
noncomputable section
set_option autoImplicit false
open Set Function Topology
open scoped Manifold ContDiff
namespace Poincare4D.ProperMorseFullSlab
open DifferentialGeometry.Topology.Morse DifferentialGeometry.Topology.Morse.CellAttachment

abbrev BoundaryPlane := MorseModel 4 × Ici (0:ℝ)
abbrev PositiveModel := {y:MorseModel 5 // 0≤y (Fin.last 4)}

def squareLift (p:BoundaryPlane) : MorseModel 5 := Fin.snoc p.1 (Real.sqrt (2*(p.2:ℝ)))

/-- Squaring the one nonnegative normal coordinate gives the actual inward
linear height. No smooth inverse at its zero face is asserted. -/
def boundarySquareCoordinates : PositiveModel ≃ₜ BoundaryPlane where
  toFun y := (fun i:Fin 4=>y.val i.castSucc,
    ⟨(y.val (Fin.last 4))^2/2,by
      show (0:ℝ)≤(y.val (Fin.last 4))^2/2
      positivity⟩)
  invFun p := ⟨squareLift p,by
    rw [squareLift,Fin.snoc_last]
    exact Real.sqrt_nonneg _⟩
  left_inv y := by
    apply Subtype.ext
    funext i
    refine Fin.lastCases ?_ (fun j=>?_) i
    · simp only [squareLift,Fin.snoc_last]
      have he : 2*((y.val (Fin.last 4))^2/2)=(y.val (Fin.last 4))^2 := by ring
      rw [he,Real.sqrt_sq (y.property)]
    · simp [squareLift]
  right_inv p := by
    apply Prod.ext
    · funext i;simp [squareLift]
    · apply Subtype.ext
      simp only [squareLift,Fin.snoc_last]
      rw [Real.sq_sqrt (mul_nonneg (by norm_num) p.2.property)]
      ring
  continuous_toFun := by
    apply Continuous.prodMk
    · apply continuous_pi;intro i
      exact (continuous_apply i.castSucc).comp continuous_subtype_val
    · exact ((continuous_apply (Fin.last 4)).comp continuous_subtype_val |>.pow 2 |>.div_const 2).subtype_mk _
  continuous_invFun := by
    apply Continuous.subtype_mk
    rw [continuous_pi_iff]
    intro i
    refine Fin.lastCases ?_ (fun j=>?_) i <;> simp only [squareLift,Fin.snoc_last,Fin.snoc_castSucc]
    · fun_prop
    · fun_prop

def boundaryValue {k:ℕ} (hk:k≤4) (c:ℝ) (p:BoundaryPlane) : ℝ :=
  morseNormalForm hk c p.1+(p.2:ℝ)

/-- The normal-square change gives EXACTLY the original boundary normal form
q(x)+t on its whole halfspace. -/
theorem squareLift_value {k:ℕ} (hk:k≤4) (c:ℝ) (p:BoundaryPlane) :
    morseNormalForm (hk.trans (by norm_num : 4≤5)) c (squareLift p)=boundaryValue hk c p := by
  have hs : (Real.sqrt (2*(p.2:ℝ)))^2=2*(p.2:ℝ) := Real.sq_sqrt (mul_nonneg (by norm_num) p.2.property)
  interval_cases k
  · simp only [morseNormalForm,boundaryValue,squareLift,Fin.sum_univ_succ,Fin.sum_univ_zero]
    change c+(1/2)*(0+((p.1 0)^2+((p.1 1)^2+((p.1 2)^2+((p.1 3)^2+((Real.sqrt (2*(p.2:ℝ)))^2+0))))))=c+(1/2)*(0+((p.1 0)^2+((p.1 1)^2+((p.1 2)^2+((p.1 3)^2+0)))))+(p.2:ℝ)
    rw [hs]
    ring
  · simp only [morseNormalForm,boundaryValue,squareLift,Fin.sum_univ_succ,Fin.sum_univ_zero]
    change c+(1/2)*((- (p.1 0)^2+0)+((p.1 1)^2+((p.1 2)^2+((p.1 3)^2+((Real.sqrt (2*(p.2:ℝ)))^2+0)))))=c+(1/2)*((- (p.1 0)^2+0)+((p.1 1)^2+((p.1 2)^2+((p.1 3)^2+0))))+(p.2:ℝ)
    rw [hs]
    ring
  · simp only [morseNormalForm,boundaryValue,squareLift,Fin.sum_univ_succ,Fin.sum_univ_zero]
    change c+(1/2)*((- (p.1 0)^2+(- (p.1 1)^2+0))+((p.1 2)^2+((p.1 3)^2+((Real.sqrt (2*(p.2:ℝ)))^2+0))))=c+(1/2)*((- (p.1 0)^2+(- (p.1 1)^2+0))+((p.1 2)^2+((p.1 3)^2+0)))+(p.2:ℝ)
    rw [hs]
    ring
  · simp only [morseNormalForm,boundaryValue,squareLift,Fin.sum_univ_succ,Fin.sum_univ_zero]
    change c+(1/2)*((- (p.1 0)^2+(- (p.1 1)^2+(- (p.1 2)^2+0)))+((p.1 3)^2+((Real.sqrt (2*(p.2:ℝ)))^2+0)))=c+(1/2)*((- (p.1 0)^2+(- (p.1 1)^2+(- (p.1 2)^2+0)))+((p.1 3)^2+0))+(p.2:ℝ)
    rw [hs]
    ring
  · simp only [morseNormalForm,boundaryValue,squareLift,Fin.sum_univ_succ,Fin.sum_univ_zero]
    change c+(1/2)*((- (p.1 0)^2+(- (p.1 1)^2+(- (p.1 2)^2+(- (p.1 3)^2+0))))+((Real.sqrt (2*(p.2:ℝ)))^2+0))=c+(1/2)*((- (p.1 0)^2+(- (p.1 1)^2+(- (p.1 2)^2+(- (p.1 3)^2+0))))+0)+(p.2:ℝ)
    rw [hs]
    ring

private theorem coordinate_value {k:ℕ} (hk:k≤4) (c:ℝ) (y:PositiveModel) :
    morseNormalForm (hk.trans (by norm_num : 4≤5)) c y.val=
      boundaryValue hk c (boundarySquareCoordinates y) := by
  have h := squareLift_value hk c (boundarySquareCoordinates y)
  have he : squareLift (boundarySquareCoordinates y)=y.val :=
    congrArg Subtype.val (boundarySquareCoordinates.symm_apply_apply y)
  rw [he] at h
  exact h

private def flattenHalf (S:Set (MorseModel 5)) :
    {y:MorseModel 5 // y∈S ∧ 0≤y (Fin.last 4)} ≃ₜ {y:PositiveModel // y.val∈S} where
  toFun y := ⟨⟨y.val,y.property.2⟩,y.property.1⟩
  invFun y := ⟨y.val.val,y.property,y.val.property⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

private theorem last_positive {k:ℕ} (hk:k≤4) (y:MorseModel 5) :
    posPart (hk.trans (by norm_num : 4≤5)) y ⟨4-k,by omega⟩=y (Fin.last 4) := by
  change y (posIdx (hk.trans (by norm_num : 4≤5)) ⟨4-k,by omega⟩)=y (Fin.last 4)
  congr 1
  apply Fin.ext
  dsimp [posIdx]
  omega

/-- The entire physical closed half-handle. Its normal radius includes the
nonnegative squared-normal variable, not merely its zero section. -/
def physicalHalfHandle {k:ℕ} (hk:k≤4) (ε r:ℝ) : Set BoundaryPlane :=
  {p | squareLift p∈modelHandle (hk.trans (by norm_num : 4≤5)) ε r}

private theorem negative_squareLift {k:ℕ} (hk:k≤4) (p:BoundaryPlane) :
    negPart (hk.trans (by norm_num : 4≤5)) (squareLift p)=negPart hk p.1 := by
  ext i
  change (squareLift p) (negIdx (hk.trans (by norm_num : 4≤5)) i)=p.1 (negIdx hk i)
  have he : negIdx (hk.trans (by norm_num : 4≤5)) i=(negIdx hk i).castSucc := by
    apply Fin.ext;rfl
  rw [he,squareLift,Fin.snoc_castSucc]

private theorem positive_squareLift_sq {k:ℕ} (hk:k≤4) (p:BoundaryPlane) :
    ‖posPart (hk.trans (by norm_num : 4≤5)) (squareLift p)‖^2=
      ‖posPart hk p.1‖^2+2*(p.2:ℝ) := by
  have h := squareLift_value hk 0 p
  unfold boundaryValue at h
  rw [morseNormalForm_split,negative_squareLift hk p,morseNormalForm_split] at h
  linarith

/-- Explicit set equation for the complete closed physical half-handle. -/
theorem physicalHalfHandle_iff {k:ℕ} (hk:k≤4) (ε r:ℝ) (p:BoundaryPlane) :
    p∈physicalHalfHandle hk ε r ↔
      ‖posPart hk p.1‖^2+2*(p.2:ℝ)≤r^2 ∧
      ‖negPart hk p.1‖^2≤‖posPart hk p.1‖^2+2*(p.2:ℝ)+2*ε := by
  change (‖posPart (hk.trans (by norm_num : 4≤5)) (squareLift p)‖^2≤r^2 ∧
    ‖negPart (hk.trans (by norm_num : 4≤5)) (squareLift p)‖^2≤
      ‖posPart (hk.trans (by norm_num : 4≤5)) (squareLift p)‖^2+2*ε) ↔ _
  rw [negative_squareLift,positive_squareLift_sq]

private def upperCoordinates {k:ℕ} (hk:k≤4) (c b:ℝ) :
    {y:MorseModel 5 // morseNormalForm (hk.trans (by norm_num : 4≤5)) c y≤b ∧
      0≤y (Fin.last 4)} ≃ₜ {p:BoundaryPlane // boundaryValue hk c p≤b} :=
  (flattenHalf (sublevel (morseNormalForm (hk.trans (by norm_num : 4≤5)) c) b)).trans
    (boundarySquareCoordinates.subtype (fun y=>by
      change morseNormalForm _ c y.val≤b ↔ boundaryValue hk c (boundarySquareCoordinates y)≤b
      rw [coordinate_value hk c y]))

private def lowerHandleCoordinates {k:ℕ} (hk:k≤4) (c ε r:ℝ) :
    {y:MorseModel 5 //
      (y∈sublevel (morseNormalForm (hk.trans (by norm_num : 4≤5)) c) (c-ε)∪
        modelHandle (hk.trans (by norm_num : 4≤5)) ε r) ∧ 0≤y (Fin.last 4)} ≃ₜ
    {p:BoundaryPlane // boundaryValue hk c p≤c-ε ∨ p∈physicalHalfHandle hk ε r} :=
  (flattenHalf (sublevel (morseNormalForm (hk.trans (by norm_num : 4≤5)) c) (c-ε)∪
    modelHandle (hk.trans (by norm_num : 4≤5)) ε r)).trans
    (boundarySquareCoordinates.subtype (fun y=>by
      change (morseNormalForm _ c y.val≤c-ε ∨ y.val∈modelHandle _ ε r) ↔ _
      have he : squareLift (boundarySquareCoordinates y)=y.val :=
        congrArg Subtype.val (boundarySquareCoordinates.symm_apply_apply y)
      change _ ↔ boundaryValue hk c (boundarySquareCoordinates y)≤c-ε ∨
        squareLift (boundarySquareCoordinates y)∈modelHandle _ ε r
      rw [he,coordinate_value hk c y]))

/-- Complete ORIGINAL q+t upper-sublevel crossing by the lower sublevel plus
one full closed half-handle. All x and t in the halfspace are included. This
is a homeomorphism of the exact model sets; no boundary smoothness or ambient
localization is inferred. -/
def linearBoundaryModelCrossing {k:ℕ} (hk:k≤4) (c ε r δ:ℝ)
    (hδ:0<δ) (hδr:δ<r^2) :
    {p:BoundaryPlane // boundaryValue hk c p≤c-ε ∨ p∈physicalHalfHandle hk ε r} ≃ₜ
    {p:BoundaryPlane // boundaryValue hk c p≤c+r^2/2} := by
  let hk5 : k≤5 := hk.trans (by norm_num)
  let S := sublevel (morseNormalForm hk5 c) (c-ε)∪modelHandle hk5 ε r
  let T := {y:MorseModel 5 | morseNormalForm hk5 c y≤c+r^2/2}
  have hS : {y:MorseModel 5 | y∈S ∧ 0≤y (Fin.last 4)}=
      {y:MorseModel 5 | y∈S ∧ 0≤posPart hk5 y ⟨4-k,by omega⟩} := by
    ext y
    simp only [Set.mem_ofPred_eq]
    change _ ↔ (y∈S ∧ 0≤posPart (hk.trans (by norm_num : 4≤5)) y ⟨4-k,by omega⟩)
    rw [last_positive hk]
  have hT : {y:MorseModel 5 | y∈T ∧ 0≤posPart hk5 y ⟨4-k,by omega⟩}=
      {y:MorseModel 5 | y∈T ∧ 0≤y (Fin.last 4)} := by
    ext y
    simp only [Set.mem_ofPred_eq]
    change (y∈T ∧ 0≤posPart (hk.trans (by norm_num : 4≤5)) y ⟨4-k,by omega⟩) ↔ _
    rw [last_positive hk]
  exact (lowerHandleCoordinates hk c ε r).symm.trans ((Homeomorph.setCongr hS).trans
    ((boundaryModelCrossing hk5 c ε r δ hδ hδr ⟨4-k,by omega⟩).trans
      ((Homeomorph.setCongr hT).trans (upperCoordinates hk c (c+r^2/2)))))
end Poincare4D.ProperMorseFullSlab
