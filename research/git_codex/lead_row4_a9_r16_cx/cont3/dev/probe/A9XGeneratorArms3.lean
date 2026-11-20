import A9XGeneratorRead3

noncomputable section
set_option autoImplicit false
open Set Metric Topology
namespace Poincare4D.A9X
open GlobalSelfPlumbing (normalRadius portRadius)
open BoundaryPeriodicLocal (longitudinal localCoordinates polarMap gap leftParameter rightParameter)
open Thm51Rows34 Thm51Rows34.R2

theorem generatorParameter_width (b : Bool) : leftParameter b < rightParameter b := by
  cases b <;> simp only [leftParameter,rightParameter,Bool.false_eq_true,ite_false,ite_true] <;>
    linarith [BoundaryPeriodicLocal.gap_pos,Real.pi_pos]

def generatorTimeAt (b : Bool) (ℓ : ℝ) (h : ℓ ∈ Icc (leftParameter b) (rightParameter b)) :
    unitInterval :=
  ⟨(ℓ - leftParameter b) / (rightParameter b - leftParameter b),
    div_nonneg (sub_nonneg.mpr h.1) (sub_nonneg.mpr (generatorParameter_width b).le),
    (div_le_one (sub_pos.mpr (generatorParameter_width b))).mpr (by linarith [h.2])⟩

theorem generatorTimeAt_read (b : Bool) (ℓ : ℝ)
    (h : ℓ ∈ Icc (leftParameter b) (rightParameter b)) :
    longitudinal b (generatorTimeAt b ℓ h) = ℓ := by
  have hn := (sub_pos.mpr (generatorParameter_width b)).ne'
  simp only [longitudinal,AffineMap.lineMap_apply_ring',generatorTimeAt]
  field_simp
  ring

def generatorLocalFlowCoords (b : Bool) (t u : unitInterval) : FourSpace :=
  BlockSpineConstruction.localCylinder u (generatorLocalCoordinates b t)

theorem generatorLocalFlowCoords_read (b : Bool) (t u : unitInterval) :
    KinkyPlumbing.closedRealization b (by norm_num : normalRadius ≤ portRadius)
      (GlobalPlumbingRetraction.localHomotopy b (unitInterval.symm u,generatorLocalPatch b t)) =
      generatorLocalFlowCoords b t u := by
  have he := BlockSpineConstruction.localCoordinates_homotopy b (generatorLocalPatch b t) u
  change _ = BlockSpineConstruction.localCylinder u
    (KinkyPlumbing.closedRealization b (by norm_num : normalRadius ≤ portRadius) (generatorLocalPatch b t)) at he
  rw [generatorLocalPatch_read] at he
  exact he

private theorem localRim_of_generating (b : Bool) (t : unitInterval) :
    generatorLocalCoordinates b t ∈ BlockSpineConstruction.localRim := by
  obtain ⟨hcross,h₁,h₂⟩ := generatorLocalCoordinates_mem b t
  refine ⟨h₁,h₂,?_⟩
  rcases hcross with hp | hp
  · exact Or.inl ⟨hp.1,le_antisymm hp.2 h₂⟩
  · exact Or.inr ⟨le_antisymm hp.1 h₁,hp.2⟩

private theorem positiveSecondArm_boundary (ℓ : ℝ) (hℓ : 0 ≤ ℓ)
    (h : ℓ ∈ Icc (leftParameter false) (rightParameter false)) :
    generatorLocalCoordinates false (generatorTimeAt false ℓ h) =
      (normalRadius • (Circle.exp (Real.pi/2) : ℂ),
        (normalRadius + ℓ) • (Circle.exp (Real.pi/2) : ℂ)) := by
  rw [generatorLocalCoordinates,generatorTimeAt_read]
  have he : localCoordinates false (ℓ,0,0) = (-ℓ,Real.pi/2,Real.pi/2) := by
    change (-ℓ,Real.pi/2 + 0/2 + (1:ℝ) * BoundaryPeriodicLocal.weight (-ℓ) * 0,
      -(1:ℝ) * (Real.pi/2 + 0/2) + Real.pi + (1-BoundaryPeriodicLocal.weight (-ℓ))*0) = _
    refine Prod.ext rfl (Prod.ext ?_ ?_) <;> dsimp only <;> ring
  rw [he]
  simp [polarMap,LocalPlumbingBoundary.firstRadius,LocalPlumbingBoundary.secondRadius,
    max_eq_right (neg_nonpos.mpr hℓ),max_eq_left hℓ]

private theorem leftFlow (v : FourSpace) (u : unitInterval)
    (hv : v ∈ BlockSpineConstruction.localRim) (hov : ‖v.2‖ ≤ ‖v.1‖)
    (α η : ℝ) (hη : 0 ≤ η)
    (h₁ : v.1 = (normalRadius + η) • (Circle.exp α : ℂ))
    (h₂ : v.2 = normalRadius • (Circle.exp α : ℂ)) :
    BlockSpineConstruction.localCylinder u v =
      (((u : ℝ) * normalRadius + (2 - (u : ℝ)) * η) • (Circle.exp α : ℂ),
        ((u : ℝ) * normalRadius) • (Circle.exp α : ℂ)) := by
  rw [BlockSpineConstruction.localCylinder_arm _ _ hv hov]
  have hn : 0 < normalRadius + η := by norm_num [normalRadius]; linarith
  have hvn : ‖v.1‖ = normalRadius + η := by
    rw [h₁,norm_smul,Real.norm_of_nonneg hn.le,Circle.norm_coe,mul_one]
  rw [hvn,h₁,h₂,smul_smul,smul_smul]
  apply Prod.ext
  · congr 1
    field_simp [hn.ne']
    ring
  · rfl

theorem positiveSecondArm_flow (ℓ : ℝ) (hℓ : 0 ≤ ℓ)
    (h : ℓ ∈ Icc (leftParameter false) (rightParameter false)) (u : unitInterval) :
    generatorLocalFlowCoords false (generatorTimeAt false ℓ h) u =
      (((u : ℝ) * normalRadius) • (Circle.exp (Real.pi/2) : ℂ),
        ((u : ℝ) * normalRadius + (2 - (u : ℝ)) * ℓ) • (Circle.exp (Real.pi/2) : ℂ)) := by
  let v := generatorLocalCoordinates false (generatorTimeAt false ℓ h)
  have hv := positiveSecondArm_boundary ℓ hℓ h
  have hr : v.swap ∈ BlockSpineConstruction.localRim :=
    BlockSpineConstruction.localRim_swap v (localRim_of_generating false _)
  have h₁ : v.swap.1 = (normalRadius + ℓ) • (Circle.exp (Real.pi/2) : ℂ) :=
    congrArg Prod.snd hv
  have h₂ : v.swap.2 = normalRadius • (Circle.exp (Real.pi/2) : ℂ) :=
    congrArg Prod.fst hv
  have hov : ‖v.swap.2‖ ≤ ‖v.swap.1‖ := by
    rw [h₁,h₂,norm_smul,norm_smul,Circle.norm_coe,mul_one,mul_one,
      Real.norm_of_nonneg (by norm_num [normalRadius]),Real.norm_of_nonneg (by
        norm_num [normalRadius]; linarith)]
    linarith
  have he := leftFlow v.swap u hr hov (Real.pi/2) ℓ hℓ h₁ h₂
  rw [BlockSpineConstruction.localCylinder_swap] at he
  exact congrArg Prod.swap he

theorem negativeLeft_boundary (ℓ : ℝ) (hℓ : ℓ ≤ Real.pi/2)
    (h : ℓ ∈ Icc (leftParameter true) (rightParameter true)) :
    generatorLocalCoordinates true (generatorTimeAt true ℓ h) =
      ((normalRadius + (Real.pi/2 - ℓ)) • (Circle.exp (Real.pi/2) : ℂ),
        normalRadius • (Circle.exp (Real.pi/2) : ℂ)) := by
  rw [generatorLocalCoordinates,generatorTimeAt_read]
  have he : localCoordinates true (ℓ,0,0) = (Real.pi/2 - ℓ,Real.pi/2,Real.pi/2) := by
    have hzero : ℓ + 0 / 2 ≤ Real.pi / 2 := by simpa using hℓ
    let σ := (BoundaryLocalFlowbox.graph (ℓ+0/2)-ℓ+0/2)/2
    let φ := (BoundaryLocalFlowbox.graph (ℓ+0/2)+ℓ+3*0/2)/2
    change (σ,φ + (-1:ℝ) * BoundaryPeriodicLocal.weight σ * 0,
      -(-1:ℝ)*φ + 0 + (1-BoundaryPeriodicLocal.weight σ)*0) = _
    dsimp only [σ,φ]
    rw [BoundaryLocalFlowbox.graph_left hzero]
    refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> dsimp only <;> ring
  rw [he]
  simp [polarMap,LocalPlumbingBoundary.firstRadius,LocalPlumbingBoundary.secondRadius,hℓ]

theorem negativeMiddle_boundary (ℓ : ℝ) (hl : Real.pi/2 ≤ ℓ) (hu : ℓ ≤ 3*Real.pi/2)
    (h : ℓ ∈ Icc (leftParameter true) (rightParameter true)) :
    generatorLocalCoordinates true (generatorTimeAt true ℓ h) =
      (normalRadius • (Circle.exp ℓ : ℂ),normalRadius • (Circle.exp ℓ : ℂ)) := by
  rw [generatorLocalCoordinates,generatorTimeAt_read]
  have he : localCoordinates true (ℓ,0,0) = (0,ℓ,ℓ) := by
    have h₁ : Real.pi / 2 ≤ ℓ + 0 / 2 := by simpa using hl
    have h₂ : ℓ + 0 / 2 ≤ 3*Real.pi/2 := by simpa using hu
    let σ := (BoundaryLocalFlowbox.graph (ℓ+0/2)-ℓ+0/2)/2
    let φ := (BoundaryLocalFlowbox.graph (ℓ+0/2)+ℓ+3*0/2)/2
    change (σ,φ + (-1:ℝ) * BoundaryPeriodicLocal.weight σ * 0,
      -(-1:ℝ)*φ + 0 + (1-BoundaryPeriodicLocal.weight σ)*0) = _
    dsimp only [σ,φ]
    rw [BoundaryLocalFlowbox.graph_middle h₁ h₂]
    refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> dsimp only <;> ring
  rw [he]
  simp [polarMap,LocalPlumbingBoundary.firstRadius,LocalPlumbingBoundary.secondRadius]

theorem negativeLeft_flow (ℓ : ℝ) (hℓ : ℓ ≤ Real.pi/2)
    (h : ℓ ∈ Icc (leftParameter true) (rightParameter true)) (u : unitInterval) :
    generatorLocalFlowCoords true (generatorTimeAt true ℓ h) u =
      (((u : ℝ) * normalRadius + (2 - (u : ℝ)) * (Real.pi/2 - ℓ)) • (Circle.exp (Real.pi/2) : ℂ),
        ((u : ℝ) * normalRadius) • (Circle.exp (Real.pi/2) : ℂ)) := by
  let v := generatorLocalCoordinates true (generatorTimeAt true ℓ h)
  have he := negativeLeft_boundary ℓ hℓ h
  have h₁ := congrArg Prod.fst he
  have h₂ := congrArg Prod.snd he
  have hov : ‖v.2‖ ≤ ‖v.1‖ := by
    change ‖(generatorLocalCoordinates true (generatorTimeAt true ℓ h)).2‖ ≤
      ‖(generatorLocalCoordinates true (generatorTimeAt true ℓ h)).1‖
    rw [he,norm_smul,norm_smul,Circle.norm_coe,mul_one,mul_one,
      Real.norm_of_nonneg (by norm_num [normalRadius]),Real.norm_of_nonneg (by
        norm_num [normalRadius]; linarith)]
    linarith
  exact leftFlow v u (localRim_of_generating true _) hov (Real.pi/2) _ (sub_nonneg.mpr hℓ) h₁ h₂

theorem negativeMiddle_flow (ℓ : ℝ) (hl : Real.pi/2 ≤ ℓ) (hu : ℓ ≤ 3*Real.pi/2)
    (h : ℓ ∈ Icc (leftParameter true) (rightParameter true)) (u : unitInterval) :
    generatorLocalFlowCoords true (generatorTimeAt true ℓ h) u =
      (((u : ℝ) * normalRadius) • (Circle.exp ℓ : ℂ),
        ((u : ℝ) * normalRadius) • (Circle.exp ℓ : ℂ)) := by
  let v := generatorLocalCoordinates true (generatorTimeAt true ℓ h)
  have he := negativeMiddle_boundary ℓ hl hu h
  have hov : ‖v.2‖ ≤ ‖v.1‖ := by dsimp [v]; rw [he]
  have h₁ : v.1 = (normalRadius + 0) • (Circle.exp ℓ : ℂ) := by
    rw [add_zero]
    exact congrArg Prod.fst he
  have hflow := leftFlow v u (localRim_of_generating true _) hov ℓ 0 le_rfl h₁ (congrArg Prod.snd he)
  rw [mul_zero,add_zero] at hflow
  exact hflow

end Poincare4D.A9X
