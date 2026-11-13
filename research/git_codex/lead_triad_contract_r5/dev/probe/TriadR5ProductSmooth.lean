import TriadR5ProductTopology

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Topology TopologicalSpace
open scoped Manifold ContDiff ContinuousMap
namespace Poincare4D.TriadContractR5.ProductTopology
open DifferentialGeometry.Topology CompactTriadInterface CompactTriadInterfaceR2 TriadContractR3
variable {P : Type} [TopologicalSpace P] [CompactSpace P] [T2Space P]
  [ChartedSpace (EuclideanHalfSpace 4) P] [IsManifold (𝓡∂ 4) ∞ P]
local notation "X" => P × unitInterval
abbrev I := triadModel

theorem height_smooth : ContMDiff I 𝓘(ℝ,ℝ) ∞ (height (P := P)) :=
  contMDiff_subtypeVal_Icc.comp contMDiff_snd
theorem bottom_smooth : ContMDiff (𝓡∂ 4) I ∞ (bottom (P := P)) :=
  contMDiff_id.prodMk contMDiff_const
theorem top_smooth : ContMDiff (𝓡∂ 4) I ∞ (top (P := P)) :=
  contMDiff_id.prodMk contMDiff_const

theorem bottom_embedding : IsClosedEmbedding (bottom (P := P)) :=
  (bottom (P := P)).continuous.isClosedEmbedding (by intro p q h; exact congrArg Prod.fst h)
theorem top_embedding : IsClosedEmbedding (top (P := P)) :=
  (top (P := P)).continuous.isClosedEmbedding (by intro p q h; exact congrArg Prod.fst h)
theorem bottom_range : range (bottom (P := P)) = lower := by
  ext x
  constructor
  · rintro ⟨p,rfl⟩; rfl
  · intro hx; exact ⟨x.1, by ext <;> simp_all [bottom,lower]⟩
theorem top_range : range (top (P := P)) = upper := by
  ext x
  constructor
  · rintro ⟨p,rfl⟩; rfl
  · intro hx; exact ⟨x.1, by ext <;> simp_all [top,upper]⟩

def lowerCollar : OpenPartialHomeomorph X (P × EuclideanHalfSpace 1) :=
  (Homeomorph.refl P).toOpenPartialHomeomorph.prod
    (chartAt (EuclideanHalfSpace 1) (0 : unitInterval))
def upperCollar : OpenPartialHomeomorph X (P × EuclideanHalfSpace 1) :=
  (Homeomorph.refl P).toOpenPartialHomeomorph.prod
    (chartAt (EuclideanHalfSpace 1) (1 : unitInterval))

theorem lowerCollar_smooth : ContMDiffOn I I ∞ (lowerCollar (P := P)) (lowerCollar (P := P)).source := by
  apply ContMDiffOn.congr (f := Prod.map (id : P → P) _)
    ((contMDiff_id (I := 𝓡∂ 4) (M := P)).contMDiffOn.prodMap
      (contMDiffOn_chart (I := 𝓡∂ 1) (n := ∞) (x := (0 : unitInterval))))
  intro x hx
  rfl
theorem lowerCollar_inverse_smooth :
    ContMDiffOn I I ∞ (lowerCollar (P := P)).symm (lowerCollar (P := P)).target := by
  apply ContMDiffOn.congr (f := Prod.map (id : P → P) _)
    ((contMDiff_id (I := 𝓡∂ 4) (M := P)).contMDiffOn.prodMap
      (contMDiffOn_chart_symm (I := 𝓡∂ 1) (n := ∞) (x := (0 : unitInterval))))
  intro x hx
  rfl
theorem upperCollar_smooth : ContMDiffOn I I ∞ (upperCollar (P := P)) (upperCollar (P := P)).source := by
  apply ContMDiffOn.congr (f := Prod.map (id : P → P) _)
    ((contMDiff_id (I := 𝓡∂ 4) (M := P)).contMDiffOn.prodMap
      (contMDiffOn_chart (I := 𝓡∂ 1) (n := ∞) (x := (1 : unitInterval))))
  intro x hx
  rfl
theorem upperCollar_inverse_smooth :
    ContMDiffOn I I ∞ (upperCollar (P := P)).symm (upperCollar (P := P)).target := by
  apply ContMDiffOn.congr (f := Prod.map (id : P → P) _)
    ((contMDiff_id (I := 𝓡∂ 4) (M := P)).contMDiffOn.prodMap
      (contMDiffOn_chart_symm (I := 𝓡∂ 1) (n := ∞) (x := (1 : unitInterval))))
  intro x hx
  rfl

theorem lowerCollar_source (x : X) : x ∈ (lowerCollar (P := P)).source ↔ (x.2 : ℝ) < 1 := by
  simp [lowerCollar, Icc_chartedSpaceChartAt, IccLeftChart, OpenPartialHomeomorph.prod]
theorem upperCollar_source (x : X) : x ∈ (upperCollar (P := P)).source ↔ 0 < (x.2 : ℝ) := by
  simp [upperCollar, Icc_chartedSpaceChartAt, IccRightChart, OpenPartialHomeomorph.prod]

def normalZero : EuclideanHalfSpace 1 := ⟨0,by simp⟩
theorem lowerCollar_zero (p : P) : (lowerCollar (P := P)).symm (p,normalZero) = (bottom (P := P)) p := by
  simp [lowerCollar,normalZero,bottom,Icc_chartedSpaceChartAt,IccLeftChart,
    OpenPartialHomeomorph.prod]
theorem upperCollar_zero (p : P) : (upperCollar (P := P)).symm (p,normalZero) = (top (P := P)) p := by
  simp [upperCollar,normalZero,top,Icc_chartedSpaceChartAt,IccRightChart,
    OpenPartialHomeomorph.prod]

/-- Finite disjoint families are literally empty. Standard handles are never
requested for an absent label. -/
def cut : Fin 2 → ℝ := ![1/3,2/3]
def cutUnit (i : Fin 2) : unitInterval := ⟨cut i,by fin_cases i <;> norm_num [cut]⟩
def regularCut (i : Fin 2) : X ≃ₜ productCutR2 P (cut i) :=
  productCutHomeomorphR2 _ (by fin_cases i <;> norm_num [cut])
    (by fin_cases i <;> norm_num [cut])
def transport (i : Fin 2) : C(unitInterval × X,X) :=
  ⟨fun z => verticalTransport (cutUnit i) z.1 z.2, by
    unfold verticalTransport vertical compressionFactor
    fun_prop⟩
theorem transport_start (i : Fin 2) (x : X) : (transport (P := P)) i (0,x) = ((regularCut (P := P)) i x).val := by
  exact verticalTransport_start (cutUnit i) x
theorem transport_end (i : Fin 2) (x : X) : (transport (P := P)) i (1,x) = x :=
  verticalTransport_end (cutUnit i) x

def bottomCollar : EndCollar P (faces (P := P)).lower where
  face := (bottom (P := P))
  embedding := (bottom_embedding (P := P))
  range_eq := (bottom_range (P := P))
  smooth := (bottom_smooth (P := P))
  collar := (lowerCollar (P := P))
  zero_target := by
    intro p
    simp [lowerCollar,collarZero,Icc_chartedSpaceChartAt,IccLeftChart,
      OpenPartialHomeomorph.prod]
  zero_eq := (lowerCollar_zero (P := P))
  face_iff := by
    intro x hx
    simp [lowerCollar,faces,lower,Icc_chartedSpaceChartAt,
      IccLeftChart,OpenPartialHomeomorph.prod]
  forward_smooth := (lowerCollar_smooth (P := P))
  inverse_smooth := (lowerCollar_inverse_smooth (P := P))

def topCollar : EndCollar P (faces (P := P)).upper where
  face := (top (P := P))
  embedding := (top_embedding (P := P))
  range_eq := (top_range (P := P))
  smooth := (top_smooth (P := P))
  collar := (upperCollar (P := P))
  zero_target := by
    intro p
    simp [upperCollar,collarZero,Icc_chartedSpaceChartAt,IccRightChart,
      OpenPartialHomeomorph.prod]
  zero_eq := (upperCollar_zero (P := P))
  face_iff := by
    intro x hx
    simp [upperCollar,faces,upper,Icc_chartedSpaceChartAt,
      IccRightChart,OpenPartialHomeomorph.prod]
    constructor
    · intro h; simp [h]
    · intro h; apply Subtype.ext; change (x.2 : ℝ) = 1; linarith
  forward_smooth := (upperCollar_smooth (P := P))
  inverse_smooth := (upperCollar_inverse_smooth (P := P))
theorem height_submersion (x : X) : Surjective (mfderiv I 𝓘(ℝ,ℝ) (height (P := P)) x) := by
  intro r
  change ℝ at r
  have hc : MDifferentiableAt (𝓡∂ 1) 𝓘(ℝ,ℝ) (fun t : unitInterval => (t : ℝ)) x.2 :=
    (contMDiff_subtypeVal_Icc (n := ∞)).mdifferentiableAt (by simp)
  have he : mfderiv I 𝓘(ℝ,ℝ) (height (P := P)) x =
      (mfderiv (𝓡∂ 1) 𝓘(ℝ,ℝ) (fun t : unitInterval => (t : ℝ)) x.2).comp
        (mfderiv I (𝓡∂ 1) Prod.snd x) := by
    exact mfderiv_comp x hc mdifferentiableAt_snd
  rw [he]
  refine ⟨(0,r • (1 : TangentSpace (𝓡∂ 1) x.2)), ?_⟩
  rw [mfderiv_snd]
  change (mfderiv (𝓡∂ 1) 𝓘(ℝ,ℝ) (fun t : unitInterval => (t : ℝ)) x.2)
    (r • (1 : TangentSpace (𝓡∂ 1) x.2)) = r
  rw [map_smul,mfderiv_subtypeVal_Icc_one]
  exact mul_one r


def intervalInterior : OpenPartialHomeomorph unitInterval ℝ where
  toFun := Subtype.val
  invFun := projIcc 0 1 (by norm_num)
  source := {t | (0 : ℝ) < t ∧ (t : ℝ) < 1}
  target := Ioo 0 1
  map_source' := by intro t ht; exact ht
  map_target' := by
    intro t ht
    change (0 : ℝ) < (projIcc 0 1 (by norm_num) t : ℝ) ∧
      (projIcc 0 1 (by norm_num) t : ℝ) < 1
    have he := congrArg Subtype.val (projIcc_of_mem (by norm_num : (0 : ℝ) ≤ 1) (Ioo_subset_Icc_self ht))
    dsimp only at he
    rw [he]
    exact ht
  left_inv' := by intro t ht; exact projIcc_of_mem _ t.property
  right_inv' := by intro t ht; simp [projIcc_of_mem _ (Ioo_subset_Icc_self ht)]
  open_source := (isOpen_lt continuous_const continuous_subtype_val).inter
    (isOpen_lt continuous_subtype_val continuous_const)
  open_target := isOpen_Ioo
  continuousOn_toFun := continuous_subtype_val.continuousOn
  continuousOn_invFun := by fun_prop

def levelCollar : OpenPartialHomeomorph X (P × ℝ) :=
  (Homeomorph.refl P).toOpenPartialHomeomorph.prod intervalInterior

theorem levelCollar_smooth :
    ContMDiffOn I ((𝓡∂ 4).prod 𝓘(ℝ,ℝ)) ∞ (levelCollar (P := P)) (levelCollar (P := P)).source := by
  apply ContMDiffOn.congr (f := Prod.map (id : P → P) (Subtype.val : unitInterval → ℝ))
    ((contMDiff_id (I := 𝓡∂ 4) (M := P)).contMDiffOn.prodMap
      contMDiff_subtypeVal_Icc.contMDiffOn)
  intro x hx; rfl

theorem levelCollar_inverse_smooth :
    ContMDiffOn ((𝓡∂ 4).prod 𝓘(ℝ,ℝ)) I ∞ (levelCollar (P := P)).symm (levelCollar (P := P)).target := by
  apply ContMDiffOn.congr (f := Prod.map (id : P → P) (projIcc 0 1 (by norm_num)))
    ((contMDiff_id (I := 𝓡∂ 4) (M := P)).contMDiffOn.prodMap
      (contMDiffOn_projIcc.mono Ioo_subset_Icc_self))
  intro x hx; rfl

def levelBase : BoundaryFour where
  carrier := P
  topology := inferInstance
  charts := inferInstance
  compact := inferInstance
  hausdorff := inferInstance
  manifold := inferInstance

def cutCollar (i : Fin 2) : TriadContractR5.LevelCollar (height (P := P)) (cut i) where
  base := (levelBase (P := P))
  collar := (levelCollar (P := P))
  level_source := by
    intro x hx
    change (True ∧ ((0 : ℝ) < (x.2 : ℝ) ∧ (x.2 : ℝ) < 1))
    change (x.2 : ℝ) = cut i at hx
    rw [hx]
    fin_cases i <;> norm_num [cut]
  level_target := by
    intro p
    change True ∧ ((0 : ℝ) < cut i ∧ cut i < 1)
    fin_cases i <;> norm_num [cut]
  height_eq := by intro x hx; rfl
  forward_smooth := (levelCollar_smooth (P := P))
  inverse_smooth := (levelCollar_inverse_smooth (P := P))

def regularData : TriadContractR5.Regular (filtration (P := P)) where
  height := (height (P := P))
  smooth := (height_smooth (P := P))
  lower := by intro x hx; change (x.2 : ℝ) = 0; rw [hx]; rfl
  upper := by intro x hx; change (x.2 : ℝ) = 1; rw [hx]; rfl
  cuts := cut
  cut_order := by norm_num [cut]
  regular := by intro i x hx; exact (height_submersion (P := P)) x
  collars := (cutCollar (P := P))
  initial := (regularCut (P := P)) 0
  middle := (regularCut (P := P)) 1
  initial_upper := by
    intro x
    change x.2 = 1 ↔ (cut 0) * (x.2 : ℝ) = cut 0
    constructor
    · intro h; simp [h]
    · intro h; apply Subtype.ext; change (x.2 : ℝ) = 1; norm_num [cut] at h; exact congrArg Subtype.val h
  middle_upper := by
    intro x
    change x.2 = 1 ↔ (cut 1) * (x.2 : ℝ) = cut 1
    constructor
    · intro h; simp [h]
    · intro h; apply Subtype.ext; change (x.2 : ℝ) = 1; norm_num [cut] at h; exact congrArg Subtype.val h
  initial_transport := (transport (P := P)) 0
  middle_transport := (transport (P := P)) 1
  initial_start := (transport_start (P := P)) 0
  initial_end := (transport_end (P := P)) 0
  middle_start := (transport_start (P := P)) 1
  middle_end := (transport_end (P := P)) 1
  initial_fixed := by
    intro t x hx
    apply Prod.ext
    · rfl
    · apply Subtype.ext
      change x.2 = 0 at hx
      change ((1-(t : ℝ))*cut 0+(t : ℝ))*(x.2 : ℝ) = cut 0*(x.2 : ℝ)
      rw [hx]
      simp
  middle_fixed := by
    intro t x hx
    apply Prod.ext
    · rfl
    · apply Subtype.ext
      change x.2 = 0 at hx
      change ((1-(t : ℝ))*cut 1+(t : ℝ))*(x.2 : ℝ) = cut 1*(x.2 : ℝ)
      rw [hx]
      simp


end Poincare4D.TriadContractR5.ProductTopology
