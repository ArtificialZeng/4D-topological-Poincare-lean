import TriadContractR3Target
import InstanceNoHandles

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Topology TopologicalSpace
open scoped Manifold ContDiff ContinuousMap
namespace Poincare4D.TriadContractR3
open DifferentialGeometry.Topology CompactTriadInterface CompactTriadInterfaceR2
namespace ProductInstance
open NoHandles

def faces : Faces X := ⟨lower,upper,lower_closed,upper_closed,horizontal_disjoint⟩

def layer (k : ℕ) : Layer faces faces k 0 where
  inclusion := ContinuousMap.id X
  inclusion_embedding := continuous_id.isClosedEmbedding (fun _ _ h => h)
  attach := ⟨attaching k,continuous_of_discreteTopology⟩
  attach_embedding := by
    apply IsClosedEmbedding.of_continuous_injective_isClosedMap
    · exact continuous_of_discreteTopology
    · intro a; exact a.1.elim0
    · intro s hs
      have he : (attaching k) '' s = ∅ := by ext x; simp [attaching]
      change IsClosed ((attaching k) '' s)
      rw [he]; exact isClosed_empty
  attach_upper := by intro q; exact q.1.elim0
  cells := ⟨cells k,continuous_of_discreteTopology⟩
  cells_embedding := by
    apply IsClosedEmbedding.of_continuous_injective_isClosedMap
    · exact continuous_of_discreteTopology
    · intro a; exact a.1.elim0
    · intro s hs
      have he : (cells k) '' s = ∅ := by ext x; simp [NoHandles.cells]
      change IsClosed ((NoHandles.cells k) '' s)
      rw [he]; exact isClosed_empty
  quotient := emptyRealization k
  old_eq := by intro x; rfl
  cell_eq := by intro q; exact q.1.elim0
  seam := by intro q; exact q.1.elim0
  lower_eq := by simp [faces]
  upper_eq := by
    have ha : (attaching k) '' {q | ‖q.2.val.2.val‖ < 1} = ∅ := by
      ext x; simp [attaching]
    have hc : (NoHandles.cells k) '' {q | q.2 ∈ FreeFace k} = ∅ := by
      ext x; simp [NoHandles.cells]
    simp [ha,hc,faces]

theorem old_eq_univ (k : ℕ) : (layer k).old = (univ : Set X) := by
  ext x; exact ⟨fun _ => trivial,fun _ => ⟨x,rfl⟩⟩

def initialProduct : X ≃ₜ faces.lower × unitInterval where
  toFun := fun x => (⟨(x.1,0),rfl⟩,x.2)
  invFun := fun x => (x.1.val.1,x.2)
  left_inv := by intro x; rfl
  right_inv := by
    intro x
    apply Prod.ext
    · apply Subtype.ext
      apply Prod.ext
      · rfl
      · exact x.1.property.symm
    · rfl
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

def filtration : Filtration (A := X) (B := X) faces where
  initialFaces := faces
  middleFaces := faces
  two := 0
  three := 0
  twoLayer := layer 2
  threeLayer := layer 3
  initialProduct := initialProduct
  initial_lower := by intro x; rfl
  initial_upper := by intro x; rfl
  initial_bottom := by
    intro x hx
    apply Prod.ext
    · rfl
    · exact hx

def homology : Homology filtration where
  orientationTwo := fun j => j.elim0
  orientationThree := fun j => j.elim0
  twoBasis := by
    change (Fin 0 → ℤ) ≃ₗ[ℤ] integralRelativeHomology 2 (layer 2).old
    rw [old_eq_univ]
    exact twoBasis
  threeBasis := by
    change (Fin 0 → ℤ) ≃ₗ[ℤ] integralRelativeHomology 3 (layer 3).old
    rw [old_eq_univ]
    exact threeBasis
  two_generator := by intro j; exact j.elim0
  three_generator := by intro j; exact j.elim0

instance (k n : ℕ) : Subsingleton (integralRelativeHomology n (layer k).old) := by
  rw [old_eq_univ]; infer_instance

def classes : Classes homology where
  map := 0
  square := by
    intro c
    let : Subsingleton (integralRelativeHomology 3 filtration.threeLayer.old) := by
      change Subsingleton (integralRelativeHomology 3 (layer 3).old)
      infer_instance
    exact Subsingleton.elim _ _
  faithful := by
    intro a b h
    let : Subsingleton (integralRelativeHomology 3 faces.lower) :=
      NoHandles.relative_lower_subsingleton 2
    exact Subsingleton.elim a b

def marks : Marks filtration where
  ascending := fun j => j.elim0
  descending := fun j => j.elim0
  ascending_embedding := by intro j; exact j.elim0
  descending_embedding := by intro j; exact j.elim0
  belt_eq := by intro j; exact j.elim0
  foot_eq := by intro j; exact j.elim0

def bottomCollar : EndCollar Sphere4 faces.lower where
  face := bottom
  embedding := bottom_embedding
  range_eq := bottom_range
  smooth := bottom_smooth
  collar := lowerCollar
  zero_target := by
    intro p
    simp [NoHandles.lowerCollar,collarZero,Icc_chartedSpaceChartAt,IccLeftChart,
      OpenPartialHomeomorph.prod]
  zero_eq := lowerCollar_zero
  face_iff := by
    intro x hx
    simp [NoHandles.lowerCollar,faces,lower,Icc_chartedSpaceChartAt,
      IccLeftChart,OpenPartialHomeomorph.prod]
  forward_smooth := lowerCollar_smooth
  inverse_smooth := lowerCollar_inverse_smooth

def topCollar : EndCollar Sphere4 faces.upper where
  face := top
  embedding := top_embedding
  range_eq := top_range
  smooth := top_smooth
  collar := upperCollar
  zero_target := by
    intro p
    simp [NoHandles.upperCollar,collarZero,Icc_chartedSpaceChartAt,IccRightChart,
      OpenPartialHomeomorph.prod]
  zero_eq := upperCollar_zero
  face_iff := by
    intro x hx
    simp [NoHandles.upperCollar,faces,upper,Icc_chartedSpaceChartAt,
      IccRightChart,OpenPartialHomeomorph.prod]
    constructor
    · intro h; simp [h]
    · intro h; apply Subtype.ext; change (x.2 : ℝ) = 1; linarith
  forward_smooth := upperCollar_smooth
  inverse_smooth := upperCollar_inverse_smooth
theorem height_submersion (x : X) : Surjective (mfderiv I 𝓘(ℝ,ℝ) height x) := by
  intro r
  change ℝ at r
  have hc : MDifferentiableAt (𝓡∂ 1) 𝓘(ℝ,ℝ) (fun t : unitInterval => (t : ℝ)) x.2 :=
    (contMDiff_subtypeVal_Icc (n := ∞)).mdifferentiableAt (by simp)
  have he : mfderiv I 𝓘(ℝ,ℝ) height x =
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

def levelCollar : OpenPartialHomeomorph X (Sphere4 × ℝ) :=
  (Homeomorph.refl Sphere4).toOpenPartialHomeomorph.prod intervalInterior

theorem levelCollar_smooth :
    ContMDiffOn I ((𝓡 4).prod 𝓘(ℝ,ℝ)) ∞ levelCollar levelCollar.source := by
  apply ContMDiffOn.congr (f := Prod.map (id : Sphere4 → Sphere4) (Subtype.val : unitInterval → ℝ))
    ((contMDiff_id (I := 𝓡 4) (M := Sphere4)).contMDiffOn.prodMap
      contMDiff_subtypeVal_Icc.contMDiffOn)
  intro x hx; rfl

theorem levelCollar_inverse_smooth :
    ContMDiffOn ((𝓡 4).prod 𝓘(ℝ,ℝ)) I ∞ levelCollar.symm levelCollar.target := by
  apply ContMDiffOn.congr (f := Prod.map (id : Sphere4 → Sphere4) (projIcc 0 1 (by norm_num)))
    ((contMDiff_id (I := 𝓡 4) (M := Sphere4)).contMDiffOn.prodMap
      (contMDiffOn_projIcc.mono Ioo_subset_Icc_self))
  intro x hx; rfl

def levelBase : ClosedFour where
  carrier := Sphere4
  topology := inferInstance
  charts := inferInstance
  compact := inferInstance
  hausdorff := inferInstance
  manifold := inferInstance

def cutCollar (i : Fin 2) : LevelCollar height (cut i) where
  base := levelBase
  collar := levelCollar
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
  forward_smooth := levelCollar_smooth
  inverse_smooth := levelCollar_inverse_smooth

def regularData : Regular filtration where
  height := height
  smooth := height_smooth
  lower := by intro x hx; change (x.2 : ℝ) = 0; rw [hx]; rfl
  upper := by intro x hx; change (x.2 : ℝ) = 1; rw [hx]; rfl
  cuts := cut
  cut_order := by norm_num [cut]
  regular := by intro i x hx; exact height_submersion x
  collars := cutCollar
  initial := regular 0
  middle := regular 1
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
  initial_transport := transport 0
  middle_transport := transport 1
  initial_start := transport_start 0
  initial_end := transport_end 0
  middle_start := transport_start 1
  middle_end := transport_end 1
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

def noHandles : OneTriad X X X Sphere4 Sphere4 where
  compact := inferInstance
  hausdorff := inferInstance
  manifold := inferInstance
  lower_manifold := inferInstance
  upper_manifold := inferInstance
  faces := faces
  boundary_eq := by simpa [NoHandles.side,faces] using intrinsic_boundary
  lowerCollar := bottomCollar
  upperCollar := topCollar
  resident := spherePointR2
  filtration := filtration
  homology := homology
  classes := classes
  marks := marks
  regular := regularData
  twoSmooth := fun j => j.elim0
  threeSmooth := fun j => j.elim0
  two_cells_smooth := by intro j; exact j.elim0
  three_cells_smooth := by intro j; exact j.elim0
  two_cells_tangent := by intro j; exact j.elim0
  three_cells_tangent := by intro j; exact j.elim0
  two_attach_smooth := by intro j; exact j.elim0
  three_attach_smooth := by intro j; exact j.elim0

theorem noHandles_boundary_zero : noHandles.boundary = 0 := by
  change (incidence homology) = (0 : (Fin 0 → ℤ) →ₗ[ℤ] (Fin 0 → ℤ))
  apply LinearMap.ext
  intro v
  funext j
  exact (show Fin 0 from j).elim0
theorem noHandles_nonempty : Nonempty (OneTriad X X X Sphere4 Sphere4) := ⟨noHandles⟩
end ProductInstance
end Poincare4D.TriadContractR3
