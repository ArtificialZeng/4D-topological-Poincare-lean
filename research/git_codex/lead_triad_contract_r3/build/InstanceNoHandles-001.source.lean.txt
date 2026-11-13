import TriadRegularizationR2
import ProductCollarComparisonR2
import Mathlib.Geometry.Manifold.Instances.Icc
import DifferentialGeometry.External.CanonicalTopology.Topology.Homology.RelativeVanishing

/-! Plain data for the smooth product triad and its empty characteristic
attachment filtration. Regular realizations are separate cut homeomorphisms. -/
noncomputable section
set_option autoImplicit false
open Set Function Topology TopologicalSpace
open scoped Manifold ContDiff ContinuousMap
namespace Poincare4D.TriadContractR3.NoHandles
open DifferentialGeometry.Topology
open CompactTriadInterface CompactTriadInterfaceR2
abbrev X := Sphere4 × unitInterval
abbrev I := (𝓡 4).prod (𝓡∂ 1)
abbrev E := EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 1)
instance : IsManifold I ∞ X := inferInstance
instance : CompactSpace X := inferInstance

def lower : Set X := {x | x.2 = 0}
def upper : Set X := {x | x.2 = 1}
def side : Set X := ∅
def height : C(X,ℝ) := ⟨fun x => (x.2 : ℝ), by fun_prop⟩
def bottom : C(Sphere4,X) := ⟨fun p => (p,0), by fun_prop⟩
def top : C(Sphere4,X) := ⟨fun p => (p,1), by fun_prop⟩

theorem dimension : Module.finrank ℝ E = 5 := by simp [E]
theorem height_smooth : ContMDiff I 𝓘(ℝ,ℝ) ∞ height :=
  contMDiff_subtypeVal_Icc.comp contMDiff_snd
theorem bottom_smooth : ContMDiff (𝓡 4) I ∞ bottom :=
  contMDiff_id.prodMk contMDiff_const
theorem top_smooth : ContMDiff (𝓡 4) I ∞ top :=
  contMDiff_id.prodMk contMDiff_const

theorem lower_closed : IsClosed lower := isClosed_eq continuous_snd continuous_const
theorem upper_closed : IsClosed upper := isClosed_eq continuous_snd continuous_const
theorem side_closed : IsClosed side := isClosed_empty
theorem horizontal_disjoint : Disjoint lower upper := by
  rw [Set.disjoint_left]
  intro x hx hy
  have h : (0 : unitInterval) = 1 := hx.symm.trans hy
  exact zero_ne_one h

theorem intrinsic_boundary : I.boundary X = lower ∪ upper ∪ side := by
  rw [boundary_product (𝓡 4)]
  ext x
  change (x.1 ∈ (univ : Set Sphere4) ∧ x.2 ∈ ({(⊥ : unitInterval),⊤} : Set unitInterval)) ↔
    ((x.2 = 0 ∨ x.2 = 1) ∨ False)
  have h0 : (⊥ : unitInterval) = 0 := Subtype.ext rfl
  have h1 : (⊤ : unitInterval) = 1 := Subtype.ext rfl
  simp [h0,h1]


theorem bottom_embedding : IsClosedEmbedding bottom :=
  bottom.continuous.isClosedEmbedding (by intro p q h; exact congrArg Prod.fst h)
theorem top_embedding : IsClosedEmbedding top :=
  top.continuous.isClosedEmbedding (by intro p q h; exact congrArg Prod.fst h)
theorem bottom_range : range bottom = lower := by
  ext x
  constructor
  · rintro ⟨p,rfl⟩; rfl
  · intro hx; exact ⟨x.1, by ext <;> simp_all [bottom,lower]⟩
theorem top_range : range top = upper := by
  ext x
  constructor
  · rintro ⟨p,rfl⟩; rfl
  · intro hx; exact ⟨x.1, by ext <;> simp_all [top,upper]⟩

def lowerCollar : OpenPartialHomeomorph X (Sphere4 × EuclideanHalfSpace 1) :=
  (Homeomorph.refl Sphere4).toOpenPartialHomeomorph.prod
    (chartAt (EuclideanHalfSpace 1) (0 : unitInterval))
def upperCollar : OpenPartialHomeomorph X (Sphere4 × EuclideanHalfSpace 1) :=
  (Homeomorph.refl Sphere4).toOpenPartialHomeomorph.prod
    (chartAt (EuclideanHalfSpace 1) (1 : unitInterval))

theorem lowerCollar_smooth : ContMDiffOn I I ∞ lowerCollar lowerCollar.source := by
  apply ContMDiffOn.congr (f := Prod.map (id : Sphere4 → Sphere4) _)
    ((contMDiff_id (I := 𝓡 4) (M := Sphere4)).contMDiffOn.prodMap
      (contMDiffOn_chart (I := 𝓡∂ 1) (n := ∞) (x := (0 : unitInterval))))
  intro x hx
  rfl
theorem lowerCollar_inverse_smooth :
    ContMDiffOn I I ∞ lowerCollar.symm lowerCollar.target := by
  apply ContMDiffOn.congr (f := Prod.map (id : Sphere4 → Sphere4) _)
    ((contMDiff_id (I := 𝓡 4) (M := Sphere4)).contMDiffOn.prodMap
      (contMDiffOn_chart_symm (I := 𝓡∂ 1) (n := ∞) (x := (0 : unitInterval))))
  intro x hx
  rfl
theorem upperCollar_smooth : ContMDiffOn I I ∞ upperCollar upperCollar.source := by
  apply ContMDiffOn.congr (f := Prod.map (id : Sphere4 → Sphere4) _)
    ((contMDiff_id (I := 𝓡 4) (M := Sphere4)).contMDiffOn.prodMap
      (contMDiffOn_chart (I := 𝓡∂ 1) (n := ∞) (x := (1 : unitInterval))))
  intro x hx
  rfl
theorem upperCollar_inverse_smooth :
    ContMDiffOn I I ∞ upperCollar.symm upperCollar.target := by
  apply ContMDiffOn.congr (f := Prod.map (id : Sphere4 → Sphere4) _)
    ((contMDiff_id (I := 𝓡 4) (M := Sphere4)).contMDiffOn.prodMap
      (contMDiffOn_chart_symm (I := 𝓡∂ 1) (n := ∞) (x := (1 : unitInterval))))
  intro x hx
  rfl

theorem lowerCollar_source (x : X) : x ∈ lowerCollar.source ↔ (x.2 : ℝ) < 1 := by
  simp [lowerCollar, Icc_chartedSpaceChartAt, IccLeftChart, OpenPartialHomeomorph.prod]
theorem upperCollar_source (x : X) : x ∈ upperCollar.source ↔ 0 < (x.2 : ℝ) := by
  simp [upperCollar, Icc_chartedSpaceChartAt, IccRightChart, OpenPartialHomeomorph.prod]

def normalZero : EuclideanHalfSpace 1 := ⟨0,by simp⟩
theorem lowerCollar_zero (p : Sphere4) : lowerCollar.symm (p,normalZero) = bottom p := by
  simp [lowerCollar,normalZero,bottom,Icc_chartedSpaceChartAt,IccLeftChart,
    OpenPartialHomeomorph.prod]
theorem upperCollar_zero (p : Sphere4) : upperCollar.symm (p,normalZero) = top p := by
  simp [upperCollar,normalZero,top,Icc_chartedSpaceChartAt,IccRightChart,
    OpenPartialHomeomorph.prod]

/-- Finite disjoint families are literally empty. Standard handles are never
requested for an absent label. -/
def two : ℕ := 0
def three : ℕ := 0
def footInclusion (k : ℕ) (q : Fin 0 × Foot k) : Fin 0 × Handle k := (q.1,q.2.val)
def attaching (k : ℕ) : Fin 0 × Foot k → X := fun q => q.1.elim0
def cells (k : ℕ) : Fin 0 × Handle k → X := fun q => q.1.elim0

def emptyRealization (k : ℕ) : AdjunctionSpace (footInclusion k) (attaching k) ≃ₜ X where
  toFun := Quot.lift (Sum.elim (cells k) id) (by rintro _ _ ⟨q,_⟩; exact q.1.elim0)
  invFun := adjunctionLower (attaching k)
  left_inv := by
    intro q
    induction q using Quot.inductionOn with
    | h a => cases a with
      | inl a => exact a.1.elim0
      | inr x => rfl
  right_inv := by intro x; rfl
  continuous_toFun := continuous_adjunction_lift _ _ _
    (continuous_sum_dom.mpr ⟨continuous_of_discreteTopology,continuous_id⟩)
  continuous_invFun := continuous_adjunctionLower _ _

theorem emptyRealization_lower (k : ℕ) (x : X) :
    emptyRealization k (adjunctionLower (attaching k) x) = x := rfl

def cut : Fin 2 → ℝ := ![1/3,2/3]
def regular (i : Fin 2) : X ≃ₜ productCutR2 Sphere4 (cut i) :=
  productCutHomeomorphR2 _ (by fin_cases i <;> norm_num [cut])
    (by fin_cases i <;> norm_num [cut])
def transport (i : Fin 2) : C(unitInterval × X,X) :=
  productTransportR2 (cut i) (by fin_cases i <;> norm_num [cut])
    (by fin_cases i <;> norm_num [cut])
theorem transport_start (i : Fin 2) (x : X) : transport i (0,x) = (regular i x).val :=
  productTransport_startR2 (cut i) _ _ x
theorem transport_end (i : Fin 2) (x : X) : transport i (1,x) = x :=
  productTransport_endR2 (cut i) _ _ x
theorem transport_fixed_lower (i : Fin 2) (t : unitInterval) (p : Sphere4) :
    transport i (t,bottom p) = bottom p := productTransport_lowerR2 (cut i) _ _ t p

/-- Canonical characteristic pair homology for the empty layers. -/
instance pair_subsingleton (n : ℕ) : Subsingleton (integralRelativeHomology n (univ : Set X)) :=
  integralRelativeHomology_univ_subsingleton n

def twoBasis : (Fin 0 → ℤ) ≃ₗ[ℤ] integralRelativeHomology 2 (univ : Set X) :=
  LinearEquiv.ofSubsingleton _ _
def threeBasis : (Fin 0 → ℤ) ≃ₗ[ℤ] integralRelativeHomology 3 (univ : Set X) :=
  LinearEquiv.ofSubsingleton _ _
def wholePull : C((univ : Set X),X) := singularSubspaceInclusion univ

def incidence : (Fin 0 → ℤ) →ₗ[ℤ] (Fin 0 → ℤ) :=
  twoBasis.symm.toLinearMap.comp ((integralAbsoluteToRelative 2 (univ : Set X)).comp
    ((integralSingularHomologyMap 2 wholePull).comp
      ((integralRelativeConnecting 2 (univ : Set X)).comp threeBasis.toLinearMap)))
theorem incidence_zero : incidence = 0 := Subsingleton.elim _ _

def retractLower : C(X,lower) := ⟨fun x => ⟨(x.1,0),rfl⟩,by fun_prop⟩
def lowerEquiv : lower ≃ₕ X where
  toFun := singularSubspaceInclusion lower
  invFun := retractLower
  left_inv := ⟨{
    toFun := fun z => z.2
    continuous_toFun := continuous_snd
    map_zero_left := by
      intro a
      apply Subtype.ext
      apply Prod.ext
      · rfl
      · exact a.property
    map_one_left := by intro a; rfl }⟩
  right_inv := ⟨{
    toFun := fun z => (z.2.1,⟨(z.1 : ℝ)*(z.2.2 : ℝ),by
      constructor
      · exact mul_nonneg z.1.property.1 z.2.2.property.1
      · nlinarith [z.1.property.1,z.1.property.2,z.2.2.property.1,z.2.2.property.2]⟩)
    continuous_toFun := by fun_prop
    map_zero_left := by
      intro x; apply Prod.ext; rfl; apply Subtype.ext
      simp [singularSubspaceInclusion,retractLower]
    map_one_left := by intro x; apply Prod.ext; rfl; apply Subtype.ext; simp }⟩

theorem relative_lower_subsingleton (n : ℕ) :
    Subsingleton (integralRelativeHomology (n+1) lower) := by
  have hi : Injective (integralSingularHomologyMap n (singularSubspaceInclusion lower)) :=
    (integralSingularHomologyHomotopyEquiv n lowerEquiv).injective
  have hs : Surjective (integralSingularHomologyMap (n+1) (singularSubspaceInclusion lower)) :=
    (integralSingularHomologyHomotopyEquiv (n+1) lowerEquiv).surjective
  have hz (z : integralRelativeHomology (n+1) lower) : z = 0 := by
    have hd : integralRelativeConnecting n lower z = 0 := by
      apply hi
      simpa using (integralRelative_exact_subspace n lower).apply_apply_eq_zero z
    obtain ⟨a,rfl⟩ := (integralRelative_exact_relative n lower z).mp hd
    obtain ⟨b,rfl⟩ := hs a
    exact (integralRelative_exact_absolute (n+1) lower).apply_apply_eq_zero b
  exact ⟨fun a b => (hz a).trans (hz b).symm⟩

instance : Subsingleton (integralRelativeHomology 3 lower) := relative_lower_subsingleton 2

def classes : LinearMap.ker incidence →ₗ[ℤ] integralRelativeHomology 3 lower := 0
def lowerToMiddle : integralRelativeHomology 3 lower →ₗ[ℤ]
    integralRelativeHomology 3 (univ : Set X) :=
  integralRelativeHomologyMap 3 (ContinuousMap.id X) (by intro x hx; trivial)
theorem classes_square (c : LinearMap.ker incidence) :
    lowerToMiddle (classes c) = threeBasis c.val := Subsingleton.elim _ _
theorem lowerToMiddle_injective : Injective lowerToMiddle := fun a b _ => Subsingleton.elim a b

theorem resident : (spherePointR2, (0 : unitInterval)) ∈ lower := rfl
end Poincare4D.TriadContractR3.NoHandles
