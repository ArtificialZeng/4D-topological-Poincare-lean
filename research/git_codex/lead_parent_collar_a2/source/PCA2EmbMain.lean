import PCA2InjMain
import PCA2Emb

/-! Actual relative block charts, including their closed normal face, and phase bookkeeping. -/
noncomputable section
set_option autoImplicit false
open Set Topology
namespace Poincare4D.ParentCollarLead
namespace PCA2
open ThreeStageSmoothAtlas
open GlobalSelfPlumbing (normalRadius portRadius Ambient)

theorem isOpenEmbedding_cdisk {n : ℕ} (sign : Fin n → Bool) (a : FiniteKinkPorts.Label n) :
    IsOpenEmbedding (cdisk sign a) := by
  refine IsOpenEmbedding.of_continuous_injective_isOpenMap (continuous_cdisk sign a)
    (cdisk_injective sign a) ?_
  intro U hU
  obtain ⟨V,hV,hVU⟩ := isOpen_induced_iff.mp hU
  rw [← hVU]
  exact isOpen_cdisk_image sign a hV

/-- The closed normal face is retained, with its relative topology. -/
def PolarHalf (negative : Bool) : Set (ℂ × ℂ) :=
  {y | jPolarOK negative y ∧ y.1.im ≤ normalRadius}

def polarDisk {n : ℕ} (sign : Fin n → Bool) (a : FiniteKinkPorts.Label n)
    (y : PolarHalf (sign a.1)) : cReg a :=
  ⟨jDisk (sign a.1) (FiniteKinkPorts.center a) y,
    disk_mem_of_polar (sign a.1) a.2 a.1 y y.2.1.1 y.2.1.2.1
      (by rw [abs_of_pos y.2.1.2.2.1]; exact y.2.2)⟩

/-- Conversion from polar half-coordinates to the port disk is an open embedding even on the face. -/
theorem isOpenEmbedding_polarDisk {n : ℕ} (sign : Fin n → Bool) (a : FiniteKinkPorts.Label n) :
    IsOpenEmbedding (polarDisk sign a) := by
  let neg := sign a.1
  let c := FiniteKinkPorts.center a
  have hc : Continuous (polarDisk sign a) :=
    ((contDiff_jDisk neg c).continuous.comp continuous_subtype_val).subtype_mk _
  have hi : Function.Injective (polarDisk sign a) := by
    intro y y' heq
    exact Subtype.ext (jDisk_injOn neg c y.2.1 y'.2.1 (congrArg Subtype.val heq))
  refine IsOpenEmbedding.of_continuous_injective_isOpenMap hc hi ?_
  intro U hU
  obtain ⟨V,hV,hVU⟩ := isOpen_induced_iff.mp hU
  let W := jDiskDom c ∩ jDiskInv neg c ⁻¹' (V ∩ {y | jPolarOK neg y})
  have hci : ContinuousOn (jDiskInv neg c) (jDiskDom c) :=
    fun p hp => (cda_jDiskInv neg c hp).continuousAt.continuousWithinAt
  have hW : IsOpen W := hci.isOpen_inter_preimage (isOpen_jDiskDom c)
    (hV.inter (isOpen_jPolarOK neg))
  have he : polarDisk sign a '' U = Subtype.val ⁻¹' W := by
    ext x
    constructor
    · rintro ⟨y,hy,rfl⟩
      change jDisk neg c y ∈ W
      refine ⟨jDisk_mem_dom neg c y.2.1, ?_⟩
      change jDiskInv neg c (jDisk neg c y) ∈ V ∩ {y | jPolarOK neg y}
      rw [jDiskInv_jDisk neg c y.2.1]
      exact ⟨show (y : ℂ × ℂ) ∈ V from (show y ∈ Subtype.val ⁻¹' V by rw [hVU]; exact hy), y.2.1⟩
    · intro hx
      let y : PolarHalf neg := ⟨jDiskInv neg c x, hx.2.2, by
        rw [jDiskInv_rho]; exact x.2.2.2⟩
      refine ⟨y, ?_, ?_⟩
      · rw [← hVU]
        exact hx.2.1
      · apply Subtype.ext
        exact jDisk_jDiskInv neg c x
  rw [he]
  exact hW.preimage continuous_subtype_val

/-- This is a genuine block-valued chart on a relative half-space, including its closed face. -/
theorem isOpenEmbedding_polarBlock {n : ℕ} (sign : Fin n → Bool) (a : FiniteKinkPorts.Label n) :
    IsOpenEmbedding (fun y : PolarHalf (sign a.1) => cdisk sign a (polarDisk sign a y)) :=
  (isOpenEmbedding_cdisk sign a).comp (isOpenEmbedding_polarDisk sign a)

/-- A block-valued cone embedding reduces exactly to its polar half-space parametrization. -/
theorem polarBlock_comp_iff {X : Type*} [TopologicalSpace X] {n : ℕ}
    (sign : Fin n → Bool) (a : FiniteKinkPorts.Label n) (f : X → PolarHalf (sign a.1)) :
    IsOpenEmbedding (fun x => cdisk sign a (polarDisk sign a (f x))) ↔ IsOpenEmbedding f :=
  (isOpenEmbedding_polarBlock sign a).of_comp_iff f

/-- The integer shift vanishes on a phase window of width one half. -/
theorem phase_window_injective (hJ : junctionSmallTarget) (hI : FundamentalInjectivityProduced hJ)
    {n : ℕ} (sign : Fin n → Bool) (k : Fin n) (N : ℕ) (ε₀ : ℝ) (hε₀ : 0 < ε₀) (τ₀ : ℝ) :
    Function.Injective (fun q :
      (parentSide (ExplicitFiniteGeneratorTubes.radius sign k) (chosenTube hJ sign k ε₀ hε₀).coordinates.ε ∩
        SmoothStageLead.phaseWindow τ₀ : Set (ℂ × ℂ)) => producedMap hJ sign k N ε₀ hε₀ q) := by
  intro q q' heq
  obtain ⟨hζ,him,z,hre⟩ := inj_of_fundamental hJ hI sign k N ε₀ hε₀ q q' q.2.1 q'.2.1 heq
  have ht : |(q : ℂ × ℂ).1.re-τ₀| < 1/4 := q.2.2
  have ht' : |(q' : ℂ × ℂ).1.re-τ₀| < 1/4 := q'.2.2
  obtain ⟨hl,hu⟩ := abs_lt.mp ht
  obtain ⟨hl',hu'⟩ := abs_lt.mp ht'
  have hz0 : (-1 : ℝ) < z := by linarith
  have hz1 : (z : ℝ) < 1 := by linarith
  have hz : z = 0 := by
    have h0 : (-1 : ℤ) < z := by exact_mod_cast hz0
    have h1 : z < (1 : ℤ) := by exact_mod_cast hz1
    omega
  simp only [hz, Int.cast_zero, add_zero] at hre
  exact Subtype.ext (Prod.ext (Complex.ext hre.symm him.symm) hζ.symm)

/-- Exact remaining topological inputs for the actual map, after global injection is available. -/
theorem embProduced_of_continuous_open (hJ : junctionSmallTarget) (hI : FundamentalInjectivityProduced hJ)
    (hc : ∀ (n : ℕ) (sign : Fin n → Bool) (k : Fin n) (N : ℕ) (ε₀ : ℝ) (hε₀ : 0 < ε₀) (τ₀ : ℝ),
      Continuous (fun q :
        (parentSide (ExplicitFiniteGeneratorTubes.radius sign k) (chosenTube hJ sign k ε₀ hε₀).coordinates.ε ∩
          SmoothStageLead.phaseWindow τ₀ : Set (ℂ × ℂ)) => producedMap hJ sign k N ε₀ hε₀ q))
    (ho : ∀ (n : ℕ) (sign : Fin n → Bool) (k : Fin n) (N : ℕ) (ε₀ : ℝ) (hε₀ : 0 < ε₀) (τ₀ : ℝ),
      IsOpenMap (fun q :
        (parentSide (ExplicitFiniteGeneratorTubes.radius sign k) (chosenTube hJ sign k ε₀ hε₀).coordinates.ε ∩
          SmoothStageLead.phaseWindow τ₀ : Set (ℂ × ℂ)) => producedMap hJ sign k N ε₀ hε₀ q)) :
    EmbProduced hJ := by
  intro n sign k N ε₀ hε₀ τ₀
  exact IsOpenEmbedding.of_continuous_injective_isOpenMap (hc n sign k N ε₀ hε₀ τ₀)
    (phase_window_injective hJ hI sign k N ε₀ hε₀ τ₀) (ho n sign k N ε₀ hε₀ τ₀)

end PCA2
end Poincare4D.ParentCollarLead
