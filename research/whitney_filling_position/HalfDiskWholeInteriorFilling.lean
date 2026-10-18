import HalfDiskSelfFilling
import FamilyBoundaryCapture
import CompactCapturedOrdinaryPosition
import HalfDiskClearingInputs
import HalfDiskInteriorPositionTransport

/-! Actual raw boundary bands feed the same-map whole-interior construction.
The initial filling need only be continuous with the prescribed boundary values.
No initial capture, interior immersion or general position is assumed. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace Poincare4D.WhitneyFillingPosition
open Set Filter Metric Topology Function
open CoreReembedding CoreReembedding.WhitneyGeneralPosition
open WhitneyBoundaryConsumer WhitneyBoundaryConsumer.HalfDiskParameter
open WhitneyBoundaryRealization CleanArcRealization
open scoped ContDiff Manifold
attribute [local instance 1001] NormedAddCommGroup.toAddCommGroup NormedSpace.toModule AddCommGroup.toAddCommMonoid

theorem exists_halfDisk_whole_interior_filling {ι : Type*} [Finite ι]
    (δ σ : ℂ → Ambient) (f : ι → ℂ → Ambient)
    (hδ : Continuous δ) (hσ : ContDiff ℝ ∞ σ)
    (hboundary : EqOn δ σ halfBoundary)
    (hσimm : ∀ z ∈ halfBoundary, Injective (fderiv ℝ σ z))
    (hσinj : InjOn σ halfBoundary)
    (hf : ∀ i, ContDiff ℝ ∞ (f i)) (hproper : ∀ i, IsProperMap (f i))
    (hfimm : ∀ i u, Injective (fderiv ℝ (f i) u))
    (hfself : ∀ i (p : Ambient), p.1 ≠ p.2 → f i p.1 = f i p.2 →
      Injective (fderiv ℝ (difference (f i) (f i)) p))
    (hkind : ∀ i, Nonempty (PreClearingBandData 𝓘(ℝ,Plane) (f i) σ) ∨
      Disjoint (σ '' halfBoundary) (range (f i)))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ g : ℂ → Ambient, ContDiff ℝ ∞ g ∧
      (∀ z ∈ closedHalfDisk, Injective (fderiv ℝ g z)) ∧
      (∀ z ∈ closedHalfDisk, ‖g z - δ z‖ < ε) ∧
      (∃ J : Set ℂ, IsOpen J ∧ halfBoundary ⊆ J ∧ EqOn g σ J) ∧
      ∃ E : Set ℂ, E.Finite ∧ E ⊆ closedHalfDisk ∧
        (∀ z ∈ closedHalfDisk \ E, ∀ w ∈ closedHalfDisk, g w = g z → w = z) ∧
        (∀ i z, z ∈ openHalfDisk → ∀ u, g z = f i u → z ∉ E) ∧
        (∀ i, {p : Ambient | p.1 ∈ openHalfDisk ∧ g p.1 = f i p.2}.Finite) ∧
        (∀ i p, p.1 ∈ openHalfDisk → g p.1 = f i p.2 →
          Bijective (fderiv ℝ (difference g (f i)) p)) ∧
        (∀ i z, z ∈ openHalfDisk → ∀ u, g z = f i u →
          ∀ v, f i v = f i u → v = u) ∧
        (exceptionalParameters E).Finite ∧
        ContinuousOn (g ∘ phi) (closedBall (0 : ℂ) 1) ∧
        ContDiffOn ℝ ∞ (g ∘ phi) (exceptionalParameters E)ᶜ ∧
        (∀ z : ℂ, ‖z‖ ≤ 1 → z ∉ exceptionalParameters E →
          Injective (fderiv ℝ (g ∘ phi) z)) ∧
        (∀ z : ℂ, ‖z‖ ≤ 1 → z ∉ exceptionalParameters E →
          ∀ w : ℂ, ‖w‖ ≤ 1 → (g ∘ phi) w = (g ∘ phi) z → w = z) ∧
        (g ∘ phi) '' ball (0 : ℂ) 1 = g '' openHalfDisk ∧
        (g ∘ phi) '' sphere (0 : ℂ) 1 = g '' halfBoundary ∧
        (∀ i, {z : ℂ | ‖z‖ < 1 ∧ (g ∘ phi) z ∈ range (f i)}.Finite) ∧
        (∀ i (z : ℂ), ‖z‖ < 1 → ∀ u, (g ∘ phi) z = f i u →
          z ∉ exceptionalParameters E) ∧
        (∀ i, {p : Ambient | ‖p.1‖ < 1 ∧ (g ∘ phi) p.1 = f i p.2}.Finite) ∧
        (∀ i (p : Ambient), ‖p.1‖ < 1 → (g ∘ phi) p.1 = f i p.2 →
          Bijective (fderiv ℝ (difference (g ∘ phi) (f i)) p)) ∧
        (∀ i (z : ℂ), ‖z‖ < 1 → ∀ u, (g ∘ phi) z = f i u →
          ∀ v, f i v = f i u → v = u) := by
  obtain ⟨d,hd,hdimm,hdself,hdsmall,⟨J,hJ,hΓJ,hdσ⟩,_⟩ :=
    exists_halfDisk_self_filling δ σ hδ hσ hboundary hσimm hσinj (half_pos hε)
  obtain ⟨K₀,hK₀,hK₀U,hcapture⟩ :=
    exists_family_boundary_capture f (fun i => (hproper i).isClosedMap) hσ hkind d J hJ hΓJ hdσ
  let γ : Bool → ℝ → Ambient := fun b => if b then σ ∘ UpperArc.circle else fun t => σ (t : ℂ)
  have hγ (b : Bool) : Differentiable ℝ (γ b) := by
    cases b
    · exact (hσ.comp Complex.ofRealCLM.contDiff).differentiable (by simp)
    · exact (hσ.comp UpperArc.contDiff_circle).differentiable (by simp)
  have hcover : ∀ i w, w ∈ closedHalfDisk → w ∉ openHalfDisk → ∀ u,
      d w = f i u → ∃ b t, d w = γ b t := by
    intro _ w hw hn _ _
    have hb : w ∈ halfBoundary := closedHalfDisk_diff_openHalfDisk ▸ ⟨hw,hn⟩
    rw [hdσ (hΓJ hb)]
    rcases halfBoundary_subset_two_curve_ranges hb with ⟨t,ht⟩ | ⟨t,ht⟩
    · exact ⟨false,t,congrArg σ ht.symm⟩
    · exact ⟨true,t,congrArg σ ht.symm⟩
  obtain ⟨g,hg,hgimm,hgsmall,_,E,hE,hES,hunique,hhit,hfinite,htrans,hordinary,
      _,C,hC,hCU,hfixed⟩ :=
    CompactCapturedOrdinaryPosition.exists_captured_ordinary_position d f hd hf hproper
      hfimm hfself isCompact_closedHalfDisk isOpen_openHalfDisk
      openHalfDisk_subset_closedHalfDisk hdimm hdself hK₀ hK₀U hcapture γ hγ hcover (half_pos hε)
  obtain ⟨hpE,hpcont,hpsmooth,hpimm,hpunique,hpint,hpboundary⟩ :=
    parameterized_filling_data (⟨g,hg.continuous⟩ : C(ℂ,Ambient))
      hg.contDiffOn E hE (fun z hz _ => hgimm z hz)
      (fun z hz hne w hw he => hunique z ⟨hz,hne⟩ w hw he)
  obtain ⟨_,hpavoid,hpfinite,hptrans,hpordinary⟩ :=
    HalfDiskInteriorPositionTransport.parameterized_interior_position
      g f hg hf E hE hES hhit hfinite htrans hordinary
  refine ⟨g,hg,hgimm,?_,?_,E,hE,hES,hunique,hhit,hfinite,htrans,hordinary,
    hpE,hpcont,hpsmooth,hpimm,hpunique,hpint,hpboundary,?_,
    hpavoid,hpfinite,hptrans,hpordinary⟩
  · intro z hz
    calc ‖g z-δ z‖ ≤ ‖g z-d z‖+‖d z-δ z‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
         _ < ε/2+ε/2 := add_lt_add (hgsmall z) (hdsmall z hz)
         _ = ε := by ring
  · refine ⟨J\C,hJ.inter hC.isClosed.isOpen_compl,?_,?_⟩
    · intro z hz
      have hz' : z ∈ closedHalfDisk \ openHalfDisk := closedHalfDisk_diff_openHalfDisk.symm ▸ hz
      exact ⟨hΓJ hz,fun hc => hz'.2 (hCU hc)⟩
    · intro z hz
      exact (hfixed z hz.2).self_of_nhds.trans (hdσ hz.1)
  · intro i
    apply finite_parameterized_hits g (range (f i))
    apply ((hfinite i).image Prod.fst).subset
    rintro z ⟨hz,u,hu⟩
    exact ⟨(z,u),⟨hz,hu.symm⟩,rfl⟩

end Poincare4D.WhitneyFillingPosition
