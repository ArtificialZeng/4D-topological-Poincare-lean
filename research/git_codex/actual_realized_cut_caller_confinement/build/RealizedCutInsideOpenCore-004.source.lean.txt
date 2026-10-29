import OriginalCompletionNativeInteriorChartsCompat
import RealizedCutInsideOpenTarget

noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualRealizedCutCallerConfinement
open Set Function Filter Metric Topology
open scoped ContDiff Manifold
open ManifoldRelativeImmersion ActualImmersionSelfPairs ActualDoublePointNormalForm ActualDoublePointPlumbing
open ActualGlobalPlumbingCompatibility ActualPlumbingCutPresentation ActualRealizedPlumbingCut
open ActualPlumbingCollisionClassification OriginalRawGenericWhitneyFilling
open ActualImmersedNormalThickening
variable {X : Type} [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]

/-- Uniform positive normal caller bound AFTER the literal map G.H is fixed.
Only its actual product continuity and zero values on compact S are used. -/
lemma fixed_compatible_caller_radius (d : ℂ → X) (S : Set ℂ)
    (P : IsolatedDoublePointPacket d S) (G : CompatiblePlumbingData d S P)
    (hS : IsCompact S) (U : Set X) (hU : IsOpen U) (hImage : d '' S ⊆ U) :
    ∃ δ : ℝ, 0 < δ ∧ MapsTo G.H (S ×ˢ ball (0:ℂ) δ) U := by
  let D := G.Omega ×ˢ ball (0:ℂ) G.rho
  have hD : IsOpen D := G.open_Omega.prod isOpen_ball
  let W := D ∩ G.H ⁻¹' U
  have hW : IsOpen W := G.smooth.continuousOn.isOpen_inter_preimage hD hU
  have hZero : ∀ z ∈ S,(z,0) ∈ W := by
    intro z hz
    refine ⟨⟨G.source_sub hz,mem_ball_self G.rho_pos⟩,?_⟩
    change G.H (z,0) ∈ U
    rw [G.zero z (G.source_sub hz)]
    exact hImage ⟨z,hz,rfl⟩
  obtain ⟨Omega,_hOmega,hSOmega,δ,hδ,hProduct⟩ := compact_source_normal_radius S hS W hW hZero
  exact ⟨δ,hδ,fun p hp => (hProduct ⟨hSOmega hp.1,hp.2⟩).2⟩

/-- Every class of the ENTIRE old realized quotient is handled by actual
realization_mk. CompactParameters uses the closed normal radius r/2. -/
lemma realized_cut_range_in_caller (d : ℂ → X) (S : Set ℂ)
    (P : IsolatedDoublePointPacket d S) (G : CompatiblePlumbingData d S P)
    (U : Set X) (δ a r : ℝ) (ha : CutRadius G a) (Rc : RealizedCut G a r ha)
    (hr : 0 < r) (hrδ : r < δ) (hRoom : MapsTo G.H (S ×ˢ ball (0:ℂ) δ) U) :
    range Rc.realization ⊆ U := by
  rintro x ⟨q,rfl⟩
  refine Quotient.inductionOn q ?_
  intro p
  rw [Rc.realization_mk]
  apply hRoom
  exact ⟨p.property.1,mem_ball_zero_iff.mpr
    ((mem_closedBall_zero_iff.mp p.property.2).trans_lt ((half_lt_self hr).trans hrδ))⟩

/-- Supply an actual full embedded quotient cut using the old realcut producer
at min(rmax,caller bound), with SAME G and actual all-class caller control. -/
theorem realizedCutInsideOpenTarget_holds : realizedCutInsideOpenTarget := by
  intro X _ _ _ _ d S hS P G U hU hImage rmax hrmax
  obtain ⟨δ,hδ,hRoom⟩ := fixed_compatible_caller_radius d S P G hS U hU hImage
  obtain ⟨a,r,ha,hr,hrr,_hconf,_hl,_ho,_hod,_hld,⟨Rc⟩⟩ :=
    actualRealizedCutTarget_holds X d S hS P G (min rmax δ) (lt_min hrmax hδ)
  have hrδ : r < δ := (hrr.trans_le (min_le_left _ _)).trans_le (min_le_right _ _)
  have hrmax' : r < rmax := (hrr.trans_le (min_le_left _ _)).trans_le (min_le_left _ _)
  exact ⟨a,r,ha,hr,lt_min hrmax' (hrr.trans_le (min_le_right _ _)),Rc,
    realized_cut_range_in_caller d S P G U δ a r ha Rc hr hrδ hRoom⟩

end Poincare4D.ActualRealizedCutCallerConfinement
#print axioms Poincare4D.ActualRealizedCutCallerConfinement.realizedCutInsideOpenTarget_holds
