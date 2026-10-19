import Poincare4D.FiniteSeamCharts

/-! Every overlap of the actual finite outside/local/seam physical charts
has the proved affine formula with positive real determinant. -/
noncomputable section
set_option autoImplicit false
namespace Poincare4D.FiniteOrientationTransitions
open Set Metric Topology Function
open DifferentialGeometry.Topology GlobalSelfPlumbing GlobalPlumbingSeam
open FiniteNormalGerms
open PlumbingOrientationTransitions (localChange localChange_involutive det_localChange)
variable {n : ℕ}

theorem localChart_ne_outsideInclusion (sign : Fin n → Bool) (k : Fin n)
    (p : GlobalPlumbingInteriorCharts.localSource) (q : FiniteKinkPorts.Outside n) :
    localChart sign k p ≠ FiniteKinkPlumbing.outsideInclusion sign q := by
  intro h
  obtain ⟨a, ha, _⟩ := (FiniteKinkPlumbing.locals_eq_outside_iff sign
    ⟨k, GlobalPlumbingInteriorCharts.localLift (sign k) p⟩ q).mp h
  exact localLift_misses_ports sign k p ⟨a, ha⟩

theorem outsideChart_ne_localsInclusion (sign : Fin n → Bool)
    (p : outsideSource n) (q : FiniteKinkPlumbing.LocalPatches sign) :
    outsideChart sign p ≠ FiniteKinkPlumbing.localsInclusion sign q := by
  intro h
  obtain ⟨a, _, ha⟩ := (FiniteKinkPlumbing.locals_eq_outside_iff sign q (outsideLift p)).mp h.symm
  exact outsideLift_misses_ports p ⟨a, ha⟩

theorem local_seam_coordinates (sign : Fin n → Bool) (k : Fin n)
    (a : FiniteKinkPorts.Label n) (p : GlobalPlumbingInteriorCharts.localSource) (q : Source)
    (h : localChart sign k p = finiteSeamMap sign a q) :
    k = a.1 ∧ (p : Ambient) = localChange (sign k) a.2 (q : Ambient) := by
  have hc : adjunctionCell (FiniteKinkPlumbing.localPorts sign) FiniteKinkGeneratorTubes.commonPort
      ⟨k, GlobalPlumbingInteriorCharts.localLift (sign k) p⟩ = seamLift sign a q :=
    (FiniteKinkGeneratorTubes.isOpenEmbedding_actualMap sign).injective h
  have he := congrArg (FiniteKinkGeneratorTubes.oldMap sign) hc
  rw [FiniteKinkGeneratorTubes.oldMap_local, oldMap_seamLift] at he
  have hk : k = a.1 := congrArg Sigma.fst he
  rcases a with ⟨j,b⟩
  dsimp only at hk
  subst j
  exact ⟨rfl, PlumbingOrientationTransitions.local_seam_coordinates (sign k) b p q
    (eq_of_heq (Sigma.mk.inj he).2)⟩

theorem outside_seam_coordinates (sign : Fin n → Bool) (a : FiniteKinkPorts.Label n)
    (p : outsideSource n) (q : Source)
    (h : outsideChart sign p = finiteSeamMap sign a q) :
    (p : Ambient) = (q : Ambient) + (FiniteKinkPorts.center a, 0) := by
  by_cases hq : q ∈ lowPiece
  · rw [finiteSeamMap_low sign a ⟨q, hq⟩] at h
    exact (outsideChart_ne_localsInclusion sign p
      ⟨a.1, tubeMap (sign a.1) a.2 (lowTube ⟨q, hq⟩)⟩ h).elim
  · rw [finiteSeamMap_high sign a ⟨q, not_low_mem_high hq⟩] at h
    have he := (FiniteKinkPlumbing.isClosedEmbedding_outsideInclusion sign).injective h
    have hp := congrArg outsideCoordinates he
    rw [finiteSeamMap_high_coordinates] at hp
    simpa [outsideCoordinates, outsideLift, Prod.add_def, add_comm] using hp

inductive ChartIndex (n : ℕ) where
  | localPiece (k : Fin n)
  | outside
  | seam (a : FiniteKinkPorts.Label n)

def sourceSet : ChartIndex n → Set Ambient
  | .localPiece _ => GlobalPlumbingInteriorCharts.localSource
  | .outside => outsideSource n
  | .seam _ => GlobalPlumbingSeam.source

theorem isOpen_sourceSet (i : ChartIndex n) : IsOpen (sourceSet i) := by
  cases i with
  | localPiece _ => exact GlobalPlumbingInteriorCharts.isOpen_localSource
  | outside => exact isOpen_outsideSource n
  | seam _ => exact GlobalPlumbingSeam.isOpen_source

def chartMap (sign : Fin n → Bool) : (i : ChartIndex n) → sourceSet i → FiniteKinkPlumbing.Space sign
  | .localPiece k => localChart sign k
  | .outside => outsideChart sign
  | .seam a => finiteSeamMap sign a

theorem isOpenEmbedding_chartMap (sign : Fin n → Bool) (i : ChartIndex n) :
    IsOpenEmbedding (chartMap sign i) := by
  cases i with
  | localPiece k => exact isOpenEmbedding_localChart sign k
  | outside => exact isOpenEmbedding_outsideChart sign
  | seam a => exact isOpenEmbedding_finiteSeamMap sign a

def transitionLinear (sign : Fin n → Bool) : ChartIndex n → ChartIndex n → Ambient ≃L[ℝ] Ambient
  | .localPiece k, .seam a => localChange (sign k) a.2
  | .seam a, .localPiece _ => localChange (sign a.1) a.2
  | _, _ => ContinuousLinearEquiv.refl ℝ Ambient

def transitionOffset : ChartIndex n → ChartIndex n → Ambient
  | .outside, .seam a => (-FiniteKinkPorts.center a, 0)
  | .seam a, .outside => (FiniteKinkPorts.center a, 0)
  | _, _ => 0

def transition (sign : Fin n → Bool) (i j : ChartIndex n) (p : Ambient) : Ambient :=
  transitionLinear sign i j p + transitionOffset i j

theorem det_transitionLinear (sign : Fin n → Bool) (i j : ChartIndex n) :
    (transitionLinear sign i j).toLinearMap.det = 1 := by
  cases i <;> cases j <;> first | exact det_localChange _ _ | exact LinearMap.det_id

/-- The actual quotient collision implies exactly this affine coordinate
change. The case split covers all local, outside, and seam pairs. -/
theorem chartMap_overlap_transition (sign : Fin n → Bool) (i j : ChartIndex n)
    (p : sourceSet i) (q : sourceSet j) (h : chartMap sign i p = chartMap sign j q) :
    (q : Ambient) = transition sign i j (p : Ambient) := by
  cases i with
  | localPiece k =>
    cases j with
    | localPiece j =>
      have he := (FiniteKinkPlumbing.isClosedEmbedding_localsInclusion sign).injective h
      have hk : k = j := congrArg Sigma.fst he
      subst j
      have hp := congrArg Subtype.val ((isOpenEmbedding_localChart sign k).injective h)
      simpa [transition, transitionLinear, transitionOffset] using hp.symm
    | outside => exact (localChart_ne_outsideInclusion sign k p (outsideLift q) h).elim
    | seam a =>
      have he := congrArg (localChange (sign k) a.2) (local_seam_coordinates sign k a p q h).2
      rw [localChange_involutive] at he
      simpa [transition, transitionLinear, transitionOffset] using he.symm
  | outside =>
    cases j with
    | localPiece k =>
      exact (outsideChart_ne_localsInclusion sign p
        ⟨k, GlobalPlumbingInteriorCharts.localLift (sign k) q⟩ h).elim
    | outside =>
      have he := congrArg Subtype.val ((isOpenEmbedding_outsideChart sign).injective h)
      simpa [transition, transitionLinear, transitionOffset] using he.symm
    | seam a =>
      have he := outside_seam_coordinates sign a p q h
      change (q : Ambient) = (p : Ambient) + (-FiniteKinkPorts.center a, 0)
      rw [he]
      apply Prod.ext <;> simp
  | seam a =>
    cases j with
    | localPiece k =>
      obtain ⟨hk,he⟩ := local_seam_coordinates sign k a q p h.symm
      simpa [transition, transitionLinear, transitionOffset, hk] using he
    | outside => exact outside_seam_coordinates sign a q p h.symm
    | seam b =>
      have hab := finiteSeamMap_eq_label sign a b p q h
      subst b
      have he := congrArg Subtype.val ((isOpenEmbedding_finiteSeamMap sign a).injective h)
      simpa [transition, transitionLinear, transitionOffset] using he.symm

theorem hasFDerivAt_transition (sign : Fin n → Bool) (i j : ChartIndex n) (p : Ambient) :
    HasFDerivAt (transition sign i j) (transitionLinear sign i j).toContinuousLinearMap p :=
  (transitionLinear sign i j).toContinuousLinearMap.hasFDerivAt.add_const (transitionOffset i j)

theorem det_fderiv_transition (sign : Fin n → Bool) (i j : ChartIndex n) (p : Ambient) :
    (fderiv ℝ (transition sign i j) p).toLinearMap.det = 1 := by
  rw [(hasFDerivAt_transition sign i j p).fderiv]
  exact det_transitionLinear sign i j

theorem positive_actual_overlap (sign : Fin n → Bool) (i j : ChartIndex n)
    (p : sourceSet i) (q : sourceSet j) (h : chartMap sign i p = chartMap sign j q) :
    (q : Ambient) = transition sign i j (p : Ambient) ∧
      0 < (fderiv ℝ (transition sign i j) (p : Ambient)).toLinearMap.det :=
  ⟨chartMap_overlap_transition sign i j p q h, by rw [det_fderiv_transition]; norm_num⟩

end Poincare4D.FiniteOrientationTransitions
