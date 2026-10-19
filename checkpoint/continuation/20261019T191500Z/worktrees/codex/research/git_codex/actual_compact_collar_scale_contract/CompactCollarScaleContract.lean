import ActualJointRoundingContract

noncomputable section
set_option autoImplicit false
open Set Topology TopologicalSpace
open scoped Manifold ContDiff Classical
namespace Poincare4D.ActualCompactCollarScaleContract
open DifferentialGeometry.Topology.Morse
open DifferentialGeometry.Topology.Morse.ManifoldCellAttachment
open NativeCriticalAttachment ProperMorseHandleAttachment CommonEndCutProducer ProperCobordism
open AllStrataCommonCut HCCommonEndCutContract ActualJointRoundingContract

/-- Pure numerical output of DS073. No map, isotopy, comparison or product
conclusion is an input or field. The same physical cut ε is retained. -/
structure CollarScaleData (ε r R₂ σ : ℝ) where
  L : ℝ
  depth : ℝ
  L_pos : 0<L
  radius_lt : r<L
  source_lt : σ<L^2
  depth_pos : 0<depth
  support_lt : 2*ε+2*L^2+depth<R₂^2

section OneChart
variable {n k : ℕ} {hk : k≤n} {c η : ℝ}
  {H X : Type*} [TopologicalSpace H] [TopologicalSpace X] [ChartedSpace H X]
  {I : ModelWithCorners ℝ (MorseModel n) H} {f : X→ℝ}
  {D : MorseChart n k hk c I f}

/-- Nonvacuity/feasibility check for the exact requested scales. Existing
RoundingData.big already supplies the necessary open interval; no extra
`2*R₀<R₂` hypothesis is introduced. DS073 should reuse this lemma. -/
theorem rounding_gap (q : RoundingData D η) (σ : ℝ)
    (_hσ : 0≤σ) (hσ : σ<q.R₀^2/64) :
    max (q.r^2) σ < q.R₂^2/2-q.ε := by
  have hR02 : q.R₀<q.R₂ := q.R₀_R₁.trans q.R₁_R₂
  have hR2 : 0<q.R₂ := lt_of_le_of_lt q.R₀_nonneg hR02
  have hsq : q.R₀^2<q.R₂^2 := by nlinarith [q.R₀_nonneg]
  have hbig:=q.big
  have hε:=q.ε_pos
  have hδ:=q.δ_pos
  have hr:=sq_nonneg q.r
  apply max_lt <;> nlinarith

/-- CP1: the still-unproved numerical producer to be supplied by DS073. This
is an explicit contract, not an axiom or a theorem and not an extra assumption
of the original Poincaré theorem. It includes σ=0 and arbitrary chart indices. -/
def CompactCollarScaleInput : Prop :=
  ∀ (q : RoundingData D η) (σ : ℝ), 0≤σ → σ<q.R₀^2/64 →
    Nonempty (CollarScaleData q.ε q.r q.R₂ σ)
end OneChart

variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
attribute [local instance] CappedBoundary.cappedChartedSpace TopologicalSpace.Opens.instChartedSpace
variable {U : Opens P} {g : CappedCylinder (U : Set P)→ℝ}
  {f₀ : P→ℝ} {f₁ : U→ℝ} {u v : ℝ} {N : Set (CappedCylinder (U:Set P))}

/-- The exact source positive radius/time energy of the original CutData,
not the auxiliary smoothing width δ. -/
def sourceEnergy (d : CutData) : ℝ := d.R^2*d.s^2+d.e*d.s

/-- CP2 retains the one actual three-stratum JointRoundings, its original
cells, charts, extents and common cut. These fields only choose scalar
support radii and lower collar depths for its next geometric consumer. -/
structure JointCompactCollarScales {F : ProperJointHandles.JointFamily U g f₀ f₁ u v N}
    {c η : ℝ} (A : JointRoundings F c η) where
  interior : ∀p, CollarScaleData (A.qI p).ε (A.qI p).r (A.qI p).R₂
    (sourceEnergy (A.cut.d (.inl p)))
  bottom : ∀p, CollarScaleData (A.qB p).ε (A.qB p).r (A.qB p).R₂
    (sourceEnergy (A.cut.d (.inr (.inl p))))
  top : ∀p, CollarScaleData (A.qT p).ε (A.qT p).r (A.qT p).R₂
    (sourceEnergy (A.cut.d (.inr (.inr p))))
  interior_base : ∀p, 2*(A.qI p).ε+2*(interior p).L^2+(interior p).depth <
    (handleRadius (F.interior.D p.val))^2
  bottom_base : ∀p, 2*(A.qB p).ε+2*(bottom p).L^2+(bottom p).depth <
    (handleRadius (F.bottom.D p.val))^2
  top_base : ∀p, 2*(A.qT p).ε+2*(top p).L^2+(top p).depth <
    (handleRadius (F.top.D p.val))^2
  bottom_physical : ∀p, 2*(A.qB p).ε+2*(bottom p).L^2+(bottom p).depth <
    (F.bottom.e p.val:ℝ)
  top_physical : ∀p, 2*(A.qT p).ε+2*(top p).L^2+(top p).depth <
    (F.top.e p.val:ℝ)

/-- CP2 producer contract. DS072 constructs A; DS073 should instantiate CP1
at its three real sourceEnergy families, then use A.boundI/B/T. Empty strata
are preserved. No new geometric premise is permitted. -/
def JointCompactCollarScaleInput : Prop :=
  ∀ (F : ProperJointHandles.JointFamily U g f₀ f₁ u v N) (c η : ℝ)
    (A : JointRoundings F c η), Nonempty (JointCompactCollarScales A)

end Poincare4D.ActualCompactCollarScaleContract
