import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4PreparedBase4D

set_option maxSynthPendingDepth 3


set_option autoImplicit false

noncomputable section

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ,Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type} {η_fill : ControlRadius}
  {P : TwoScaleGenuineSmoothCInfDETInput r (p1aGeometricRadius η_fill) K ι}

namespace P1APreparedStage3Output

/-- Additional genericity required of the actual Whitney producer. -/
def CrossGeneric (Q : P1APreparedStage3Output η_fill P) : Prop :=
  ∀ k l : Q.S.κ, k ≠ l → ∀ x y : ClosedD2,
    IsManifoldTransverseAt 4 (discCoreMap4D (Q.S.whitney k))
      (discCoreMap4D (Q.S.whitney l)) x.1 y.1

/-- The actual surgery preimages are placed away from the protected inner
collar during geometric Whitney completion. -/
def BadCentral (Q : P1APreparedStage3Output η_fill P) : Prop :=
  ∀ k : Q.S.κ, ∀ x ∈ Q.whitneyBad k, ‖(x:Euc 2)‖ < 1/2

/-- A full-width extension band of the prescribed inner collar is prepared
before thinning the rest of the normal framing. Nonzero-normal coincidences
on this band or with the central core are excluded. -/
def BandReady (Q : P1APreparedStage3Output η_fill P) (k : Q.S.κ) (a : ℝ) : Prop :=
  0 < a ∧ a < 1/2 ∧
  ∀ p q : StandardHandle,
    ((p.2:Euc 2)=0 ∨ a ≤ ‖(p.1:Euc 2)‖) →
    ((q.2:Euc 2)=0 ∨ a ≤ ‖(q.1:Euc 2)‖) →
    ((p.2:Euc 2) ≠ 0 ∨ (q.2:Euc 2) ≠ 0) →
    (Q.S.whitney k).framing p = (Q.S.whitney k).framing q → p = q

end P1APreparedStage3Output

/-- The actual finite puncture centres and radius upper bounds provided by
the proved selection theorem. These are constructive outputs, not residual
hypotheses on the Whitney producer or the torus geometry. -/
structure P1APunctureChoice (Q : P1APreparedStage3Output η_fill P) (k : Q.S.κ) where
  g : ℕ
  hg : 1 ≤ g
  u : Fin g → Euc 2
  radiusMax : Fin g → ℝ
  radiusMax_pos : ∀ j, 0 < radiusMax j
  half : ∀ j, ‖u j‖ + radiusMax j < 1/2
  gap : Pairwise (fun i j => radiusMax i + radiusMax j < ‖u i - u j‖)
  hits : ∀ x ∈ Q.whitneyBad k, ∃ j, u j = (x:Euc 2)

/-- Choose the proved puncture data from the selected, generic Whitney output. -/
def P1APreparedStage3Output.choosePunctures
    (Q : P1APreparedStage3Output η_fill P) (hCross : Q.CrossGeneric) (hAway : Q.BadCentral)
    (k : Q.S.κ) : P1APunctureChoice Q k :=
  Classical.choice (show Nonempty (P1APunctureChoice Q k) from by
    obtain ⟨g,u,δ,hg,hpos,hhalf,hgap,hhits,_,_⟩ :=
      Q.exists_whitney_punctures hCross k (hAway k)
    exact ⟨⟨g,hg,u,δ,hpos,hhalf,hgap,hhits⟩⟩)

namespace P1APunctureChoice

variable {Q : P1APreparedStage3Output η_fill P} {k : Q.S.κ}
    (C : P1APunctureChoice Q k)

/-- Toroidal tubing is free to use arbitrarily small *positive* radii
within the proved bounds. In particular, no preselected radius has to fit
a local transverse chart. -/
def Sizes : Type := {δ : Fin C.g → ℝ // ∀ j, 0 < δ j ∧ δ j ≤ C.radiusMax j}

theorem size_pos (δ : C.Sizes) (j : Fin C.g) : 0 < δ.1 j := (δ.2 j).1

theorem size_half (δ : C.Sizes) (j : Fin C.g) : ‖C.u j‖ + δ.1 j < 1/2 :=
  (add_le_add (le_refl ‖C.u j‖) (δ.2 j).2).trans_lt (C.half j)

theorem size_in (δ : C.Sizes) (j : Fin C.g) : ‖C.u j‖ + δ.1 j < 1 :=
  (C.size_half δ j).trans (by norm_num)

theorem size_gap (δ : C.Sizes) : Pairwise (fun i j => δ.1 i + δ.1 j < ‖C.u i - C.u j‖) :=
  fun i j hij => (add_le_add (δ.2 i).2 (δ.2 j).2).trans_lt (C.gap hij)

theorem retained_core (δ : C.Sizes) (x : ClosedD2) (l : Q.S.κ) (y : ClosedD2)
    (hret : ∀ j, δ.1 j ≤ ‖(x:Euc 2)-C.u j‖)
    (heq : (Q.S.whitney k).core x = (Q.S.whitney l).core y) :
    (k,x) = (l,y) := by
  by_contra hne
  obtain ⟨j,hj⟩ := C.hits x ⟨l,y,hne,heq⟩
  have h := hret j
  rw [hj,sub_self,norm_zero] at h
  exact (not_le_of_gt (C.size_pos δ j)) h

end P1APunctureChoice

/-- All the geometric assertions on the retained punctured-base chart.
The preceding theorem constructs these fields from the protected Whitney
data. They are separated here to expose the fields still required from
torus gluing, rather than repeating them as assumptions. -/
def P1ABaseChartOK {Q : P1APreparedStage3Output η_fill P} {k : Q.S.κ}
    (C : P1APunctureChoice Q k) (δ : C.Sizes) (F : Euc4 → M) (UF : Set Euc4) : Prop :=
  IsOpen UF ∧ ContMDiffOn (𝓘(ℝ,Euc4)) (𝓘(ℝ,Euc4)) ∞ F UF ∧
  (∀ z ∈ UF, Function.Bijective (fderiv ℝ (chartAt Euc4 (F z) ∘ F) z)) ∧
  (handleToEuc4 '' {p : StandardHandle | ∀ j, δ.1 j ≤ ‖(p.1:Euc 2)-C.u j‖}) ⊆ UF ∧
  Set.InjOn F (handleToEuc4 '' {p : StandardHandle | ∀ j, δ.1 j ≤ ‖(p.1:Euc 2)-C.u j‖}) ∧
  Disjoint (F '' (handleToEuc4 '' {p : StandardHandle | ∀ j, δ.1 j ≤ ‖(p.1:Euc 2)-C.u j‖}))
    (stage3WhitneyObstacle P Q.S.F') ∧
  (∀ p : attachingRegion, F (handleToEuc4 p.1) = (Q.S.b_W k).map p) ∧
  (Q.S.outerCollar k).collarMap '' outerCollarInnerOpen ⊆
    F '' (handleToEuc4 '' (handleInterior ∩
      {p : StandardHandle | ∀ j, δ.1 j < ‖(p.1:Euc 2)-C.u j‖}))

/-- An actual positive threshold for normal thinning at any permitted choice
of puncture radii. All smaller positive thinning scales give the base
chart, via the *explicit* normal thinning, with full collar preservation. -/
structure P1ABaseFamily {Q : P1APreparedStage3Output η_fill P} {k : Q.S.κ}
    (C : P1APunctureChoice Q k) (δ : C.Sizes) (a : ℝ) where
  ρmax : ℝ
  ρmax_pos : 0 < ρmax
  ρmax_le : ρmax ≤ 1
  OK : ∀ ρ : ℝ, 0 < ρ → ρ ≤ ρmax →
    ∃ UF : Set Euc4, P1ABaseChartOK C δ ((Q.S.whitney k).extMap ∘ preparedThinMap ρ a) UF

/-- The base family is proved, not a residual. -/
def P1APunctureChoice.baseFamily {Q : P1APreparedStage3Output η_fill P} {k : Q.S.κ}
    (C : P1APunctureChoice Q k) (δ : C.Sizes) (a : ℝ) (ha : Q.BandReady k a) :
    P1ABaseFamily C δ a :=
  Classical.choice (show Nonempty (P1ABaseFamily C δ a) from by
    obtain ⟨ρmax,hρpos,hρle,hOK⟩ :=
      Q.exists_thinned_base k C.u δ.1 (C.size_half δ) (C.retained_core δ) ha.1 ha.2.1 ha.2.2
    refine ⟨⟨ρmax,hρpos,hρle,?_⟩⟩
    intro ρ hpos hle
    obtain ⟨F,UF,rfl,hchart⟩ := hOK ρ hpos hle
    exact ⟨UF,hchart⟩)

namespace P1ABaseFamily

variable {Q : P1APreparedStage3Output η_fill P} {k : Q.S.κ}
    {C : P1APunctureChoice Q k} {δ : C.Sizes} {a : ℝ}
    (B : P1ABaseFamily C δ a)

/-- The torus producer is free to choose every normal thinning scale inside
the proved range. -/
def Thinning : Type := {ρ : ℝ // 0 < ρ ∧ ρ ≤ B.ρmax}

def F (ρ : B.Thinning) : Euc4 → M :=
  (Q.S.whitney k).extMap ∘ preparedThinMap ρ.1 a

def UF (ρ : B.Thinning) : Set Euc4 := Classical.choose (B.OK ρ.1 ρ.2.1 ρ.2.2)

theorem chartOK (ρ : B.Thinning) : P1ABaseChartOK C δ (B.F ρ) (B.UF ρ) :=
  Classical.choose_spec (B.OK ρ.1 ρ.2.1 ρ.2.2)

end P1ABaseFamily

/-- Only the genuine torus/seam chart construction remains of stage-one
tubing. There are no puncture-sizing, base smoothness, injectivity, boundary,
or inner-collar preservation fields in this type. -/
structure P1ATorusChartPieces {Q : P1APreparedStage3Output η_fill P} {k : Q.S.κ}
    (C : P1APunctureChoice Q k) (δ : C.Sizes) (F : Euc4 → M) where
  torusMap : Fin C.g → Euc4 → M
  torusOpenDom : Fin C.g → Set Euc4
  htor_open : ∀ j, IsOpen (torusOpenDom j)
  htor_cd : ∀ j, ContMDiffOn (𝓘(ℝ,Euc4)) (𝓘(ℝ,Euc4)) ∞ (torusMap j) (torusOpenDom j)
  htor_bij : ∀ j, ∀ z ∈ torusOpenDom j,
    Function.Bijective (fderiv ℝ (chartAt Euc4 (torusMap j z) ∘ torusMap j) z)
  htor_dom : ∀ j, modelPuncturedTorus4D ⊆ torusOpenDom j
  htor_inj : ∀ j, InjOn (torusMap j) modelPuncturedTorus4D
  htor_pw : Pairwise (fun i j => Disjoint (torusMap i '' modelPuncturedTorus4D)
    (torusMap j '' modelPuncturedTorus4D))
  htor_K : ∀ j, Disjoint (torusMap j '' modelPuncturedTorus4D) (stage3WhitneyObstacle P Q.S.F')
  seamParam : Fin C.g → (BoundaryS1 ≃ₜ torusPuncturedBdry)
  hseam_glue : ∀ (j : Fin C.g) (p : attachingRegion),
    F (handleToEuc4 (⟨C.u j + δ.1 j • (p.1.1 : Euc 2), by
      rw [mem_closedBall_zero_iff]
      calc ‖C.u j + δ.1 j • (p.1.1 : Euc 2)‖ ≤ ‖C.u j‖ + ‖δ.1 j • (p.1.1 : Euc 2)‖ :=
            norm_add_le _ _
        _ = ‖C.u j‖ + δ.1 j := by rw [norm_smul, Real.norm_eq_abs, abs_of_pos (C.size_pos δ j),
          mem_sphere_zero_iff_norm.mp p.2, mul_one]
        _ ≤ 1 := (C.size_in δ j).le⟩, p.1.2)) =
      torusMap j (torusThickMap
        (seamParam j ⟨p.1.1.1,p.2⟩).1.1.1
        (seamParam j ⟨p.1.1.1,p.2⟩).1.2.1
        p.1.2.1)
  hbase_inter_torus : ∀ j : Fin C.g,
    (F '' (handleToEuc4 '' {p : StandardHandle | ∀ l, δ.1 l ≤ ‖(p.1:Euc 2)-C.u l‖})) ∩
      (torusMap j '' modelPuncturedTorus4D) =
    F '' (handleToEuc4 '' {p : StandardHandle | ‖(p.1:Euc 2)-C.u j‖ = δ.1 j})
  hseam_open : ∀ (j : Fin C.g) (p : StandardHandle),
    ‖(p.1:Euc 2)-C.u j‖ = δ.1 j → (p.2:Euc 2) ∈ OpenD2 →
    ∃ W : Set M, IsOpen W ∧ F (handleToEuc4 p) ∈ W ∧
      W ⊆ F '' (handleToEuc4 '' (handleInterior ∩
        {q : StandardHandle | ∀ l, δ.1 l < ‖(q.1:Euc 2)-C.u l‖})) ∪
        (torusMap j '' modelPuncturedTorus4DInt) ∪
        F '' (handleToEuc4 '' ({q : StandardHandle | ‖(q.1:Euc 2)-C.u j‖ = δ.1 j} ∩
          {q : StandardHandle | (q.2:Euc 2)∈OpenD2}))

/-- Assemble the first-stage tubing on the actual prepared base charts. -/
def P1ATorusChartPieces.tubing {Q : P1APreparedStage3Output η_fill P} {k : Q.S.κ}
    {C : P1APunctureChoice Q k} {δ : C.Sizes} {a : ℝ}
    (B : P1ABaseFamily C δ a) (ρ : B.Thinning) (t : P1ATorusChartPieces C δ (B.F ρ)) :
    Stage1PuncturedTubing (Q.toOG.b_W k) ((Q.toOG.outerCollar k).collarMap '' outerCollarInnerOpen) where
  g := C.g
  hg := C.hg
  u := C.u
  δ := δ.1
  hδ0 := C.size_pos δ
  hu_in := C.size_in δ
  hu_disj := C.size_gap δ
  F := B.F ρ
  UF := B.UF ρ
  hUF_open := (B.chartOK ρ).1
  hF_cd := (B.chartOK ρ).2.1
  hF_bij := (B.chartOK ρ).2.2.1
  hF_dom := (B.chartOK ρ).2.2.2.1
  hF_inj := (B.chartOK ρ).2.2.2.2.1
  hF_K := (B.chartOK ρ).2.2.2.2.2.1
  hF_b := (B.chartOK ρ).2.2.2.2.2.2.1
  torusMap := t.torusMap
  torusOpenDom := t.torusOpenDom
  htor_open := t.htor_open
  htor_cd := t.htor_cd
  htor_bij := t.htor_bij
  htor_dom := t.htor_dom
  htor_inj := t.htor_inj
  htor_pw := t.htor_pw
  htor_K := t.htor_K
  seamParam := t.seamParam
  hseam_glue := t.hseam_glue
  hbase_inter_torus := t.hbase_inter_torus
  hseam_open := t.hseam_open
  preserves := (B.chartOK ρ).2.2.2.2.2.2.2

/-- Strengthened selected Whitney completion: the constructed geometry
comes with the cross-generic, central, protected-band preparation needed
by the actual puncture and base proof. -/
def P1AWhitneyCompletionHyp_torusPrepared : Prop :=
  ∀ (η_fill : ControlRadius)
    {M : Type} [MetricSpace M] [SecondCountableTopology M]
    [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ,Euc4)) ∞ M]
    {r : M → HalfLine} {K : Set M} {ι : Type}
    (P : TwoScaleGenuineSmoothCInfDETInput r (p1aGeometricRadius η_fill) K ι)
    (A : Stage3CassonGeometricData P (p1aCassonRadius η_fill)),
    ∃ Q : P1APreparedStage3Output η_fill P,
      (∀ i, (Q.S.F' i).core = (A.F i).core) ∧
      (∀ i, (Q.S.G' i).core = (A.G i).core) ∧
      Q.CrossGeneric ∧ Q.BadCentral ∧
      ∃ a : Q.S.κ → ℝ, ∀ k, Q.BandReady k (a k)

/-- Smaller remaining Stage4 geometry: select the actual sufficiently thin
seam radii in the proved family, construct only the tori and upper-stage
attachments, with their actual disjointness/control. All base-chart
geometry and all puncture-centre choices have been removed from the residual. -/
def P1AStage4TorusAttachments_prepared : Prop :=
  ∀ (η_fill : ControlRadius)
    {M : Type} [MetricSpace M] [SecondCountableTopology M]
    [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ,Euc4)) ∞ M]
    {r : M → HalfLine} {K : Set M} {ι : Type}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aGeometricRadius η_fill) K ι}
    (Q : P1APreparedStage3Output η_fill P)
    (hCross : Q.CrossGeneric) (hAway : Q.BadCentral)
    (a : Q.S.κ → ℝ) (ha : ∀ k, Q.BandReady k (a k)),
    let C (k : Q.S.κ) := Q.choosePunctures hCross hAway k
    ∃ (δ : ∀ k : Q.S.κ, (C k).Sizes),
      let B (k : Q.S.κ) := (C k).baseFamily (δ k) (a k) (ha k)
      ∃ (ρ : ∀ k : Q.S.κ, (B k).Thinning)
        (t : ∀ k : Q.S.κ, P1ATorusChartPieces (C k) (δ k) ((B k).F (ρ k))),
      let T (k : Q.S.κ) := P1ATorusChartPieces.tubing (B k) (ρ k) (t k)
      ∃ (A : ∀ k : Q.S.κ, Stage2BasisAttachments (T k).stage),
        Nonempty (Prop16_2GropePieceControl Q.toOG T A)

/-- The proved puncture/base extraction and the two remaining prepared
geometric producers imply the exact adopted first pillar. -/
theorem p1a_reduction_torusPrepared
    (hCasson : P1ACassonIterationHyp) (hWhitney : P1AWhitneyCompletionHyp_torusPrepared)
    (hTorus : P1AStage4TorusAttachments_prepared) : hP1A_v2 := by
  intro η_fill
  refine ⟨p1aGeometricRadius η_fill, ?_⟩
  intro M _ _ _ _ r K ι P
  obtain ⟨S1⟩ := stage1_generic_position_det_input P P.orient.chartSign_locallyConstant
  obtain ⟨S2⟩ := stage2_tube_disc_intersections_into_duals
    (δ_3 := p1aBalancedRadius η_fill) (fun _ => le_rfl) P S1
  obtain ⟨Q0⟩ := hCasson η_fill P S2
  obtain ⟨F⟩ := stage3_casson_geometric_of_iteration_plan
    (S2.weakenForCasson (p1aBalancedRadius_le_casson η_fill)) Q0
  obtain ⟨Q,_,_,hCross,hAway,a,ha⟩ := hWhitney η_fill P F
  obtain ⟨δ,ρ,t,A,⟨hPieces⟩⟩ := hTorus η_fill Q hCross hAway a ha
  let C (k : Q.S.κ) := Q.choosePunctures hCross hAway k
  let B (k : Q.S.κ) := (C k).baseFamily (δ k) (a k) (ha k)
  let T (k : Q.S.κ) := P1ATorusChartPieces.tubing (B k) (ρ k) (t k)
  obtain ⟨N₀,G_W,hClauses⟩ := assemble_twoScale_prop16_2_gropes_noSphere Q.toOG T A hPieces
  exact ⟨Q.toOG,N₀,G_W,hClauses⟩

#print axioms P1APreparedStage3Output.choosePunctures
#print axioms P1APunctureChoice.retained_core
#print axioms P1APunctureChoice.baseFamily
#print axioms P1ATorusChartPieces.tubing
#print axioms p1a_reduction_torusPrepared

end Poincare4DModern.Core
