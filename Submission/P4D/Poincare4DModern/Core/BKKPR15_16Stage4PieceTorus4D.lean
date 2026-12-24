import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4PieceBase4D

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
  {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η_fill) K ι}

namespace P1APreparedStage3Output_piece

/-- Additional genericity required of the actual Whitney producer. -/
def CrossGeneric (Q : P1APreparedStage3Output_piece η_fill P) : Prop :=
  ∀ k l : Q.S.κ, k ≠ l → ∀ x y : ClosedD2,
    IsManifoldTransverseAt 4 (discCoreMap4D (Q.S.whitney k))
      (discCoreMap4D (Q.S.whitney l)) x.1 y.1

/-- The actual surgery preimages are placed away from the protected inner
collar during geometric Whitney completion. -/
def BadCentral (Q : P1APreparedStage3Output_piece η_fill P) : Prop :=
  ∀ k : Q.S.κ, ∀ x ∈ Q.whitneyBad k, ‖(x:Euc 2)‖ < 1/2

/-- A full-width extension band of the prescribed inner collar is prepared
before thinning the rest of the normal framing. Nonzero-normal coincidences
on this band or with the central core are excluded. -/
def BandReady (Q : P1APreparedStage3Output_piece η_fill P) (k : Q.S.κ) (a : ℝ) : Prop :=
  0 < a ∧ a < 1/2 ∧
  ∀ p q : StandardHandle,
    ((p.2:Euc 2)=0 ∨ a ≤ ‖(p.1:Euc 2)‖) →
    ((q.2:Euc 2)=0 ∨ a ≤ ‖(q.1:Euc 2)‖) →
    ((p.2:Euc 2) ≠ 0 ∨ (q.2:Euc 2) ≠ 0) →
    (Q.S.whitney k).framing p = (Q.S.whitney k).framing q → p = q

end P1APreparedStage3Output_piece

/-- The actual finite puncture centres and radius upper bounds provided by
the proved selection theorem. These are constructive outputs, not residual
hypotheses on the Whitney producer or the torus geometry. -/
structure P1APunctureChoice_piece (Q : P1APreparedStage3Output_piece η_fill P) (k : Q.S.κ) where
  g : ℕ
  hg : 1 ≤ g
  u : Fin g → Euc 2
  radiusMax : Fin g → ℝ
  radiusMax_pos : ∀ j, 0 < radiusMax j
  half : ∀ j, ‖u j‖ + radiusMax j < 1/2
  gap : Pairwise (fun i j => radiusMax i + radiusMax j < ‖u i - u j‖)
  hits : ∀ x ∈ Q.whitneyBad k, ∃ j, u j = (x:Euc 2)
  private_hit_clear : ∀ x : ClosedD2, (Q.S.whitney k).core x = Q.q k →
    ∀ j, radiusMax j < ‖(x:Euc 2)-u j‖

/-- Choose the proved puncture data from the selected, generic Whitney output. -/
def P1APreparedStage3Output_piece.choosePunctures
    (Q : P1APreparedStage3Output_piece η_fill P) (hCross : Q.CrossGeneric) (hAway : Q.BadCentral)
    (k : Q.S.κ) : P1APunctureChoice_piece Q k :=
  Classical.choice (show Nonempty (P1APunctureChoice_piece Q k) from by
    obtain ⟨g,u,δ,hg,hpos,hhalf,hgap,hhits,hclear,_,_⟩ :=
      Q.exists_whitney_punctures hCross k (hAway k)
    exact ⟨⟨g,hg,u,δ,hpos,hhalf,hgap,hhits,hclear⟩⟩)

namespace P1APunctureChoice_piece

variable {Q : P1APreparedStage3Output_piece η_fill P} {k : Q.S.κ}
    (C : P1APunctureChoice_piece Q k)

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

end P1APunctureChoice_piece

/-- All the geometric assertions on the retained punctured-base chart.
The preceding theorem constructs these fields from the protected Whitney
data. They are separated here to expose the fields still required from
torus gluing, rather than repeating them as assumptions. -/
def P1ABaseChartOK_piece {Q : P1APreparedStage3Output_piece η_fill P} {k : Q.S.κ}
    (C : P1APunctureChoice_piece Q k) (δ : C.Sizes) (F : Euc4 → M) (UF : Set Euc4) : Prop :=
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
structure P1ABaseFamily_piece {Q : P1APreparedStage3Output_piece η_fill P} {k : Q.S.κ}
    (C : P1APunctureChoice_piece Q k) (δ : C.Sizes) (a : ℝ) where
  ρmax : ℝ
  ρmax_pos : 0 < ρmax
  ρmax_le : ρmax ≤ 1
  OK : ∀ ρ : ℝ, 0 < ρ → ρ ≤ ρmax →
    ∃ UF : Set Euc4, P1ABaseChartOK_piece C δ ((Q.S.whitney k).extMap ∘ preparedThinMap ρ a) UF
  collarOK : ∀ ρ : ℝ, 0 < ρ → ρ ≤ ρmax →
    let F := (Q.S.whitney k).extMap ∘ preparedThinMap ρ a
    (∀ p : StandardHandle, ‖(p.1:Euc 2)‖ < 1 →
      F (handleToEuc4 p) ∉ (Q.S.outerCollar k).collarMap '' outerCollarClosedHalf) ∧
    ∀ l, k ≠ l → ∀ p : StandardHandle,
      F (handleToEuc4 p) ∉ Set.range (Q.S.outerCollar l).collarMap

/-- The base family is proved, not a residual. -/
def P1APunctureChoice_piece.baseFamily {Q : P1APreparedStage3Output_piece η_fill P} {k : Q.S.κ}
    (C : P1APunctureChoice_piece Q k) (δ : C.Sizes) :
    P1ABaseFamily_piece C δ (Q.bandStart k) :=
  Classical.choice (show Nonempty (P1ABaseFamily_piece C δ (Q.bandStart k)) from by
    obtain ⟨ρmax,hρpos,hρle,hOK⟩ :=
      Q.exists_thinned_base k C.u δ.1 (C.size_half δ) (C.retained_core δ)
        (Q.bandStart_pos k) (Q.bandStart_lt_half k) (Q.band_regular_injective k)
    obtain ⟨ρclear,hcpos,hcle,hclear⟩ := Q.exists_collar_safe_thinning k
    refine ⟨⟨min ρmax ρclear,lt_min hρpos hcpos,(min_le_left _ _).trans hρle,?_,?_⟩⟩
    · intro ρ hpos hle
      obtain ⟨F,UF,rfl,hchart⟩ := hOK ρ hpos (hle.trans (min_le_left _ _))
      exact ⟨UF,hchart⟩
    · intro ρ hpos hle
      exact hclear ρ hpos (hle.trans (min_le_right _ _)))

namespace P1ABaseFamily_piece

variable {Q : P1APreparedStage3Output_piece η_fill P} {k : Q.S.κ}
    {C : P1APunctureChoice_piece Q k} {δ : C.Sizes} {a : ℝ}
    (B : P1ABaseFamily_piece C δ a)

/-- The torus producer is free to choose every normal thinning scale inside
the proved range. -/
def Thinning : Type := {ρ : ℝ // 0 < ρ ∧ ρ ≤ B.ρmax}

def F (ρ : B.Thinning) : Euc4 → M :=
  (Q.S.whitney k).extMap ∘ preparedThinMap ρ.1 a

def UF (ρ : B.Thinning) : Set Euc4 := Classical.choose (B.OK ρ.1 ρ.2.1 ρ.2.2)

theorem chartOK (ρ : B.Thinning) : P1ABaseChartOK_piece C δ (B.F ρ) (B.UF ρ) :=
  Classical.choose_spec (B.OK ρ.1 ρ.2.1 ρ.2.2)

end P1ABaseFamily_piece

/-- Only the genuine torus/seam chart construction remains of stage-one
tubing. There are no puncture-sizing, base smoothness, injectivity, boundary,
or inner-collar preservation fields in this type. -/
structure P1ATorusChartPieces_piece {Q : P1APreparedStage3Output_piece η_fill P} {k : Q.S.κ}
    (C : P1APunctureChoice_piece Q k) (δ : C.Sizes) (F : Euc4 → M) where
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
def P1ATorusChartPieces_piece.tubing {Q : P1APreparedStage3Output_piece η_fill P} {k : Q.S.κ}
    {C : P1APunctureChoice_piece Q k} {δ : C.Sizes} {a : ℝ}
    (B : P1ABaseFamily_piece C δ a) (ρ : B.Thinning) (t : P1ATorusChartPieces_piece C δ (B.F ρ)) :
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


#print axioms P1APunctureChoice_piece.baseFamily
#print axioms P1ATorusChartPieces_piece.tubing
end Poincare4DModern.Core
