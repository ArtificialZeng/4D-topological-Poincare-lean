import Nov18SmoothStageClosed

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false

namespace Poincare4D.ActualExplicitSeam
open Set
open scoped Manifold ContDiff
open FiniteBranchingPlumbingTower (LevelTree Vertex)
open GlobalSelfPlumbing (Ambient)
open PlacementContractR3 (Stage SmoothStage blockIn)
open SmoothStageLead ParentCollarLead
open SBA5

/-- The parent collar depends on the original child address and the radius bound. -/
def parentCollar (T : LevelTree) (d : ℕ) (w : Vertex T (d+1)) (b : ℝ) (hb : 0 < b) :
    ParentCollarR2 (T.sign d (T.children d w).1) (T.children d w).2 (T.kinkCount (d+1) w) :=
  (pcollA2CertifiedTargetR2_holds_nov18 _
    (T.sign d (T.children d w).1) (T.children d w).2 (T.kinkCount (d+1) w) b hb).choose

theorem parentCollar_spec (T : LevelTree) (d : ℕ) (w : Vertex T (d+1)) (b : ℝ) (hb : 0 < b) :
    (parentCollar T d w b hb).ε ≤ b ∧ ParentJunctionCertified (parentCollar T d w b hb) :=
  (pcollA2CertifiedTargetR2_holds_nov18 _
    (T.sign d (T.children d w).1) (T.children d w).2 (T.kinkCount (d+1) w) b hb).choose_spec

def base (T : LevelTree) (n : ℕ) : StageBase T n := baseOfA1Certified T n SBase.a1_holds

variable {T : LevelTree} {n : ℕ}

def halves (s : SeamIndex T n) : R2.Halves s :=
  R3.concreteHalves s (parentCollar T s.d s.w 1 zero_lt_one)

private theorem parentCharts_spec (s : SeamIndex T n) :
    ∃ Q : R2.ParentCharts s (halves s),
      ∀ τ j, Compat (Q.chart τ) ((base T n).chart j) :=
  R4.parentCompatibilityTargetR4_holds SBase.a1_holds T n s
    (parentCollar T s.d s.w 1 zero_lt_one) (parentCollar_spec T s.d s.w 1 zero_lt_one).2

def collar (s : SeamIndex T n) : SeamCollar (base T n) s :=
  let H := halves s
  let O := R2.collarOpenness_holds s H
  assembleCollarR2 (base T n) s H (parentCharts_spec s).choose O
    (parentCharts_spec s).choose_spec
    (R3.child_compat_certified_base s (parentCollar T s.d s.w 1 zero_lt_one)
      SBase.a1_holds (R2.collarEmbedding_of_open s H O))

def rounded (s : SeamIndex T n) : RoundedSeam (base T n) s :=
  SSRimRounding.roundedSeam (collar s)

/-- The explicit three-way atlas on the original stage. -/
def smoothStage (T : LevelTree) (n : ℕ) : SmoothStage T n :=
  smoothStageOf (base T n) rounded

theorem atlas_eq (T : LevelTree) (n : ℕ) :
    (smoothStage T n).charts.atlas = range (atlasChart (base T n) rounded) :=
  rfl

theorem canon_mem_atlas (T : LevelTree) (n d : ℕ) (hd : d ≤ n) (v : Vertex T d)
    (i : Option (FiniteKinkPorts.Label (T.kinkCount d v))) :
    canonChart T n d hd v i ∈ (smoothStage T n).charts.atlas :=
  smoothStageOf_atlas (base T n) rounded (Sum.inl ⟨⟨d, by omega⟩, v, i⟩)

theorem base_mem_atlas (T : LevelTree) (n : ℕ) (j : (base T n).ι) :
    (base T n).chart j ∈ (smoothStage T n).charts.atlas :=
  smoothStageOf_atlas (base T n) rounded (Sum.inr (Sum.inl j))

theorem rounded_mem_atlas (s : SeamIndex T n) (i : (rounded s).ι) :
    (rounded s).chart i ∈ (smoothStage T n).charts.atlas :=
  smoothStageOf_atlas (base T n) rounded (Sum.inr (Sum.inr ⟨s, i⟩))

theorem crossing_mem_atlas (s : SeamIndex T n) (τ : ℝ) :
    (SSLeafCrossing.crossingPatch (collar s) τ).half ∈ (smoothStage T n).charts.atlas :=
  rounded_mem_atlas s (Sum.inl τ)

theorem rim_mem_atlas (s : SeamIndex T n) (τ θ : ℝ) :
    SSRimCharts.rimChart (collar s) τ θ ∈ (smoothStage T n).charts.atlas :=
  rounded_mem_atlas s (Sum.inr (τ, θ))

theorem block_charts (T : LevelTree) (n d : ℕ) (hd : d ≤ n) (v : Vertex T d)
    (i : Option (FiniteKinkPorts.Label (T.kinkCount d v))) :
    letI := (smoothStage T n).charts
    ∃ φ : PartialDiffeomorph 𝓘(ℝ,Ambient) (𝓡∂ 4) Ambient (Stage T n) ∞,
      φ.source = ThreeStageSmoothAtlas.blockSrc i ∧
        ∀ p hp, φ p = blockIn T n d hd v (ThreeStageSmoothAtlas.blockMap (T.sign d v) i ⟨p,hp⟩).val :=
  (smoothStage T n).block_charts d hd v i

end Poincare4D.ActualExplicitSeam
