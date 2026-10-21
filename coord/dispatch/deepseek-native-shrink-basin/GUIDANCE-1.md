# DS181 concrete guidance 1 — implement now, do not repeat interface discovery

This is one changed, bounded continuation after actual prior max-tokens response exhaustion, NOT auth/quota/billing. Previous writer84120/84121 ended, all drafts/logs preserved. Main currently contains only target proposition; NO mathematical theorem has been delivered. Original target/task/isolatedscope unchanged. Read existing scope TASK.md if needed for exact target, but do not spend this call rediscovering nativeModel/classes/definitions or repeating failed #checks.

Your previous35steps/Probe001 resolved ALL needed native operators. Use them immediately to WRITE actual proof before more broad reads. The missing old generic helper names are not imported and should be proved LOCALLY from chart normal form. Do not import Boundaryless Isolate or invent an instance. Your own last response had already planned the full port; implement it. Target full native_mem_basin_iff_of_shrink, then ONE actual gate+manifest promptly.

Confirmed available: PairTubeControl.halfBalls D, PairTubeControl.isClosed_halfBalls D, PairTubeControl.mem_halfBalls_iff D; relative_flow_eq_of_agree F FE on open Kᶜ (fieldequality orientation); F.f_flow_le hg x ht; F.flow_zero; F.add (NOT flow_flow); F.flow_mem_of_negPart_eq_zero; modelBall_subset_image_ball; morseNormalForm_split; morseNorm_sq_eq_negPart_add_posPart; chart.f_chart_of_mem_leftModelSphere (needs2ε≤R²). Use old hεr and rm≤R to establish2ε≤R² bysquaremonotonicity/linarith. Use charts.hnorm directly to derive missing lower/upper modelball height bounds and indexzero lower bound; all scalar algebra.

Small native indexzero modelball-forward helper: for w=χ y,hy:morseNorm5 y<rm, prove negPart hk y=0 by exti;have:=i.isLt;omega. Then F.flow_mem_of_negPart_eq_zero hp hy hneg ht has image of {z|morseNormz≤morseNormy∧negPartz=0}; image_mono (fun z hz=>hz.1.trans_lt hy) gives actual modelrm-ball membership. This replaces missing Boundaryless flow_mem_modelBall_of_index_zero.

For g p≤g(χy) atindexzero use hnorm + morseNormalForm_split + negPart=0 + sq_nonneg ‖posPart⋯y‖, nlinarith. No unknown morseNormalForm_index_zero helper required. Halfball height estimate likewise use hnorm, morseNorm_sq_eq_negPart_add_posPart and squared norms, exactly reference generic bound below.

DefineK=PairTubeControl.halfBalls D; derive hVoutside by `hV x (fun r hr hm => hx ((PairTubeControl.mem_halfBalls_iff D).2 ⟨r,hr,hm⟩))`. Native comparison `relative_flow_eq_of_agree F FE (PairTubeControl.isClosed_halfBalls D).isOpen_compl ... hmem` provesold-new agreementuntilfirstentry. Reverse swap F/FE andsymmfield equality. Reference first-time compactness proof is copied below. Both branches use SAMEOLD K, notshrunkEhalfballs. Reference arm_halfBall_aux1018ff canport straightforward with F.f_flow_le and scalarhelpers. Reference main1048–1129 uses firstentry + indexzero forwardstability + distinct modelball disjointness or arm_halfBall contradiction. No hard newmath beyond that.

Consumer-source correction: DS181 harm is provided by actual frozen allPairs FAMILY2 directly. Reversing FAMILY1 alone is insufficient; Codex has ALSO just proved near-ball FAMILY1→left-sphere harm using ACTUAL small-arm transport DS630 then reversal (NativeLoweredGoodPair main001). Thus no newpremise is introduced. Your exact declared harm target is unchanged; do not attempt this consumer proof.

Preserve Probe001 errors. Before finalmanifest, either repair Probe.lean to only actualexisting #checks and actuallycompile it+extend manifest explicitly, or preserve its original bytes as build/Probe-before-guidance1.lean.txt and move it out of compiled source (do not delete), keeping the failed logs. Defaultfinalize expects only finalmain+Audit in source; do not let a leftover failedProbe strand a successful math handoff. No source accepted with sorry/admit/unsafe/newaxiom. If fulltarget reallyblocked, preserve actualcompiledpartiallemma and exactmissinggoal honestly; do not claim the target because its definition typechecks.

Exact primary-source helper proof excerpts follow (adapt localnamespace and actualn5, do not read entire repos):

```lean
            (D'.flow (f q - ε - c) '' ((D'.chart q hq).χ '' D'.leftTube q hq ε δ)) :=
  exists_gradientLike_generalPosition_of_avoid hf D hp hq hpq hε hr₀p hr₀q hrmp hrmq hc hcq hlev
    fun ρ hρ => exists_sard_z_index_one p hq ε c (8 * ε) hp hk.2 (by rw [hk.1]) hρ

end GeneralPositionOfAvoid

end GradientLikeStrip

namespace MorseNormalChart

variable {I : ModelWithCorners ℝ (Fin n → ℝ) H} {f : M → ℝ} {p : M} (d : MorseNormalChart I f p)

theorem f_mem_Icc_of_morseNorm_le {r : ℝ} (hr : r ≤ d.R) {y : Fin n → ℝ}
    (hy : morseNorm n y ≤ r) : f (d.χ y) ∈ Icc (f p - r ^ 2 / 2) (f p + r ^ 2 / 2) := by
  rw [d.hnorm y (hy.trans hr), morseNormalForm_split]
  have h1 := morseNorm_sq_eq_negPart_add_posPart d.hk y
  have h2 := sq_nonneg ‖negPart d.hk y‖
  have h3 := sq_nonneg ‖posPart d.hk y‖
  have h4 : morseNorm n y ^ 2 ≤ r ^ 2 :=
    pow_le_pow_left₀ (ModelField.morseNorm_nonneg y) hy 2
  constructor <;> linarith

theorem f_mem_Icc_of_mem_image_le {r : ℝ} (hr : r ≤ d.R) {x : M}
    (hx : x ∈ d.χ '' {y | morseNorm n y ≤ r}) :
    f x ∈ Icc (f p - r ^ 2 / 2) (f p + r ^ 2 / 2) := by
  obtain ⟨y, hy, rfl⟩ := hx
  exact d.f_mem_Icc_of_morseNorm_le hr hy

theorem f_mem_Icc_of_mem_image_lt {r : ℝ} (hr : r ≤ d.R) {x : M}
```

```lean
theorem exists_first_time {K : Set M} (hK : IsClosed K) {γ : ℝ → M} (hγ : Continuous γ)
    {t : ℝ} (h : ∃ s ∈ Icc 0 t, γ s ∈ K) :
    ∃ s₀ ∈ Icc 0 t, γ s₀ ∈ K ∧ ∀ s ∈ Ico 0 s₀, γ s ∉ K := by
  have hc : IsCompact {s | s ∈ Icc 0 t ∧ γ s ∈ K} :=
    isCompact_Icc.inter_right (hK.preimage hγ)
  obtain ⟨s₀, ⟨hs₀I, hs₀K⟩, hmin⟩ := hc.exists_isLeast h
  refine ⟨s₀, hs₀I, hs₀K, fun s hs hsK => ?_⟩
  have := hmin ⟨⟨hs.1, hs.2.le.trans hs₀I.2⟩, hsK⟩
  linarith [hs.2]

namespace MorseNormalChart
```
