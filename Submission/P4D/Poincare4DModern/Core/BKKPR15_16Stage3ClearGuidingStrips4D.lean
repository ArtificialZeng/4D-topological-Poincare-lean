import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage3TransverseTransport4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage3FiniteWhitneyHits4D

set_option maxSynthPendingDepth 3

noncomputable section


/-! Shrinking the selected boundary strip widths so neither of the two
actual narrow guiding sheets has any strict Whitney-interior
intersection. Finite actual hit images and complete guiding-arc
avoidance are the new inputs, not a supposition of local separation. -/
set_option autoImplicit false
noncomputable section
namespace Poincare4DModern.Core
open Set Metric Topology Filter Function
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff unitInterval

/-- Uniform small rectangular thickening of a compact horizontal
parameter segment, entirely within an open preimage. -/
theorem stage3_exists_rect_around_arc {M : Type*} [TopologicalSpace M]
    {f : Euc 2 → M} (hf : Continuous f) {Z : Set M} (hZ : IsClosed Z)
    (h : ∀ s ∈ Set.Icc (-1:ℝ) 1, f (WithLp.toLp 2 ![s,(0:ℝ)]) ∉ Z) :
    ∃ d : ℝ, 0 < d ∧ ∀ q : Euc 2, |q 0| ≤ 1+d → |q 1| ≤ d → f q ∉ Z := by
  let e : ℝ → Euc 2 := fun s => WithLp.toLp 2 ![s,(0:ℝ)]
  have he : Continuous e :=
    (EuclideanSpace.equiv (Fin 2) ℝ).symm.continuous.comp (continuous_pi fun j => by
      fin_cases j
      · exact continuous_id
      · exact continuous_const)
  let A := e '' Set.Icc (-1:ℝ) 1
  have hA : IsCompact A := isCompact_Icc.image he
  let U := f ⁻¹' Zᶜ
  have hU : IsOpen U := hZ.isOpen_compl.preimage hf
  have hAU : A ⊆ U := by
    rintro _ ⟨s,hs,rfl⟩
    exact h s hs
  obtain ⟨ε,hε,hεsub⟩ := hA.exists_thickening_subset_open hU hAU
  let d := ε/4
  have hd : 0 < d := by dsimp [d]; positivity
  refine ⟨d,hd,fun q h0 h1 => hεsub (Metric.mem_thickening_iff.mpr ?_)⟩
  let s := max (-1:ℝ) (min 1 (q 0))
  have hs : s ∈ Set.Icc (-1:ℝ) 1 :=
    ⟨le_max_left _ _,max_le (by norm_num) (min_le_left _ _)⟩
  have hdiff : |q 0-s| ≤ d := by
    have hL := (abs_le.mp h0).1
    have hR := (abs_le.mp h0).2
    by_cases hlow : q 0 ≤ -1
    · have h1' : q 0 ≤ 1 := by linarith
      have heq : s = -1 := by dsimp [s]; rw [min_eq_right h1',max_eq_left hlow]
      rw [heq,abs_of_nonpos (by linarith)]
      linarith
    · by_cases hhigh : 1 ≤ q 0
      · have heq : s = 1 := by dsimp [s]; rw [min_eq_left hhigh,max_eq_right (by norm_num)]
        rw [heq,abs_of_nonneg (by linarith)]
        linarith
      · have heq : s = q 0 := by
          dsimp [s]; rw [min_eq_right (le_of_not_ge hhigh),max_eq_right (le_of_not_ge hlow)]
        rw [heq,sub_self,abs_zero]
        exact hd.le
  refine ⟨e s,⟨s,hs,rfl⟩,?_⟩
  have hsq : dist q (e s)^2 = |q 0-s|^2+|q 1|^2 := by
    rw [dist_eq_norm,EuclideanSpace.norm_sq_eq,Fin.sum_univ_two]
    simp [e,PiLp.sub_apply,Real.norm_eq_abs]
  have hd2 : |q 0-s|^2 ≤ d^2 := pow_le_pow_left₀ (abs_nonneg _) hdiff 2
  have hd3 : |q 1|^2 ≤ d^2 := pow_le_pow_left₀ (abs_nonneg _) h1 2
  dsimp [d] at hd2 hd3
  nlinarith [show 0 ≤ dist q (e s) from dist_nonneg,sq_pos_of_pos hε]

section ActualClear
variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ,Euc4)) ∞ M]
  {r : M → HalfLine} {δ_geom δ : ControlRadius} {K : Set M} {ι : Type}
  {P : TwoScaleGenuineSmoothCInfDETInput r δ_geom K ι}
  {S : Stage2BalancedDETData P δ}
  (D : Stage3MixedWhitneyArcs S)

namespace Stage3MixedWhitneyArcs

def clearDiscCore (k : D.κ) (b : Bool) (q : Euc 2) : M :=
  D.orientedDiscStripMap k b (WithLp.toLp 2 ![q 0,q 1,(0:ℝ),0])

private lemma clearDiscCore_cont (k : D.κ) (b : Bool) :
    Continuous (D.clearDiscCore k b) := by
  have hbij (q : Euc 2) : Function.Bijective (fderiv ℝ (flipEuc2 b) q) := by
    change Function.Bijective (fderiv ℝ (flipEuc2CLE b : Euc2 → Euc2) q)
    rw [(flipEuc2CLE b).hasFDerivAt.fderiv]
    exact (flipEuc2CLE b).bijective
  have h := stage3_strip_baseLift_regular (flipEuc2 b) (flipEuc2_contDiff b) hbij
  have hE : Continuous (fun q : Euc 2 => (WithLp.toLp 2 ![q 0,q 1,(0:ℝ),0] : Euc4)) :=
    (EuclideanSpace.equiv (Fin 4) ℝ).symm.continuous.comp (continuous_pi fun j => by
      fin_cases j
      · exact (EuclideanSpace.proj (𝕜 := ℝ) (0:Fin 2)).continuous
      · exact (EuclideanSpace.proj (𝕜 := ℝ) (1:Fin 2)).continuous
      · exact continuous_const
      · exact continuous_const)
  exact (D.discStripMap_smooth k).continuous.comp (h.1.continuous.comp hE)

private lemma clearDiscCore_actual (k : D.κ) (b : Bool) (q : Euc 2)
    (h0 : |q 0| ≤ 1 + D.stripRadius k) (h1 : |q 1| ≤ D.stripRadius k) :
    ∃ x : ClosedD2, D.clearDiscCore k b q = (S.F₁ (D.pair k).disc).core x := by
  let v := flipEuc2 b q
  have hd : D.stripRadius k ≤ D.discMargin k := (min_le_right _ _).trans (min_le_left _ _)
  have hv0 : |v 0| ≤ 1 + D.stripRadius k := by
    change |flipEuc2 b q 0| ≤ _
    rw [flipEuc2_apply0]
    exact h0
  have hv1 : |v 1| ≤ D.stripRadius k := by
    change |flipEuc2 b q 1| ≤ _
    rw [flipEuc2_abs1]
    exact h1
  have hA0 : |(stage3ArcAffine (D.discY k) false v) 0| ≤ 1/4 + D.discMargin k := by
    change |v 0 / 4| ≤ _
    rw [abs_div,abs_of_pos (by norm_num : (0:ℝ)<4)]
    linarith [D.stripRadius_pos k]
  have hA1 : |(stage3ArcAffine (D.discY k) false v) 1 - D.discY k| ≤ D.discMargin k := by
    change |D.discY k + v 1 - D.discY k| ≤ _
    rw [add_sub_cancel_left]
    exact hv1.trans hd
  let x : ClosedD2 := ⟨D.discStripBase k v,Metric.ball_subset_closedBall
    (D.discRect k _ hA0 hA1).1⟩
  refine ⟨x,?_⟩
  have hz : (WithLp.toLp 2 ![q 0,q 1,(0:ℝ),0] : Euc4) = euc2ProdToEuc4 (q,0) := by
    ext j; fin_cases j <;> rfl
  unfold clearDiscCore orientedDiscStripMap discStripMap stage3StripBaseLift
  rw [hz]
  simp only [Function.comp_apply,euc4ToEuc2Prod_euc2ProdToEuc4]
  exact (S.F₁ (D.pair k).disc).extMap_eq (x,⟨0,mem_closedBall_self zero_le_one⟩)

private lemma sphereCore_swapped_cont (k : D.κ) :
    Continuous (fun q : Euc 2 => D.sphereStripCore k (WithLp.toLp 2 ![q 1,q 0])) := by
  have hE : Continuous (fun q : Euc 2 => (WithLp.toLp 2 ![q 1,q 0,(0:ℝ),0] : Euc4)) :=
    (EuclideanSpace.equiv (Fin 4) ℝ).symm.continuous.comp (continuous_pi fun j => by
      fin_cases j
      · exact (EuclideanSpace.proj (𝕜 := ℝ) (1:Fin 2)).continuous
      · exact (EuclideanSpace.proj (𝕜 := ℝ) (0:Fin 2)).continuous
      · exact continuous_const
      · exact continuous_const)
  exact (D.sphereStripMap_smooth k).continuous.comp hE

/-- Both selected narrow strip patches miss the entire strict Whitney
interior. This yields exactly the stationary-sheet clearance used by the
clean Whitney state and remains valid under arbitrary further narrowing.
The chosen actual collar and all core maps are kept unchanged. -/
theorem exists_clear_guiding_strip_width
    (k : D.κ) {b : Bool} {δW : ControlRadius} {ρ : ℝ} {Φ : Euc4 → M}
    (W : FramedWhitneyDiscOnCollar4D r δW (K ∪ ⋃ i, Set.range (P.boundary i).map) ρ Φ)
    (hρ : 0 < ρ)
    (hF : ∀ s t : ℝ, |s| ≤ 1+ρ/4 → |t| < ρ/4 →
      Φ (parabSheetF (WithLp.toLp 2 ![s,t])) = D.orientedDiscStripMap k b (WithLp.toLp 2 ![s,t,(0:ℝ),0]))
    (hG : ∀ t s : ℝ, |s| ≤ 1+ρ/4 → |t| < ρ/4 →
      Φ (parabSheetG (WithLp.toLp 2 ![t,s])) = D.sphereStripMap k (WithLp.toLp 2 ![t,s,(0:ℝ),0]))
    (harc : ∀ p ∈ parabLensInt2D, ∀ l (t : unitInterval),
      W.wCore p ≠ D.discArc l t ∧ W.wCore p ≠ D.sphereArc l t)
    (hfinite : {pa : Euc 2 × SheetDom ι | pa.1 ∈ parabLensInt2D ∧
      W.wCore pa.1 = sheetCore S.F₁ S.G₁ pa.2}.Finite) :
    ∃ a : ℝ, 0 < a ∧ a ≤ W.r_top ∧
      (∀ p ∈ parabLensInt2D, ∀ q : Euc 2, |q 0| ≤ 1+a/8 → |q 1| ≤ a/8 →
        W.wCore p ≠ Φ (parabSheetF q)) ∧
      (∀ p ∈ parabLensInt2D, ∀ q : Euc 2, |q 1| ≤ 1+a/8 → |q 0| ≤ a/8 →
        W.wCore p ≠ Φ (parabSheetG q)) := by
  let Z : Set M := (fun pa : Euc 2 × SheetDom ι => W.wCore pa.1) ''
    {pa | pa.1 ∈ parabLensInt2D ∧ W.wCore pa.1 = sheetCore S.F₁ S.G₁ pa.2}
  have hZ : IsClosed Z := (hfinite.image _).isClosed
  have hDavoid (s : ℝ) (hs : s ∈ Set.Icc (-1:ℝ) 1) :
      D.clearDiscCore k b (WithLp.toLp 2 ![s,(0:ℝ)]) ∉ Z := by
    rintro ⟨⟨p,a⟩,hp,he⟩
    have hval : D.clearDiscCore k b (WithLp.toLp 2 ![s,(0:ℝ)]) =
        D.discArc k (stripClock s hs) := by
      change D.orientedDiscStripMap k b (WithLp.toLp 2 ![s,(0:ℝ),0,0]) = _
      rw [D.orientedDiscStripMap_on_arc,D.discStripMap_on_arc k s hs]
    exact (harc p hp.1 k (stripClock s hs)).1 (he.trans hval)
  obtain ⟨dD,hdD,hDisj⟩ := stage3_exists_rect_around_arc (D.clearDiscCore_cont k b) hZ hDavoid
  have hGavoid (s : ℝ) (hs : s ∈ Set.Icc (-1:ℝ) 1) :
      D.sphereStripCore k (WithLp.toLp 2 ![(0:ℝ),s]) ∉ Z := by
    rintro ⟨⟨p,a⟩,hp,he⟩
    have hval : D.sphereStripCore k (WithLp.toLp 2 ![(0:ℝ),s]) =
        D.sphereArc k (stripClock s hs) := D.sphereStripMap_on_arc k s hs
    exact (harc p hp.1 k (stripClock s hs)).2 (he.trans hval)
  obtain ⟨dG,hdG,hGdisj⟩ :=
    stage3_exists_rect_around_arc (D.sphereCore_swapped_cont k) hZ hGavoid
  let a := min W.r_top (min (D.stripRadius k) (min dD dG))
  have ha : 0 < a := lt_min W.hrtop_pos (lt_min (D.stripRadius_pos k) (lt_min hdD hdG))
  have haTop : a ≤ W.r_top := min_le_left _ _
  have haS : a ≤ D.stripRadius k := (min_le_right _ _).trans (min_le_left _ _)
  have haD : a ≤ dD := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have haG : a ≤ dG := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  have haρ : a < ρ / 8 := haTop.trans_lt (W.hrtop_le.trans_lt W.hrW_lt)
  refine ⟨a,ha,haTop,?_,?_⟩
  · intro p hp q hq0 hq1 he
    have hq_mem : D.clearDiscCore k b q ∉ Z := hDisj q (by linarith) (by linarith)
    have hFq : Φ (parabSheetF q) = D.clearDiscCore k b q := by
      have hq_eq : (WithLp.toLp 2 ![q 0,q 1] : Euc2) = q := by ext j; fin_cases j <;> rfl
      have hh := hF (q 0) (q 1) (by linarith) (by linarith)
      rw [hq_eq] at hh
      exact hh
    obtain ⟨x,hx⟩ := D.clearDiscCore_actual k b q (by linarith) (by linarith)
    apply hq_mem
    refine ⟨(p,Sum.inl ((D.pair k).disc,x)),?_,he.trans hFq⟩
    exact ⟨hp,he.trans (hFq.trans hx)⟩
  · intro p hp q hq1 hq0 he
    let q' := WithLp.toLp 2 ![q 1,q 0]
    have hq_mem : D.sphereStripCore k q ∉ Z := by
      have hh := hGdisj q' (by change |q 1| ≤ _; linarith)
        (by change |q 0| ≤ _; linarith)
      have hq_eq : (WithLp.toLp 2 ![q' 1,q' 0] : Euc2) = q := by ext j; fin_cases j <;> rfl
      simpa only [hq_eq] using hh
    have hGq : Φ (parabSheetG q) = D.sphereStripCore k q := by
      have hq_eq : (WithLp.toLp 2 ![q 0,q 1] : Euc2) = q := by ext j; fin_cases j <;> rfl
      have hh := hG (q 0) (q 1) (by linarith) (by linarith)
      rw [hq_eq] at hh
      exact hh
    apply hq_mem
    refine ⟨(p,Sum.inr ((D.pair k).sphere,D.sphereStripParam k q)),?_,he.trans hGq⟩
    exact ⟨hp,he.trans (hGq.trans (D.sphereStripCore_param k q))⟩


/-- The two full guiding strips can be shrunk to miss any closed
ambient set already disjoint from their common actual guiding circle.
In particular this applies to all compact external branch carriers,
not just their finite intersection centers. -/
theorem exists_guiding_strips_avoiding_closed
    (k : D.κ) (b : Bool) {Z : Set M} (hZ : IsClosed Z)
    (hdis : Disjoint (D.image k) Z)
    {a₀ : ℝ} (ha₀ : 0 < a₀) :
    ∃ a : ℝ, 0 < a ∧ a ≤ a₀ ∧ a ≤ D.stripRadius k ∧
      (∀ q : Euc 2, |q 0| ≤ 1+a/8 → |q 1| ≤ a/8 →
        D.clearDiscCore k b q ∉ Z) ∧
      (∀ q : Euc 2, |q 1| ≤ 1+a/8 → |q 0| ≤ a/8 →
        D.sphereStripCore k q ∉ Z) := by
  have hF (s : ℝ) (hs : s ∈ Set.Icc (-1:ℝ) 1) :
      D.clearDiscCore k b (WithLp.toLp 2 ![s,(0:ℝ)]) ∉ Z := by
    change D.orientedDiscStripMap k b (WithLp.toLp 2 ![s,(0:ℝ),0,0]) ∉ Z
    rw [D.orientedDiscStripMap_on_arc,D.discStripMap_on_arc k s hs]
    exact Set.disjoint_left.mp hdis (Or.inl ⟨stripClock s hs,rfl⟩)
  obtain ⟨dF,hdF,hDF⟩ := stage3_exists_rect_around_arc (D.clearDiscCore_cont k b) hZ hF
  have hG (s : ℝ) (hs : s ∈ Set.Icc (-1:ℝ) 1) :
      D.sphereStripCore k (WithLp.toLp 2 ![(0:ℝ),s]) ∉ Z := by
    rw [show D.sphereStripCore k (WithLp.toLp 2 ![(0:ℝ),s]) =
      D.sphereArc k (stripClock s hs) from D.sphereStripMap_on_arc k s hs]
    exact Set.disjoint_left.mp hdis (Or.inr ⟨stripClock s hs,rfl⟩)
  obtain ⟨dG,hdG,hDG⟩ := stage3_exists_rect_around_arc (D.sphereCore_swapped_cont k) hZ hG
  let a := min a₀ (min (D.stripRadius k) (min dF dG))
  have ha : 0 < a := lt_min ha₀ (lt_min (D.stripRadius_pos k) (lt_min hdF hdG))
  have haF : a ≤ dF := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have haG : a ≤ dG := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  refine ⟨a,ha,min_le_left _ _,(min_le_right _ _).trans (min_le_left _ _),?_,?_⟩
  · intro q h0 h1
    exact hDF q (by linarith) (by linarith)
  · intro q h1 h0
    let q' : Euc 2 := WithLp.toLp 2 ![q 1,q 0]
    have hh := hDG q' (by change |q 1| ≤ _; linarith) (by change |q 0| ≤ _; linarith)
    have hq : (WithLp.toLp 2 ![q' 1,q' 0] : Euc 2) = q := by ext j; fin_cases j <;> rfl
    simpa only [hq] using hh

#print axioms Stage3MixedWhitneyArcs.exists_guiding_strips_avoiding_closed

end Stage3MixedWhitneyArcs
end ActualClear

#print axioms stage3_exists_rect_around_arc
#print axioms Stage3MixedWhitneyArcs.exists_clear_guiding_strip_width
end Poincare4DModern.Core
