import FiniteChartRegularRaw

noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualFiniteChartRelativeAvoidance
attribute [local instance] blockTopology
open scoped ContDiff
open Set Metric
open GlobalSelfPlumbing (Ambient)
open FiniteOrientationTransitions (ChartIndex sourceSet chartMap)
open ActualSupportedTranslation ActualSupportedCutoffIsotopy

/-- All original source points are retained. The new two-piece cover works at
EVERY time, and its coordinate extensions are jointly smooth in time and source. -/
theorem smooth_chart_transport (n : ℕ) (sign : Fin n → Bool) (i : ChartIndex n)
    (c : Ambient) (r R : ℝ) (ρ : Ambient → ℝ) (v : Ambient)
    (h : ℝ → Ambient ≃ₜ Ambient)
    (hmem : ∀ t (p : sourceSet i), h t (p : Ambient) ∈ sourceSet i)
    (H : ℝ → FiniteKinkPlumbing.Space sign ≃ₜ FiniteKinkPlumbing.Space sign)
    (hρ : Cutoff ρ (closedBall c r) (ball c R))
    (hiso : IsotopyControl ρ (closedBall c r) (ball c R) v h)
    (hmark : ∀ t p, H t (chartMap sign i p) = chartMap sign i ⟨h t (p : Ambient),hmem t p⟩)
    (hcomp : IsCompact (chartMap sign i '' (Subtype.val ⁻¹' closedBall c R)))
    (hfix : ∀ t x, x ∉ chartMap sign i '' (Subtype.val ⁻¹' closedBall c R) → H t x = x) :
    SmoothChartTransport sign H := by
  let K : Set (FiniteKinkPlumbing.Space sign) := chartMap sign i '' (Subtype.val ⁻¹' closedBall c R)
  let O : Set (FiniteKinkPlumbing.Space sign) := chartMap sign i '' (Subtype.val ⁻¹' ball c R)
  have hO : IsOpen O := (FiniteOrientationTransitions.isOpenEmbedding_chartMap sign i).isOpenMap _
    (isOpen_ball.preimage continuous_subtype_val)
  have hOK : O ⊆ K := image_mono (preimage_mono ball_subset_closedBall)
  have hfixed (t : ℝ) (x : FiniteKinkPlumbing.Space sign) (hx : x ∉ O) : H t x = x := by
    by_cases hxK : x ∈ K
    · obtain ⟨p,hp,hpx⟩ := hxK
      have hpb : (p : Ambient) ∉ ball c R := by
        intro hh
        exact hx ⟨p,hh,hpx⟩
      have hps : (p : Ambient) ∉ tsupport ρ := fun hh => hpb (hρ.2.2.2.2 hh)
      have he := (hiso.2.2.2.2.2 t p hps).1
      rw [← hpx,hmark]
      congr 1
      exact Subtype.ext he
    · exact hfix t x hxK
  intro E _ _ j D f hD hf hfmem
  let : CompactSpace D := isCompact_iff_compactSpace.mp hD
  let F : D → FiniteKinkPlumbing.Space sign :=
    fun x => chartMap sign j ⟨f x,hfmem (mem_image_of_mem f x.property)⟩
  have hF : Continuous F := (FiniteOrientationTransitions.isOpenEmbedding_chartMap sign j).continuous.comp
    ((hf.continuous.comp continuous_subtype_val).subtype_mk _)
  let D0 : Set E := Subtype.val '' (F ⁻¹' K)
  let D1 : Set E := Subtype.val '' (F ⁻¹' Oᶜ)
  have hD0 : IsCompact D0 := (hcomp.isClosed.preimage hF).isCompact.image continuous_subtype_val
  have hD1 : IsCompact D1 := (hO.isClosed_compl.preimage hF).isCompact.image continuous_subtype_val
  have hcover : D0 ∪ D1 = D := by
    ext x
    constructor
    · rintro (⟨y,hy,rfl⟩ | ⟨y,hy,rfl⟩) <;> exact y.property
    · intro hx
      by_cases hh : F ⟨x,hx⟩ ∈ O
      · exact Or.inl ⟨⟨x,hx⟩,hOK hh,rfl⟩
      · exact Or.inr ⟨⟨x,hx⟩,hh,rfl⟩
  let T : E → Ambient := fun x => FiniteOrientationTransitions.transition sign j i (f x)
  have hT : ContDiff ℝ ∞ T :=
    ((FiniteOrientationTransitions.transitionLinear sign j i).contDiff.comp hf).add contDiff_const
  let g0 : ℝ × E → Ambient := fun p => h p.1 (T p.2)
  have hg0 : ContDiff ℝ ∞ g0 := hiso.2.2.2.1.comp (contDiff_fst.prodMk (hT.comp contDiff_snd))
  let C : Bool → ChartIndex n := fun b => if b then j else i
  let A : Bool → Set E := fun b => if b then D1 else D0
  let G : Bool → ℝ × E → Ambient := fun b => if b then (fun p => f p.2) else g0
  refine ⟨C,A,G,?_,?_⟩
  · rw [← hcover]
    ext x
    constructor
    · intro hx
      obtain ⟨b,hb⟩ := mem_iUnion.mp hx
      cases b with
      | false => exact Or.inl hb
      | true => exact Or.inr hb
    · rintro (hx | hx)
      · exact mem_iUnion.mpr ⟨false,hx⟩
      · exact mem_iUnion.mpr ⟨true,hx⟩
  · intro b
    cases b with
    | false =>
      refine ⟨hD0,hg0,?_⟩
      intro t x hx
      change x ∈ D0 at hx
      obtain ⟨y,hy,rfl⟩ := hx
      obtain ⟨q,hq,hqF⟩ := hy
      have hfy := hfmem (mem_image_of_mem f y.property)
      have hcoord : (q : Ambient) = T (y : E) :=
        FiniteOrientationTransitions.chartMap_overlap_transition sign j i ⟨f y,hfy⟩ q hqF.symm
      have hnew : g0 (t,(y : E)) ∈ sourceSet i := by
        change h t (T (y : E)) ∈ sourceSet i
        rw [← hcoord]
        exact hmem t q
      refine ⟨hfy,hnew,?_⟩
      change H t (F y) = chartMap sign i ⟨g0 (t,(y : E)),hnew⟩
      rw [← hqF,hmark]
      apply congrArg (chartMap sign i)
      apply Subtype.ext
      change h t (q : Ambient) = h t (T (y : E))
      rw [hcoord]
    | true =>
      refine ⟨hD1,hf.comp contDiff_snd,?_⟩
      intro t x hx
      change x ∈ D1 at hx
      obtain ⟨y,hy,rfl⟩ := hx
      have hfy := hfmem (mem_image_of_mem f y.property)
      exact ⟨hfy,hfy,hfixed t (F y) hy⟩

end Poincare4D.ActualFiniteChartRelativeAvoidance
