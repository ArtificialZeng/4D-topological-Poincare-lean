import BetaSphereBridgeTarget

noncomputable section
set_option autoImplicit false
namespace Poincare4D.BetaSphereBridge
open Set Metric Topology
universe u v s t

/-- Continuous fine control for postcomposition, using distance from the graph
of q to the closed set of pairs that violate the prescribed error. -/
theorem continuous_error_control {X : Type u} {Y : Type v} {Z : Type s} [MetricSpace X] [MetricSpace Y] [MetricSpace Z]
    (q : X → Y) (hq : Continuous q) (f : Y → Z) (hf : Continuous f)
    (η : X → ℝ) (hη : Continuous η) (hp : ∀ x, 0 < η x) :
    ∃ δ : X → ℝ, Continuous δ ∧ (∀ x, 0 < δ x) ∧
      ∀ x y, dist (q x) y < δ x → dist (f (q x)) (f y) < η x := by
  classical
  let B : Set (X × Y) := {p | η p.1 ≤ dist (f (q p.1)) (f p.2)}
  have hB : IsClosed B := isClosed_le (hη.comp continuous_fst)
    ((hf.comp (hq.comp continuous_fst)).dist (hf.comp continuous_snd))
  rcases B.eq_empty_or_nonempty with hE | hN
  · refine ⟨fun _ => 1,continuous_const,fun _ => by norm_num,?_⟩
    intro x y _
    by_contra h
    have : (x,y) ∈ B := le_of_not_gt h
    simpa [hE] using this
  · let δ : X → ℝ := fun x => infDist (x,q x) B
    refine ⟨δ,(continuous_infDist_pt B).comp (continuous_id.prodMk hq),?_,?_⟩
    · intro x
      apply (hB.notMem_iff_infDist_pos hN).1
      change ¬ η x ≤ dist (f (q x)) (f (q x))
      simpa using not_le_of_gt (hp x)
    · intro x y hy
      by_contra h
      have hb : (x,y) ∈ B := le_of_not_gt h
      have hh := infDist_le_dist_of_mem (x := (x,q x)) hb
      have he : dist (x,q x) (x,y) = dist (q x) y := by simp [Prod.dist_eq]
      rw [he] at hh
      exact (not_lt_of_ge hh) hy

/-- Remove a designated pair of points from a homeomorphism. -/
def puncture {S : Type s} {T : Type t} [TopologicalSpace S] [TopologicalSpace T]
    (h : S ≃ₜ T) (a : S) (b : T) (hab : h a = b) :
    ↥({a}ᶜ : Set S) ≃ₜ ↥({b}ᶜ : Set T) :=
  h.subtype (fun x => by
    change x ≠ a ↔ h x ≠ b
    rw [← hab,h.injective.ne_iff])

theorem compact_core_relative {X : Type u} {Y : Type v} [MetricSpace X] [MetricSpace Y]
    (q : C(X,Y)) (U A : Set X) (S : Type s) (T : Type t)
    [MetricSpace S] [CompactSpace S] [MetricSpace T] [CompactSpace T]
    (d : CompactCoreData q U A S T) (happ : UniformRelative d.f d.C) :
    ∀ η : ↥U → ℝ, Continuous η → (∀ x, 0 < η x) →
      ∃ h : ↥U ≃ₜ ↥(q '' U),
        (∀ x : ↥U, dist (q x) (h x : Y) < η x) ∧
        ∀ x : ↥U, (x : X) ∈ A → h x = imageMap q U x := by
  intro η hη hp
  let g : ↥U → ↥({d.b}ᶜ : Set T) := fun x => d.j (imageMap q U x)
  have hg : Continuous g := d.j.continuous.comp
    ((q.continuous.comp continuous_subtype_val).subtype_mk _)
  let out : ↥({d.b}ᶜ : Set T) → Y := fun y => (d.j.symm y : Y)
  have hout : Continuous out := continuous_subtype_val.comp d.j.symm.continuous
  obtain ⟨δ,hδ,hpδ,hcontrol⟩ := continuous_error_control g hg out hout η hη hp
  have hsmall : ∃ ε : ℝ, 0 < ε ∧ ∀ x ∈ d.K, ε ≤ δ x := by
    rcases d.K.eq_empty_or_nonempty with hE | hN
    · exact ⟨1,by norm_num,by simp [hE]⟩
    · obtain ⟨x,hx,hm⟩ := d.compact.exists_isMinOn hN hδ.continuousOn
      exact ⟨δ x,hpδ x,fun z hz => hm hz⟩
  obtain ⟨ε,hε,hmin⟩ := hsmall
  obtain ⟨H,herr,hfix⟩ := happ ε hε
  have hab : H d.a = d.b := (hfix d.a (d.infty ▸ d.infty_mem)).trans d.infty
  let h := (d.i.trans (puncture H d.a d.b hab)).trans d.j.symm
  have hval (x : ↥U) : (d.j (h x) : T) = H (d.i x) := by
    simp [h,puncture]
  have hfixed (x : ↥U) (hx : d.f (d.i x) ∈ d.C) : h x = imageMap q U x := by
    apply d.j.injective
    apply Subtype.ext
    rw [hval,hfix _ hx,d.commute]
  refine ⟨h,fun x => ?_,fun x hx => hfixed x (d.protects x hx)⟩
  by_cases hx : x ∈ d.K
  · have he : dist (g x) (d.j (h x)) < δ x := by
      change dist (d.j (imageMap q U x) : T) (d.j (h x) : T) < δ x
      rw [d.commute,hval]
      exact (herr (d.i x)).trans_le (hmin x hx)
    have he' := hcontrol x (d.j (h x)) he
    simpa [out,g,imageMap] using he'
  · rw [hfixed x (d.regular_tail x hx)]
    simpa [imageMap] using hp x

/-- B9, with all geometric shrinking inputs explicit. -/
theorem sphereUniform_holds : sphereUniformTarget := by
  intro f hsur hflat hND C hC hreg ε hε
  exact exists_homeomorph_approximating_flat_singularValues_fixing_closed
    f f.continuous hsur hflat hND hC hreg hε
end Poincare4D.BetaSphereBridge
