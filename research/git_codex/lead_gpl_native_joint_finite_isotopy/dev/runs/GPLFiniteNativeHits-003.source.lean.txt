import GPLJointPlanStatements

noncomputable section
set_option autoImplicit false
open Set Topology
open scoped ContDiff
namespace Poincare4D.GPL.Global
open Thm51Rows34.R2

variable {X A B : Type*} [TopologicalSpace X] [TopologicalSpace A] [TopologicalSpace B]
  {M : IntersectionAmbient X} {D : Geometry M} {f f' : C(A, X)} {g : C(B, X)}
  {S : ImmersedSurface M f} {T : ImmersedSurface M g}

/-- The actual native parameter pair is isolated by the inverse function theorem
in its two source charts and a single actual ambient chart. -/
theorem isolateNativeHit (I : ImmersedSurface M f') (a : A) (b : B)
    (h : TransverseAt I T a b) :
    ∃ U : Set (A × B), IsOpen U ∧
      U ∩ {p : A × B | f' p.1 = g p.2} = {(a, b)} := by
  let u := I.source.chart a
  let v := T.source.chart b
  let F := sheetCoordinates M I.source f' a (f' a)
  let G := sheetCoordinates M T.source g b (f' a)
  let z : FourSpace := (u a, v b)
  let Φ := GPL.difference F G
  have hu : a ∈ u.source := I.source.mem_source a h.first_regular
  have hv : b ∈ v.source := T.source.mem_source b h.second_regular
  have hF : ContDiffAt ℝ ∞ F z.1 := I.smooth a h.first_regular
  have hG : ContDiffAt ℝ ∞ G z.2 := by
    change ContDiffAt ℝ ∞ (sheetCoordinates M T.source g b (f' a)) (v b)
    rw [h.incidence]
    exact T.smooth b h.second_regular
  have hΦ : ContDiffAt ℝ ∞ Φ z :=
    (hG.comp z contDiffAt_snd).sub (hF.comp z contDiffAt_fst)
  have hd := ((hG.differentiableAt (by simp)).hasFDerivAt.comp z
    (hasFDerivAt_snd (𝕜 := ℝ) (p := z))).sub
      ((hF.differentiableAt (by simp)).hasFDerivAt.comp z (hasFDerivAt_fst (𝕜 := ℝ) (p := z)))
  have hder (q : FourSpace) :
      fderiv ℝ Φ z q = fderiv ℝ G z.2 q.2 - fderiv ℝ F z.1 q.1 := by
    change fderiv ℝ (G ∘ Prod.snd - F ∘ Prod.fst) z q = _
    rw [hd.fderiv]
    rfl
  have hinj := GPL.derivative_injective_of_det_ne h.determinant_ne
  have hdet : (fderiv ℝ Φ z).det ≠ 0 := by
    apply GPL.det_ne_of_injective
    apply (LinearMap.ker_eq_bot.mp (LinearMap.ker_eq_bot'.mpr ?_) :
      Function.Injective (fderiv ℝ Φ z).toLinearMap)
    intro q hq
    have hz : intersectionDerivative I T a b (-q.1, q.2) = 0 := by
      change fderiv ℝ F z.1 (-q.1) + fderiv ℝ G z.2 q.2 = 0
      change fderiv ℝ Φ z q = 0 at hq
      rw [hder] at hq
      simpa only [map_neg, sub_eq_add_neg, add_comm] using hq
    have he := hinj (hz.trans (map_zero _).symm)
    have hfst : -q.1 = 0 := congrArg Prod.fst he
    have hsnd : q.2 = 0 := congrArg Prod.snd he
    exact Prod.ext (neg_eq_zero.mp hfst) hsnd
  let L : FourSpace ≃ₗ[ℝ] FourSpace := (fderiv ℝ Φ z).toLinearMap.equivOfDetNeZero hdet
  let e : FourSpace ≃L[ℝ] FourSpace := L.toContinuousLinearEquiv
  have he : (e : FourSpace →L[ℝ] FourSpace) = fderiv ℝ Φ z := by
    apply ContinuousLinearMap.ext
    intro x
    change L x = (fderiv ℝ Φ z) x
    simp [L, LinearMap.equivOfDetNeZero]
  have hDe : HasFDerivAt Φ (e : FourSpace →L[ℝ] FourSpace) z := by
    rw [he]
    exact (hΦ.differentiableAt (by simp)).hasFDerivAt
  let q := hΦ.toOpenPartialHomeomorph Φ hDe (by simp)
  have hz : z ∈ q.source := hΦ.mem_toOpenPartialHomeomorph_source hDe (by simp)
  let c (p : A × B) : FourSpace := (u p.1, v p.2)
  let W := u.source ×ˢ v.source
  let e₀ := M.charts.chart (M.into (f' a))
  let p₁ (p : A × B) := M.into (f' p.1)
  let p₂ (p : A × B) := M.into (g p.2)
  let V := p₁ ⁻¹' e₀.source ∩ p₂ ⁻¹' e₀.source
  let U := (W ∩ c ⁻¹' q.source) ∩ V
  have hep : M.into (f' a) ∈ e₀.source := M.charts.mem_source _ (I.image_regular a h.first_regular)
  have hVcenter : (a, b) ∈ V := by
    change M.into (f' a) ∈ e₀.source ∧ M.into (g b) ∈ e₀.source
    exact ⟨hep, h.incidence ▸ hep⟩
  have hV : IsOpen V := (e₀.open_source.preimage (M.into.continuous.comp
    (f'.continuous.comp continuous_fst))).inter
      (e₀.open_source.preimage (M.into.continuous.comp (g.continuous.comp continuous_snd)))
  have hW : IsOpen W := u.open_source.prod v.open_source
  have hc : ContinuousOn c W :=
    (u.continuousOn.comp continuous_fst.continuousOn (fun _ p => p.1)).prodMk
      (v.continuousOn.comp continuous_snd.continuousOn (fun _ p => p.2))
  have hzero (p : A × B) (hp : p ∈ W) (hp' : f' p.1 = g p.2) : Φ (c p) = 0 := by
    change M.charts.chart (M.into (f' a)) (M.into (g (v.symm (v p.2)))) -
      M.charts.chart (M.into (f' a)) (M.into (f' (u.symm (u p.1)))) = 0
    rw [v.left_inv hp.2, u.left_inv hp.1, hp', sub_self]
  refine ⟨U, (hc.isOpen_inter_preimage hW q.open_source).inter hV, ?_⟩
  ext p
  constructor
  · rintro ⟨⟨⟨hp, hpq⟩, _⟩, hhit⟩
    have hcz : c p = z := q.injOn hpq hz ((hzero p hp hhit).trans
      (hzero (a, b) ⟨hu, hv⟩ h.incidence).symm)
    exact mem_singleton_iff.mpr (Prod.ext (u.injOn hp.1 hu (congrArg Prod.fst hcz))
      (v.injOn hp.2 hv (congrArg Prod.snd hcz)))
  · intro hp
    rw [mem_singleton_iff.mp hp]
    exact ⟨⟨⟨⟨hu, hv⟩, hz⟩, hVcenter⟩, h.incidence⟩

/-- Both entire original windows enter the compactness argument, and the
isolation is for literal hits in the full source product. -/
theorem finiteNativeHits_holds (P : Problem D S T) (I : ImmersedSurface M f') :
    finiteNativeHitsTarget P I := by
  intro hwin htr
  let hits : Set (A × B) := {p | f' p.1 = g p.2}
  have hclosed : IsClosed hits := by
    let : T2Space M.Space := D.ambient_t2
    have he : hits = {p | M.into (f' p.1) = M.into (g p.2)} := by
      ext p
      change f' p.1 = g p.2 ↔ M.into (f' p.1) = M.into (g p.2)
      exact ⟨congrArg M.into, fun h => M.embedding.injective h⟩
    rw [he]
    exact isClosed_eq (M.into.continuous.comp (f'.continuous.comp continuous_fst))
      (M.into.continuous.comp (g.continuous.comp continuous_snd))
  have hcompact : IsCompact hits := by
    have hsub : hits ⊆ P.first.window ×ˢ P.second.window := fun p hp => hwin p.1 p.2 hp
    have h := (P.first.compact.prod P.second.compact).inter_right hclosed
    rwa [inter_eq_right.mpr hsub] at h
  let : DiscreteTopology hits := discreteTopology_subtype_iff'.mpr (by
    intro p hp
    obtain ⟨U, ho, he⟩ := isolateNativeHit I p.1 p.2 (htr p.1 p.2 hp)
    exact ⟨U, ho, he⟩)
  let : CompactSpace hits := isCompact_iff_compactSpace.mp hcompact
  exact finite_coe_iff.mp (finite_of_compact_of_discrete (X := hits))

end Poincare4D.GPL.Global
