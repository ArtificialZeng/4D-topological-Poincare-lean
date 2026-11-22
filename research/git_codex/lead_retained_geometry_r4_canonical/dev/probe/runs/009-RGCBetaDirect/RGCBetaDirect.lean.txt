import RGCConsumerTheorems
import BetaGeneralAdapter
import BetaRecognitionAdapter

/-!
# Direct R4 Ports of Downstream Beta Interior, Sphere-Bridge, and Layer-Localization Consumers

Proves the R4 counterparts of `BetaInterior.geometry_iff_interiorConditions`,
`BetaSphereBridge.beta_recognition_of_compact_core`, and
`BetaLocalization.actualBetaRecognition_of_layers` directly on `BetaPresentationR4 D`
without going through `r3ToR1SBDefiningData` or any raw stage comparison.
-/

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false

open Set Metric Topology
open scoped ContinuousMap

namespace Poincare4D.ActualBetaDesignR4
open FiniteBranchingPlumbingTower PlacementContractR3 BetaLocalization

section InteriorR4
variable {T : LevelTree} {D : SBDefiningData T}

theorem attaching_not_region_r4 (D : SBDefiningData T)
    (a : RootTorus T) (v : Vertex T 2) :
    standardMark (CoreCassonTarget.rootKinks T) a ∉ D.region 1 v := by
  intro h
  have hi := D.nested 0 v h
  have hn := (D.finiteModel 0 (rootMark T 0 a)).property
  rw [D.finite_root 0 a] at hn
  exact hn (mem_iUnion.mpr ⟨(T.children 1 v).1, hi⟩)

theorem defining_attaching_singleton_r4 (D : SBDefiningData T)
    (a : RootTorus T) (y : FullHandle T)
    (h : D.q (standardMark (CoreCassonTarget.rootKinks T) a) = D.q y) :
    y = standardMark (CoreCassonTarget.rootKinks T) a := by
  let p : FullHandle T := standardMark (CoreCassonTarget.rootKinks T) a
  have step : ∀ x y : FullHandle T, D.relation x y → (x = p ↔ y = p) := by
    intro x y hxy
    rcases hxy with he | he
    · simp [he]
    · constructor
      · intro hx; obtain ⟨v, hv, -⟩ := he 1
        exact (attaching_not_region_r4 D a v (by simpa only [hx] using hv)).elim
      · intro hy; obtain ⟨v, -, hv⟩ := he 1
        exact (attaching_not_region_r4 D a v (by simpa only [hy] using hv)).elim
  have lift : ∀ {x y : FullHandle T}, Relation.EqvGen D.relation x y → (x = p ↔ y = p) := by
    intro x y he
    induction he with
    | rel x y hxy => exact step x y hxy
    | refl _ => rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih1 ih2 => exact ih1.trans ih2
  exact (lift (Quot.eqvGen_exact h)).mp rfl

theorem closed_closedAttaching_r4 (D : SBDefiningData T) :
    IsClosed (range D.closedAttaching) := by
  have he : D.q ⁻¹' range D.closedAttaching =
      {x : FullHandle T | ‖(x.1 : ℂ)‖ = FiniteKinkPorts.outerRadius (CoreCassonTarget.rootKinks T)} := by
    ext x
    constructor
    · rintro ⟨a, ha⟩
      rw [defining_attaching_singleton_r4 D a x ha]
      exact mem_sphere_zero_iff_norm.mp a.1.property
    · intro hx
      exact ⟨(⟨x.1.val, mem_sphere_zero_iff_norm.mpr hx⟩, x.2), rfl⟩
  apply isQuotientMap_quot_mk.isCoinducing.isClosed_preimage.mp
  change IsClosed (D.q ⁻¹' range D.closedAttaching)
  rw [he]
  exact isClosed_eq (continuous_subtype_val.comp continuous_fst).norm continuous_const

theorem negative_eq_closed_r4 (B : BetaPresentationR4 D) :
    B.negativeFace = Subtype.val ⁻¹' range D.closedAttaching := by
  ext x
  constructor
  · rintro ⟨a, ha⟩
    exact ⟨fullParameter _ a, ha⟩
  · rintro ⟨a, ha⟩
    have hn : ‖(a.2 : ℂ)‖ < GlobalSelfPlumbing.normalRadius := by
      apply lt_of_le_of_ne (mem_closedBall_zero_iff.mp a.2.property)
      intro he
      exact x.property ⟨standardMark _ a, Or.inl he, ha⟩
    exact ⟨(a.1, ⟨a.2.val, mem_ball_zero_iff.mpr hn⟩), ha⟩

theorem interior_open_source_retained_r4 (B : BetaPresentationR4 D) : IsOpen B.Interior := by
  change IsOpen B.negativeFaceᶜ
  rw [negative_eq_closed_r4]
  exact ((closed_closedAttaching_r4 D).preimage continuous_subtype_val).isOpen_compl

structure BetaInteriorGeometryR4 (B : BetaPresentationR4 D) : Prop where
  proper : IsProperMap B.q
  regular_negative : ∀ x, x ∈ B.negativeFace → ∀ z, B.q z = B.q x → z = x

theorem geometry_of_support_separation_r4 (B : BetaPresentationR4 D)
    (hp : IsProperMap B.q) (hs : Disjoint B.negativeFace B.support) :
    BetaInteriorGeometryR4 B :=
  ⟨hp, fun _ hx _ hz => (B.singleton_off_support (Set.disjoint_left.mp hs hx) hz.symm).symm⟩

theorem geometry_iff_interiorConditions_r4 (B : BetaPresentationR4 D)
    {Y X : Type} [MetricSpace Y] [MetricSpace X]
    (r : B.Space ≃ₜ Y) (m : X ≃ₜ D.Retained) (q : C(X, Y))
    (model_eq : ∀ x, q x = realizedBetaMapR4 B r (m x)) :
    BetaInteriorGeometryR4 B ↔ InteriorConditions q (m ⁻¹' B.Interior) := by
  have hcomp : (q : X → Y) = r ∘ B.q ∘ m := funext model_eq
  have hquot : IsQuotientMap q := by
    rw [hcomp]; exact (r.isQuotientMap.comp B.quotient_q).comp m.isQuotientMap
  have hsurj : Function.Surjective q := hquot.surjective
  have hopen : IsOpen (m ⁻¹' B.Interior) :=
    (interior_open_source_retained_r4 B).preimage m.continuous
  constructor
  · intro g
    have hprop : IsProperMap q := by rw [hcomp]; exact r.isProperMap.comp (g.proper.comp m.isProperMap)
    have hreg : ∀ x, x ∉ m ⁻¹' B.Interior → ∀ z, q z = q x → z = x := by
      intro x hx z h
      have hneg : m x ∈ B.negativeFace := by simpa [BetaPresentationR4.Interior] using hx
      exact m.injective (g.regular_negative (m x) hneg (m z)
        (r.injective ((model_eq z).symm.trans (h.trans (model_eq x)))))
    have hsat : q ⁻¹' (q '' (m ⁻¹' B.Interior)) = m ⁻¹' B.Interior := by
      ext x; constructor
      · rintro ⟨z, hz, hzx⟩; by_contra hx; exact hx (hreg x hx z hzx ▸ hz)
      · intro hx; exact ⟨x, hx, rfl⟩
    have hopenT : IsOpen (q '' (m ⁻¹' B.Interior)) :=
      hquot.isCoinducing.isOpen_preimage.mp (by rwa [hsat])
    exact ⟨hprop, hsurj, hopen, hopenT, hsat, hreg⟩
  · intro hc
    constructor
    · have he : (B.q : D.Retained → B.Space) = r.symm ∘ q ∘ m.symm := by
        funext z; apply r.injective; simpa [realizedBetaMapR4] using (model_eq (m.symm z)).symm
      rw [he]
      exact r.symm.isProperMap.comp (hc.proper.comp m.symm.isProperMap)
    · intro x hx z h
      have hout : m.symm x ∉ m ⁻¹' B.Interior := by simpa [BetaPresentationR4.Interior] using hx
      have he : q (m.symm z) = q (m.symm x) := by
        rw [model_eq, model_eq]
        change r (B.q (m (m.symm z))) = r (B.q (m (m.symm x)))
        simp [h]
      exact m.symm.injective (hc.regular_complement (m.symm x) hout (m.symm z) he)

end InteriorR4

/-- Direct R4 port of `BetaSphereBridge.beta_recognition_of_compact_core`. -/
theorem beta_recognition_of_compact_core_r4
    {L : LevelTree} {D : SBDefiningData L} (B : BetaPresentationR4 D)
    {Y : Type} [MetricSpace Y] (r : B.Space ≃ₜ Y)
    (X : Type) [MetricSpace X] (m : X ≃ₜ D.Retained) (q : C(X, Y))
    (hq : ∀ x, q x = realizedBetaMapR4 B r (m x))
    (U : Set X) (hproper : IsProperMap q) (hsur : Function.Surjective q)
    (hU : IsOpen U) (hV : IsOpen (q '' U)) (hsat : q ⁻¹' (q '' U) = U)
    (hsingle : ∀ x, x ∉ U → ∀ z, q z = q x → z = x)
    (S T : Type) [MetricSpace S] [CompactSpace S] [MetricSpace T] [CompactSpace T]
    (d : BetaSphereBridge.CompactCoreData q U (m ⁻¹' range B.collar) S T)
    (happ : BetaSphereBridge.UniformRelative d.f d.C) :
    actualBetaRecognitionTargetR4 B r := by
  have heq : (realizedBetaMapR4 B r : D.Retained → Y) = q ∘ m.symm := by
    funext x; simpa using (hq (m.symm x)).symm
  refine ⟨by rw [heq]; exact hproper.comp m.symm.isProperMap, ?_⟩
  have hrel := BetaSphereBridge.compactCoreBridge_holds X Y q U (m ⁻¹' range B.collar)
    hproper hsur hU hV hsat hsingle S T d happ
  intro η hη hp
  obtain ⟨h, he, hfix⟩ := hrel (η ∘ m) (hη.comp m.continuous) (fun x => hp (m x))
  refine ⟨m.symm.trans h, fun x => ?_, fun x hx => ?_⟩
  · simpa [Function.comp_def, hq] using he (m.symm x)
  · simpa [hq] using hfix (m.symm x) (by simpa using hx)

/-- Direct R4 port of `BetaLocalization.actualBetaRecognition_of_layers`. -/
theorem actualBetaRecognition_of_layers_r4
    {L : LevelTree} {D : SBDefiningData L} (B : BetaPresentationR4 D)
    {Y : Type} [MetricSpace Y] (r : B.Space ≃ₜ Y)
    (X : Type) [MetricSpace X] (m : X ≃ₜ D.Retained) (q : C(X, Y))
    (model_eq : ∀ x, q x = realizedBetaMapR4 B r (m x))
    (hc : InteriorConditions q (m ⁻¹' B.Interior))
    (layers : InteriorLayers q (m ⁻¹' B.Interior) (m ⁻¹' range B.collar)) :
    actualBetaRecognitionTargetR4 B r := by
  have heq : (realizedBetaMapR4 B r : D.Retained → Y) = q ∘ m.symm := by
    funext x; simpa using (model_eq (m.symm x)).symm
  refine ⟨by rw [heq]; exact hc.proper.comp m.symm.isProperMap, ?_⟩
  have hrel := interior_layer_localization q (m ⁻¹' B.Interior) (m ⁻¹' range B.collar) hc layers
  intro η hη hp
  obtain ⟨h, he, hfix⟩ := hrel (η ∘ m) (hη.comp m.continuous) (fun x => hp (m x))
  refine ⟨m.symm.trans h, fun x => ?_, fun x hx => ?_⟩
  · simpa [Function.comp_def, model_eq] using he (m.symm x)
  · simpa [model_eq] using hfix (m.symm x) (by simpa using hx)

end Poincare4D.ActualBetaDesignR4
