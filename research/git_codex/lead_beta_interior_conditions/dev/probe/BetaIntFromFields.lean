import BetaGeneralAdapter

noncomputable section
set_option autoImplicit false
open Set Metric Topology
namespace Poincare4D.BetaInterior
open FiniteBranchingPlumbingTower PlacementContract ActualBetaDesign
variable {T : LevelTree} {D : SBDefiningData T}

/-- The full attaching torus avoids every second-level region. -/
theorem attaching_not_region (D : SBDefiningData T)
    (a : FiniteKinkPorts.OuterTorus (CoreCassonTarget.rootKinks T))
    (v : Vertex T 2) :
    (⟨a.1.val,sphere_subset_closedBall a.1.property⟩,a.2) ∉ D.region 1 v := by
  intro h
  have hi := D.nested 0 v h
  have hn := (D.finiteModel 0 (Consumers.rootAttaching T 0 a)).property
  rw [D.finite_root 0 a] at hn
  exact hn (mem_iUnion.mpr ⟨(T.children 1 v).1,hi⟩)

/-- An attaching point is a singleton even in the raw defining quotient. -/
theorem defining_attaching_singleton (D : SBDefiningData T)
    (a : FiniteKinkPorts.OuterTorus (CoreCassonTarget.rootKinks T))
    (y : FullHandle T)
    (h : D.q (⟨a.1.val,sphere_subset_closedBall a.1.property⟩,a.2) = D.q y) :
    y = (⟨a.1.val,sphere_subset_closedBall a.1.property⟩,a.2) := by
  let p : FullHandle T := (⟨a.1.val,sphere_subset_closedBall a.1.property⟩,a.2)
  have step : ∀ x y : FullHandle T, D.relation x y → (x = p ↔ y = p) := by
    intro x y hxy
    rcases hxy with he | he
    · simp [he]
    · constructor
      · intro hx
        obtain ⟨v,hv,-⟩ := he 1
        exact (attaching_not_region D a v (by simpa only [hx] using hv)).elim
      · intro hy
        obtain ⟨v,-,hv⟩ := he 1
        exact (attaching_not_region D a v (by simpa only [hy] using hv)).elim
  have he : Relation.EqvGen D.relation p y := Quot.eqvGen_exact h
  have lift : ∀ {x y : FullHandle T}, Relation.EqvGen D.relation x y → (x = p ↔ y = p) := by
    intro x y he
    induction he with
    | rel x y hxy => exact step x y hxy
    | refl x => rfl
    | symm x y _ ih => exact ih.symm
    | trans x y z _ _ ih1 ih2 => exact ih1.trans ih2
  have hp := lift he
  exact hp.mp rfl

/-- The attaching-face image is closed in the raw defining quotient. -/
theorem closed_closedAttaching (D : SBDefiningData T) : IsClosed (range D.closedAttaching) := by
  have he : D.q ⁻¹' range D.closedAttaching =
      {x : FullHandle T | ‖(x.1 : ℂ)‖ = FiniteKinkPorts.outerRadius (CoreCassonTarget.rootKinks T)} := by
    ext x
    constructor
    · rintro ⟨a,ha⟩
      have hx := defining_attaching_singleton D a x ha
      rw [hx]
      exact by simpa only [mem_sphere, dist_zero_right, Set.mem_ofPred_eq, CoreCassonTarget.rootKinks, Consumers.rootKinks] using a.1.property
    · intro hx
      exact ⟨(⟨x.1.val,by simpa only [mem_sphere, dist_zero_right, Set.mem_ofPred_eq, CoreCassonTarget.rootKinks, Consumers.rootKinks] using hx⟩,x.2),rfl⟩
  apply isQuotientMap_quot_mk.isCoinducing.isClosed_preimage.mp
  change IsClosed (D.q ⁻¹' range D.closedAttaching)
  rw [he]
  exact isClosed_eq (continuous_subtype_val.comp continuous_fst).norm continuous_const

/-- Removing the positive normal rim converts the closed attaching face to its open face. -/
theorem negative_eq_closed (B : BetaPresentation D) :
    B.negativeFace = Subtype.val ⁻¹' range D.closedAttaching := by
  ext x
  constructor
  · rintro ⟨a,ha⟩
    exact ⟨(a.1,⟨a.2.val,ball_subset_closedBall a.2.property⟩),ha⟩
  · rintro ⟨a,ha⟩
    have hn : ‖(a.2 : ℂ)‖ < GlobalSelfPlumbing.normalRadius := by
      have hle := mem_closedBall_zero_iff.mp a.2.property
      apply lt_of_le_of_ne hle
      intro he
      apply x.property
      exact ⟨(⟨a.1.val,sphere_subset_closedBall a.1.property⟩,a.2),Or.inl he,ha⟩
    exact ⟨(a.1,⟨a.2.val,mem_ball_zero_iff.mpr hn⟩),ha⟩

variable (B : BetaPresentation D)

theorem interior_open_source_retained : IsOpen B.Interior := by
  change IsOpen B.negativeFaceᶜ
  rw [negative_eq_closed]
  exact ((closed_closedAttaching D).preimage continuous_subtype_val).isOpen_compl

variable {Y X : Type} [MetricSpace Y] [MetricSpace X]
    (r : B.Space ≃ₜ Y) (m : X ≃ₜ D.Retained) (q : C(X,Y))
    (model_eq : ∀ x, q x = realizedBetaMap B r (m x))

include model_eq in
theorem interior_surjective : Function.Surjective q := by
  intro y
  obtain ⟨z,hz⟩ := (B.quotient_q.surjective) (r.symm y)
  refine ⟨m.symm z,?_⟩
  rw [model_eq]
  change r (B.q (m (m.symm z))) = y
  simp [hz]

theorem interior_open_source : IsOpen (m ⁻¹' B.Interior) :=
  (interior_open_source_retained B).preimage m.continuous

include model_eq in
/-- The model equation transports the quotient-map certificate, not just surjectivity. -/
theorem interior_quotient : IsQuotientMap q := by
  have he : (q : X → Y) = r ∘ B.q ∘ m := funext model_eq
  rw [he]
  exact r.isQuotientMap.comp (B.quotient_q.comp m.isQuotientMap)

end Poincare4D.BetaInterior
