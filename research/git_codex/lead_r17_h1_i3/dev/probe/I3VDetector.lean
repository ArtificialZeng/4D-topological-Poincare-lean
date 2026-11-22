import I3VSplitTail

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

open Set Function Metric Topology TopologicalSpace
open scoped Manifold ContDiff ContinuousMap

namespace Poincare4D.H1.Handle.I3V

open Section10Skeleton OriginalCountableMorseDecomposition ProperCobordism
open DifferentialGeometry.Topology NativeComparisonTransport I3C I3U

variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ, Euclidean4) ∞ P] {U : Opens P}

attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

/-- A detector defined everywhere outside `interior X₂`, constant on `sideSet U s \ interior X₂`,
detecting an essential loop in `X₁`. -/
structure OutsideComponentDetector (X₁ X₂ : Set (W U)) (s : Side) (T : Type)
    [TopologicalSpace T] where
  value : T
  map : C(((interior X₂)ᶜ : Set (W U)), T)
  side_const : ∀ x : ((interior X₂)ᶜ : Set (W U)), x.val ∈ sideSet U s → map x = value
  base : SidePart s X₁
  loop : Path (intoTail s X₁ base) (intoTail s X₁ base)
  hSub : X₁ ⊆ (interior X₂)ᶜ
  essential : ¬ ((loop.map (inc X₁ (interior X₂)ᶜ hSub).continuous).map map.continuous).Homotopic
    (Path.refl (map (inc X₁ (interior X₂)ᶜ hSub (intoTail s X₁ base))))

/-- Restrict an outside-component detector to `X₁`. -/
def OutsideComponentDetector.toSideLoopDetector {X₁ X₂ : Set (W U)} {s : Side} {T : Type}
    [TopologicalSpace T] (D : OutsideComponentDetector X₁ X₂ s T) : SideLoopDetector X₁ s T where
  value := D.value
  map := D.map.comp (inc X₁ (interior X₂)ᶜ D.hSub)
  side_const x hx := D.side_const (inc X₁ (interior X₂)ᶜ D.hSub x) hx
  base := D.base
  loop := D.loop
  essential := D.essential

/-- Extend a detector on a closed component `A` constantly over a disjoint closed component `B`. -/
theorem sideLoopDetector_extend_disjoint_closed {A B Y : Set (W U)} {s : Side} {T : Type}
    [TopologicalSpace T] (hY : Y = A ∪ B) (hA : IsClosed A) (hB : IsClosed B)
    (hD : Disjoint A B) (D : SideLoopDetector A s T) :
    Nonempty (SideLoopDetector Y s T) := by
  subst hY
  obtain ⟨F, hFA, hFB⟩ := closed_union_map hA hB D.map (ContinuousMap.const B D.value)
    (fun z ha hb => (disjoint_left.mp hD ha hb).elim)
  let j := inc A (A ∪ B) subset_union_left
  let p := intoSide s (show A ⊆ A ∪ B from subset_union_left) D.base
  refine ⟨⟨D.value, F, ?_, p, D.loop.map j.continuous, ?_⟩⟩
  · intro x hx
    rcases x.property with h | h
    · exact (hFA ⟨x.val, h⟩).trans (D.side_const ⟨x.val, h⟩ hx)
    · exact hFB ⟨x.val, h⟩
  · rintro ⟨H⟩
    apply D.essential
    have hp : F (intoTail s (A ∪ B) p) = D.map (intoTail s A D.base) := hFA (intoTail s A D.base)
    have hl : ((D.loop.map j.continuous).map F.continuous).cast hp.symm hp.symm =
        D.loop.map D.map.continuous := by
      apply Path.ext
      funext t
      exact hFA (D.loop t)
    have hr : (Path.refl (F (intoTail s (A ∪ B) p))).cast hp.symm hp.symm =
        Path.refl (D.map (intoTail s A D.base)) := by
      apply Path.ext
      funext t
      exact hp
    exact ⟨(H.pathCast hp.symm hp.symm).cast hl hr⟩

theorem connected_in_disjoint_closed {Z : Type*} [TopologicalSpace Z]
    {A B : Set Z} (hA : IsClosed A) (hB : IsClosed B) (hD : Disjoint A B)
    {K : Set Z} (hK : IsPreconnected K) (hSub : K ⊆ A ∪ B) {x : Z} (hxK : x ∈ K) (hxA : x ∈ A) :
    K ⊆ A := by
  by_contra hNot
  obtain ⟨y, hyK, hyA⟩ := Set.not_subset.mp hNot
  obtain ⟨z, hzK, hz1, hz2⟩ := hK Bᶜ Aᶜ hB.isOpen_compl hA.isOpen_compl
    (fun w hw => (hSub hw).elim (fun h1 => Or.inl fun h2 => disjoint_left.mp hD h1 h2)
      (fun h2 => Or.inr fun h1 => disjoint_left.mp hD h1 h2))
    ⟨x, hxK, fun h2 => disjoint_left.mp hD hxA h2⟩ ⟨y, hyK, hyA⟩
  exact (hSub hzK).elim hz2 hz1

theorem relativeWord_null_under_map {Y : Set (W U)} {s₀ : Side} {T : Type}
    [TopologicalSpace T] (F : C(Y, T)) (v : T)
    (hSide : ∀ x : Y, x.val ∈ sideSet U s₀ → F x = v)
    {k : ℕ} {A : Fin k → MarkedPath Y}
    (hMarks : ∀ i (hi : (A i).side = s₀),
      (((A i).path.map F.continuous).cast
        (hSide (intoTail (A i).side Y (A i).left) (hi ▸ (A i).left.property.2)).symm
        (hSide (intoTail (A i).side Y (A i).right) (hi ▸ (A i).right.property.2)).symm).Homotopic
        (Path.refl v))
    {s : Side} {p q : SidePart s Y} {γ : Path (intoTail s Y p) (intoTail s Y q)}
    (hγ : RelativeWord A s γ) (hs : s = s₀) :
    ((γ.map F.continuous).cast
      (hSide (intoTail s Y p) (hs ▸ p.property.2)).symm
      (hSide (intoTail s Y q) (hs ▸ q.property.2)).symm).Homotopic (Path.refl v) := by
  induction hγ with
  | @ofSide s p q δ =>
    subst hs
    have hEq : ((δ.map (intoTail s Y).continuous).map F.continuous).cast
        (hSide _ p.property.2).symm (hSide _ q.property.2).symm = Path.refl v := by
      apply Path.ext
      funext t
      exact hSide _ (δ t).property.2
    rw [hEq]
  | ofMark i => exact hMarks i hs
  | @hom s p q γ δ _ h ih =>
    subst hs
    obtain ⟨H⟩ := h
    have hEq : ((γ.map F.continuous).cast (hSide _ p.property.2).symm (hSide _ q.property.2).symm).Homotopic
        ((δ.map F.continuous).cast (hSide _ p.property.2).symm (hSide _ q.property.2).symm) :=
      ⟨(H.map F).pathCast (hSide _ p.property.2).symm (hSide _ q.property.2).symm⟩
    exact hEq.symm.trans (ih rfl)
  | @reverse s p q γ _ ih =>
    subst hs
    have hSymm : (γ.symm.map F.continuous).cast (hSide _ q.property.2).symm (hSide _ p.property.2).symm =
        ((γ.map F.continuous).cast (hSide _ p.property.2).symm (hSide _ q.property.2).symm).symm := by
      apply Path.ext
      funext t
      simp [Path.symm_apply]
    rw [hSymm]
    simpa only [Path.refl_symm] using (ih rfl).symm₂
  | @concat s p q r γ₁ γ₂ _ _ ih₁ ih₂ =>
    subst hs
    have hTr : ((γ₁.trans γ₂).map F.continuous).cast (hSide _ p.property.2).symm (hSide _ r.property.2).symm =
        ((γ₁.map F.continuous).cast (hSide _ p.property.2).symm (hSide _ q.property.2).symm).trans
          ((γ₂.map F.continuous).cast (hSide _ q.property.2).symm (hSide _ r.property.2).symm) := by
      apply Path.ext
      funext t
      simp [Path.trans_apply]
    rw [hTr]
    exact ((ih₁ rfl).hcomp (ih₂ rfl)).trans (Path.Homotopic.trans_refl _)

end Poincare4D.H1.Handle.I3V
