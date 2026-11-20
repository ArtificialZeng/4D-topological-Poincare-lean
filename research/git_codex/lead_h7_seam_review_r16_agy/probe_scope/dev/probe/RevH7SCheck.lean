import H7SSeam
import H7SCounter
import H7SLive

noncomputable section
set_option autoImplicit false
open Set Topology TopologicalSpace
open scoped ContDiff Manifold ContinuousMap
namespace Poincare4D.RevH7S

open Section10Skeleton Section10SkeletonR3 Section10H6 ProperCobordism
open OriginalCountableMorseDecomposition Section10RequestBridge Poincare4D.H7S

/-! ## 1. The packet's counterexample already fails with `transfer = ∅` -/

theorem counter_already_fails_empty_transfer :
    let Z := Sanity.triad Sphere4
    ∃ x : W (⊤ : Opens Sphere4),
      Nonempty (TopCertificate Z) ∧ Nonempty (CancellingPresentation Z) ∧
      Nonempty (TriadProduct Z) ∧
      Z.carrier = exchangedCarrier Z.carrier ∅ ∅ ∧
      x ∈ Z.carrier ∩ Z.carrier ∧ x ∉ Z.upper ∧ x ∉ Z.lower ∧ x ∉ Z.side ∧
      ¬ FaceIncidence Z Z := by
  intro Z
  have hp : (EuclideanSpace.single (0 : Fin 5) (1 : ℝ)) ∈ Sphere4 := by simp [Sphere4]
  let half : unitInterval := ⟨1 / 2, by constructor <;> norm_num⟩
  let x := Sanity.pt Sphere4 ⟨_, hp⟩ half
  have hxU : x ∉ Z.upper := by
    intro hx; have h := congrArg Subtype.val (show half = 1 from hx); norm_num [half] at h
  have hxL : x ∉ Z.lower := by
    intro hx; have h := congrArg Subtype.val (show half = 0 from hx); norm_num [half] at h
  refine ⟨x, ⟨Sanity.certificate Sphere4⟩, ⟨Sanity.presentation Sphere4⟩,
    ⟨Sanity.product Sphere4⟩, Sanity.exchange_empty Sphere4, ⟨mem_univ _, mem_univ _⟩,
    hxU, hxL, fun h => h, ?_⟩
  intro h
  rcases h ⟨mem_univ x, mem_univ x⟩ with (⟨hu, _⟩ | ⟨hl, _⟩) | ⟨hs, _⟩
  · exact hxU hu
  · exact hxL hl
  · exact hs

/-! ## 2. Exact equivalence of `FirstExchangeOwnership` with directed `(0,1)` incidence,
and refutation from a handle-oriented `lower ∩ lower` seam point -/

section Actual
variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] {U : Opens P}
  {R : OriginalRealization U} {E : Section10SkeletonR2.ImprovedEndsR2 R}
  {B : BlueprintR3 E} {T : RawMiddle B} {N : PassNormalization T}
  {C : PostPassConfiguration N} {X : PostPassTowers N C} {J : RequestFamily N C X}
  {H : ReturnedFamilyR3 J.toLegacy} {M : PrescribedMotionR3 H}
  {I : WhitneyActionR3 (N.toLegacy X) H M}

theorem firstExchangeOwnership_iff_directed (C₀ : ExchangedChunk I 0) (C₁ : ExchangedChunk I 1) :
    FirstExchangeOwnership C₀ C₁ ↔
      C₀.triad.carrier ∩ C₁.triad.carrier ⊆
        (C₀.triad.upper ∩ C₁.triad.lower) ∪ (C₀.triad.side ∩ C₁.triad.side) := by
  obtain ⟨h₀, h₁⟩ := first_exchange_formulas C₀ C₁
  constructor
  · intro h x ⟨hx₀, hx₁⟩
    by_cases hs : x ∈ C₀.triad.side ∩ C₁.triad.side
    · exact Or.inr hs
    · refine Or.inl (h x (h₀ ▸ hx₀) (h₁ ▸ hx₁) ?_)
      intro hraw; exact hs ⟨C₀.side_eq ▸ hraw.1, C₁.side_eq ▸ hraw.2⟩
  · intro h x hx₀ hx₁ hraw
    have hmem : x ∈ C₀.triad.carrier ∩ C₁.triad.carrier := ⟨h₀.symm ▸ hx₀, h₁.symm ▸ hx₁⟩
    rcases h hmem with hul | hs
    · exact hul
    · exact (hraw ⟨C₀.side_eq ▸ hs.1, C₁.side_eq ▸ hs.2⟩).elim

theorem lower_lower_refutes_ownership_and_faces
    (C₀ : ExchangedChunk I 0) (C₁ : ExchangedChunk I 1)
    {x : W U} (h₀ : x ∈ C₀.triad.lower) (h₁ : x ∈ C₁.triad.lower)
    (hns : x ∉ C₀.triad.side ∩ C₁.triad.side) :
    ¬ FirstExchangeOwnership C₀ C₁ ∧ ¬ FaceIncidence C₀.triad C₁.triad := by
  have hx₀U : x ∉ C₀.triad.upper := Disjoint.notMem_of_mem_left C₀.certificate.ends_disjoint h₀
  have hx₁U : x ∉ C₁.triad.upper := Disjoint.notMem_of_mem_left C₁.certificate.ends_disjoint h₁
  have hxC : x ∈ C₀.triad.carrier ∩ C₁.triad.carrier :=
    ⟨C₀.triad.lower_in h₀, C₁.triad.lower_in h₁⟩
  constructor
  · intro ho
    rcases (firstExchangeOwnership_iff_directed C₀ C₁).mp ho hxC with ⟨hu, _⟩ | hs
    · exact hx₀U hu
    · exact hns hs
  · intro hf
    rcases hf hxC with (⟨hu, _⟩ | ⟨_, hu⟩) | hs
    · exact hx₀U hu
    · exact hx₁U hu
    · exact hns hs

end Actual

/-! ## 3. Parity flip of `RelTriad` and `TriadProduct`, plus universal `ExchangedSeamIncidence` -/

section Flip
variable {P : Type} [TopologicalSpace P] {U : Opens P}

def flipEdgeEquiv (Z : RelTriad U) : Z.edge ≃ₜ (Z.side ∩ Z.upper : Set (W U)) where
  toFun e :=
    let q := Z.side_chart.symm (e, 1)
    ⟨q.val, q.property, (Z.side_upper q).mpr (by simp [q])⟩
  invFun u := (Z.side_chart ⟨u.val, u.property.1⟩).1
  left_inv e := by simp
  right_inv u := by
    apply Subtype.ext
    have h1 : (Z.side_chart ⟨u.val, u.property.1⟩).2 = 1 :=
      (Z.side_upper ⟨u.val, u.property.1⟩).mp u.property.2
    have hpair : ((Z.side_chart ⟨u.val, u.property.1⟩).1, (1 : unitInterval)) =
        Z.side_chart ⟨u.val, u.property.1⟩ := Prod.ext rfl h1.symm
    change (Z.side_chart.symm ((Z.side_chart ⟨u.val, u.property.1⟩).1, 1)).val = u.val
    rw [hpair, Z.side_chart.symm_apply_apply]
  continuous_toFun :=
    (continuous_subtype_val.comp (Z.side_chart.symm.continuous.comp
      (continuous_id.prodMk continuous_const))).subtype_mk _
  continuous_invFun :=
    continuous_fst.comp (Z.side_chart.continuous.comp
      (continuous_subtype_val.subtype_mk _))

def flipTriad (Z : RelTriad U) : RelTriad U where
  carrier := Z.carrier
  lower := Z.upper
  upper := Z.lower
  side := Z.side
  edge := Z.side ∩ Z.upper
  boundary := Z.upper ∪ Z.side ∪ Z.lower
  compact := Z.compact
  lower_compact := Z.upper_compact
  upper_compact := Z.lower_compact
  side_compact := Z.side_compact
  lower_in := Z.upper_in
  upper_in := Z.lower_in
  side_in := Z.side_in
  boundary_eq := rfl
  edge_eq := rfl
  side_chart :=
    { toFun := fun x => (flipEdgeEquiv Z (Z.side_chart x).1, unitInterval.symm (Z.side_chart x).2)
      invFun := fun q => Z.side_chart.symm ((flipEdgeEquiv Z).symm q.1, unitInterval.symm q.2)
      left_inv := fun x => by simp
      right_inv := fun q => Prod.ext (by simp) (by simp)
      continuous_toFun :=
        ((flipEdgeEquiv Z).continuous.comp (continuous_fst.comp Z.side_chart.continuous)).prodMk
          (unitInterval.continuous_symm.comp (continuous_snd.comp Z.side_chart.continuous))
      continuous_invFun :=
        Z.side_chart.symm.continuous.comp
          (((flipEdgeEquiv Z).symm.continuous.comp continuous_fst).prodMk
            (unitInterval.continuous_symm.comp continuous_snd)) }
  side_lower := fun x => by
    change x.val ∈ Z.upper ↔ unitInterval.symm (Z.side_chart x).2 = 0
    rw [Z.side_upper x]
    constructor
    · intro h; rw [h]; exact unitInterval.symm_one
    · intro h; have := congrArg unitInterval.symm h; simpa using this
  side_upper := fun x => by
    change x.val ∈ Z.lower ↔ unitInterval.symm (Z.side_chart x).2 = 1
    rw [Z.side_lower x]
    constructor
    · intro h; rw [h]; exact unitInterval.symm_zero
    · intro h; have := congrArg unitInterval.symm h; simpa using this

theorem triadProduct_lower_iff {Z : RelTriad U} (p : TriadProduct Z) (x : Z.carrier) :
    x.val ∈ Z.lower ↔ (p.e x).2 = 0 := by
  constructor
  · intro hx
    have h := p.lower ⟨x.val, hx⟩
    exact congrArg Prod.snd h
  · intro h0
    let y := (p.e x).1
    have he : p.e x = p.e ⟨y.val, Z.lower_in y.property⟩ := by
      rw [p.lower y]; exact Prod.ext rfl h0
    have hEq := congrArg Subtype.val (p.e.injective he)
    exact hEq ▸ y.property

def flipTopEquiv {Z : RelTriad U} (p : TriadProduct Z) : Z.lower ≃ₜ Z.upper where
  toFun y := ⟨(p.e.symm (y, 1)).val, (p.upper _).mpr (by simp)⟩
  invFun z := (p.e ⟨z.val, Z.upper_in z.property⟩).1
  left_inv y := by simp
  right_inv z := by
    apply Subtype.ext
    have h1 : (p.e ⟨z.val, Z.upper_in z.property⟩).2 = 1 := (p.upper _).mp z.property
    have hpair : ((p.e ⟨z.val, Z.upper_in z.property⟩).1, (1 : unitInterval)) =
        p.e ⟨z.val, Z.upper_in z.property⟩ := Prod.ext rfl h1.symm
    change (p.e.symm ((p.e ⟨z.val, Z.upper_in z.property⟩).1, 1)).val = z.val
    rw [hpair, p.e.symm_apply_apply]
  continuous_toFun :=
    (continuous_subtype_val.comp (p.e.symm.continuous.comp
      (continuous_id.prodMk continuous_const))).subtype_mk _
  continuous_invFun :=
    continuous_fst.comp (p.e.continuous.comp (continuous_subtype_val.subtype_mk _))

def flipProduct {Z : RelTriad U} (p : TriadProduct Z) : TriadProduct (flipTriad Z) where
  e :=
    { toFun := fun x => (flipTopEquiv p (p.e x).1, unitInterval.symm (p.e x).2)
      invFun := fun q => p.e.symm ((flipTopEquiv p).symm q.1, unitInterval.symm q.2)
      left_inv := fun x => by
        simp only [Homeomorph.symm_apply_apply, unitInterval.symm_symm, Prod.eta]
        exact p.e.symm_apply_apply x
      right_inv := fun q => Prod.ext
        (by simp only [Homeomorph.apply_symm_apply]; exact (flipTopEquiv p).apply_symm_apply q.1)
        (by simp)
      continuous_toFun :=
        ((flipTopEquiv p).continuous.comp (continuous_fst.comp p.e.continuous)).prodMk
          (unitInterval.continuous_symm.comp (continuous_snd.comp p.e.continuous))
      continuous_invFun :=
        p.e.symm.continuous.comp
          (((flipTopEquiv p).symm.continuous.comp continuous_fst).prodMk
            (unitInterval.continuous_symm.comp continuous_snd)) }
  lower := fun z => by
    have h1 : (p.e ⟨z.val, Z.upper_in z.property⟩).2 = 1 := (p.upper _).mp z.property
    apply Prod.ext
    · exact (flipTopEquiv p).apply_symm_apply z
    · change unitInterval.symm (p.e ⟨z.val, Z.upper_in z.property⟩).2 = 0
      rw [h1]; exact unitInterval.symm_one
  upper := fun x => by
    change x.val ∈ Z.lower ↔ unitInterval.symm (p.e x).2 = 1
    rw [triadProduct_lower_iff p x]
    constructor
    · intro h; rw [h]; exact unitInterval.symm_zero
    · intro h; have := congrArg unitInterval.symm h; simpa using this
  side := fun x => by
    let xc : Z.carrier := ⟨x.val, Z.side_in x.property⟩
    have hs := p.side x
    apply Prod.ext
    · let q : Z.side := Z.side_chart.symm ((Z.side_chart x).1, 1)
      have hq := p.side q
      have hq1 : (p.e ⟨q.val, Z.side_in q.property⟩).1 = (p.e xc).1 := by
        apply Subtype.ext
        have a := congrArg Prod.fst hq
        have b := congrArg Prod.fst hs
        simp [q] at a
        exact a.trans b.symm
      have hq2 : (p.e ⟨q.val, Z.side_in q.property⟩).2 = 1 := by
        have a := congrArg Prod.snd hq
        simpa [q] using a
      have heq : p.e ⟨q.val, Z.side_in q.property⟩ = ((p.e xc).1, 1) := Prod.ext hq1 hq2
      have hinv := congrArg (fun a => (p.e.symm a).val) heq
      rw [p.e.symm_apply_apply] at hinv
      exact hinv.symm
    · exact congrArg unitInterval.symm (congrArg Prod.snd hs)

def orientedTriad (flipEven : Bool) (i : ℕ) (Z : RelTriad U) : RelTriad U :=
  if ((i % 2 == 0) == flipEven) then flipTriad Z else Z

def ExchangedSeamIncidence (Z : ℕ → RelTriad U) : Prop :=
  ∀ i j (x : W U), i ≠ j →
    x ∈ (Z i).carrier → x ∈ (Z j).carrier →
    x ∉ (Z i).side ∩ (Z j).side →
    i % 2 ≠ j % 2 ∧ x ∈ (Z i).lower ∧ x ∈ (Z j).lower

theorem oriented_faceIncidence_all (flipEven : Bool) (Z : ℕ → RelTriad U)
    (h : ExchangedSeamIncidence Z) :
    ∀ i j, i ≠ j → FaceIncidence (orientedTriad flipEven i (Z i))
      (orientedTriad flipEven j (Z j)) := by
  intro i j hij x ⟨hxi, hxj⟩
  have hci : (orientedTriad flipEven i (Z i)).carrier = (Z i).carrier := by
    unfold orientedTriad; split <;> rfl
  have hcj : (orientedTriad flipEven j (Z j)).carrier = (Z j).carrier := by
    unfold orientedTriad; split <;> rfl
  have hsi : (orientedTriad flipEven i (Z i)).side = (Z i).side := by
    unfold orientedTriad; split <;> rfl
  have hsj : (orientedTriad flipEven j (Z j)).side = (Z j).side := by
    unfold orientedTriad; split <;> rfl
  by_cases hs : x ∈ (Z i).side ∩ (Z j).side
  · exact Or.inr ⟨hsi ▸ hs.1, hsj ▸ hs.2⟩
  · obtain ⟨hpar, hli, hlj⟩ := h i j x hij (hci ▸ hxi) (hcj ▸ hxj) hs
    unfold orientedTriad
    cases flipEven <;> rcases Nat.mod_two_eq_zero_or_one i with hi | hi <;>
      rcases Nat.mod_two_eq_zero_or_one j with hj | hj
    all_goals try exact (hpar (hi.trans hj.symm)).elim
    all_goals simp [hi, hj, flipTriad]
    all_goals first | exact Or.inl (Or.inl ⟨hli, hlj⟩) | exact Or.inl (Or.inr ⟨hli, hlj⟩)

end Flip

/-! ## 4. Disjoint-interior pre-exchange chunks still fail `FaceIncidence` under a flip -/

section HalfCounter

private def halfPt : unitInterval := ⟨1 / 2, by constructor <;> norm_num⟩

private def lowerHalfTriad : RelTriad (⊤ : Opens Sphere4) where
  carrier := {w | (w.val.2 : ℝ) ≤ 1 / 2}
  lower := {w | w.val.2 = 0}
  upper := {w | w.val.2 = halfPt}
  side := ∅
  edge := ∅
  boundary := {w | w.val.2 = 0} ∪ ∅ ∪ {w | w.val.2 = halfPt}
  compact := (isClosed_le (continuous_subtype_val.comp (continuous_snd.comp continuous_subtype_val))
    continuous_const).isCompact
  lower_compact := (Sanity.isClosed_lowerSet Sphere4).isCompact
  upper_compact := (isClosed_eq (continuous_snd.comp continuous_subtype_val) continuous_const).isCompact
  side_compact := isCompact_empty
  lower_in := fun _ hw => by change ((_ : unitInterval) : ℝ) ≤ 1 / 2; rw [hw]; norm_num
  upper_in := fun _ hw => by change ((_ : unitInterval) : ℝ) ≤ 1 / 2; rw [hw]; norm_num [halfPt]
  side_in := empty_subset _
  boundary_eq := rfl
  edge_eq := (empty_inter _).symm
  side_chart := Sanity.emptyHomeo _ _
  side_lower := fun x => x.property.elim
  side_upper := fun x => x.property.elim

private def upperHalfTriad : RelTriad (⊤ : Opens Sphere4) where
  carrier := {w | 1 / 2 ≤ (w.val.2 : ℝ)}
  lower := {w | w.val.2 = halfPt}
  upper := {w | w.val.2 = 1}
  side := ∅
  edge := ∅
  boundary := {w | w.val.2 = halfPt} ∪ ∅ ∪ {w | w.val.2 = 1}
  compact := (isClosed_le continuous_const
    (continuous_subtype_val.comp (continuous_snd.comp continuous_subtype_val))).isCompact
  lower_compact := (isClosed_eq (continuous_snd.comp continuous_subtype_val) continuous_const).isCompact
  upper_compact := (Sanity.isClosed_upperSet Sphere4).isCompact
  side_compact := isCompact_empty
  lower_in := fun _ hw => by change (1 / 2 : ℝ) ≤ (_ : unitInterval); rw [hw]; norm_num [halfPt]
  upper_in := fun _ hw => by change (1 / 2 : ℝ) ≤ (_ : unitInterval); rw [hw]; norm_num
  side_in := empty_subset _
  boundary_eq := rfl
  edge_eq := (empty_inter _).symm
  side_chart := Sanity.emptyHomeo _ _
  side_lower := fun x => x.property.elim
  side_upper := fun x => x.property.elim

theorem disjoint_pre_chunks_flip_breaks_faces :
    FaceIncidence lowerHalfTriad upperHalfTriad ∧
    (flipTriad lowerHalfTriad).carrier = lowerHalfTriad.carrier ∧
    ¬ FaceIncidence (flipTriad lowerHalfTriad) upperHalfTriad := by
  refine ⟨?_, rfl, ?_⟩
  · intro x ⟨h0, h1⟩
    have heq : (x.val.2 : ℝ) = 1 / 2 := le_antisymm h0 h1
    have ht : x.val.2 = halfPt := Subtype.ext heq
    exact Or.inl (Or.inl ⟨ht, ht⟩)
  · intro hf
    have hp : (EuclideanSpace.single (0 : Fin 5) (1 : ℝ)) ∈ Sphere4 := by simp [Sphere4]
    let x := Sanity.pt Sphere4 ⟨_, hp⟩ halfPt
    have hx : x ∈ (flipTriad lowerHalfTriad).carrier ∩ upperHalfTriad.carrier :=
      ⟨by norm_num [flipTriad, lowerHalfTriad, x, Sanity.pt, halfPt],
       by norm_num [upperHalfTriad, x, Sanity.pt, halfPt]⟩
    rcases hf hx with (⟨hu, _⟩ | ⟨_, hu⟩) | ⟨hs, _⟩
    · have h := congrArg Subtype.val (show halfPt = 0 from hu); norm_num [halfPt] at h
    · have h := congrArg Subtype.val (show halfPt = 1 from hu); norm_num [halfPt] at h
    · exact hs

end HalfCounter

#print axioms counter_already_fails_empty_transfer
#print axioms firstExchangeOwnership_iff_directed
#print axioms lower_lower_refutes_ownership_and_faces
#print axioms flipProduct
#print axioms oriented_faceIncidence_all
#print axioms disjoint_pre_chunks_flip_breaks_faces

end Poincare4D.RevH7S
