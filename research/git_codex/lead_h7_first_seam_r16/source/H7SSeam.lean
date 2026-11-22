import H7SStatements

noncomputable section
open Set Topology TopologicalSpace
open scoped ContDiff Manifold ContinuousMap
namespace Poincare4D.H7S

open Section10Skeleton Section10SkeletonR3 Section10H6 ProperCobordism
open OriginalCountableMorseDecomposition Section10RequestBridge

section Reads

variable {P : Type} [TopologicalSpace P] {U : Opens P} {A B : RelTriad U}

/-- The first product really ends at the ambient point read on the second lower face. -/
theorem firstRead_ends_at (p : TriadProduct A) (z : Incoming A B) :
    (p.e.symm (firstRead p z, 1)).val = z.val.val := by
  let x : A.carrier := ⟨z.val.val, A.upper_in z.property⟩
  have ht : (p.e x).2 = 1 := (p.upper x).mp z.property
  change (p.e.symm ((p.e x).1, 1)).val = x.val
  rw [← ht, Prod.eta, p.e.symm_apply_apply]

theorem firstRead_injective (p : TriadProduct A) : Function.Injective (firstRead (B := B) p) := by
  intro z z' he
  apply Subtype.ext
  apply Subtype.ext
  rw [← firstRead_ends_at p z, ← firstRead_ends_at p z', he]

theorem incoming_isClosed [T2Space P] : IsClosed (Incoming A B) :=
  A.upper_compact.isClosed.preimage continuous_subtype_val

theorem directed_overlap_of_owners
    (owner : ∀ (x : W U), x ∈ A.carrier → x ∈ B.carrier → x ∉ A.side ∩ B.side →
      x ∈ A.upper ∧ x ∈ B.lower) :
    A.carrier ∩ B.carrier = (A.upper ∩ B.lower) ∪ (A.side ∩ B.side) := by
  ext x
  constructor
  · intro ⟨ha, hb⟩
    by_cases hs : x ∈ A.side ∩ B.side
    · exact Or.inr hs
    · exact Or.inl (owner x ha hb hs)
  · rintro (⟨hu, hl⟩ | ⟨hs₀, hs₁⟩)
    · exact ⟨A.upper_in hu, B.lower_in hl⟩
    · exact ⟨A.side_in hs₀, B.side_in hs₁⟩

/-- The base read on a rooted line is its ambient P-coordinate. -/
def physicalBase (A : RelTriad U) : C(A.lower, P) :=
  ⟨fun y => y.val.val.1, continuous_fst.comp
    (continuous_subtype_val.comp continuous_subtype_val)⟩

/-- At rooted points of the first seam, the transported base alone distinguishes
the ambient seam points. This does not compare points from different seams. -/
theorem rootedIncomingBase_injective (p : TriadProduct A)
    (root : ∀ z : Incoming A B,
      (firstRead p z).val = bottom (U : Set P) (physicalBase A (firstRead p z))) :
    Function.Injective ((physicalBase A).comp (firstRead (B := B) p)) := by
  intro z z' he
  apply firstRead_injective p
  apply Subtype.ext
  rw [root z, root z']
  exact congrArg (bottom (U : Set P)) he

theorem continuationPasting_holds : ContinuationPastingTarget := by
  intro P _ _ U A B p base stop D other h
  obtain ⟨hd, hcover, hagree⟩ := h
  classical
  let inMark := incomingMark (B := B) p base stop
  have hmem (z : B.lower) : z ∉ Incoming A B → z ∈ D := by
    intro hz
    have hu : z ∈ Incoming A B ∪ D := hcover ▸ mem_univ z
    exact hu.resolve_left hz
  let paste (z : B.lower) : P × unitInterval :=
    if hz : z ∈ Incoming A B then inMark ⟨z, hz⟩ else other ⟨z, hmem z hz⟩
  have h_first (z : B.lower) (hz : z ∈ Incoming A B) : paste z = inMark ⟨z, hz⟩ := by
    simp [paste, hz]
  have h_other (z : B.lower) (hz : z ∈ D) : paste z = other ⟨z, hz⟩ := by
    by_cases hs : z ∈ Incoming A B
    · exact (h_first z hs).trans (hagree z hs hz).symm
    · simp [paste, hs]
  have hcont : Continuous paste := by
    apply continuousOn_univ.mp
    rw [← hcover, continuousOn_union_iff_of_isClosed incoming_isClosed hd]
    constructor
    · exact continuousOn_iff_continuous_domRestrict.mpr
        (inMark.continuous.congr fun z => (h_first z.val z.property).symm)
    · exact continuousOn_iff_continuous_domRestrict.mpr
        (other.continuous.congr fun z => (h_other z.val z.property).symm)
  let m : C(B.lower, P × unitInterval) := ⟨paste, hcont⟩
  refine ⟨ContinuousMap.fst.comp m, ContinuousMap.snd.comp m, fun z => h_other z.val z.property, ?_⟩
  intro x hi hj
  have hp := h_first ⟨x, hj⟩ hi
  exact ⟨congrArg Prod.fst hp, congrArg Prod.snd hp⟩

end Reads

section Consumer

variable {P : Type} [TopologicalSpace P] {U : Opens P} {S : ChunkSystem U}
  {i j : ℕ}
  {base : ∀ k, C((S.Z k).lower, P)}
  {start stop : ∀ k, C((S.Z k).lower, unitInterval)}

/-- The frozen consumer field has exactly the adapter's pairwise type. -/
theorem continuationAt (L : Itinerary S) (i j : ℕ) :
    PairContinuation (S.product i) (L.base i) (L.stop i) (L.base j) (L.start j) :=
  L.continuation i j

/-- The consumer sees exactly the normalized mark pair at the two face reads. -/
theorem continuation_iff_mark_agreement :
    PairContinuation (S.product i) (base i) (stop i) (base j) (start j) ↔
      ∀ (x : W U) (hi : x ∈ (S.Z i).upper) (hj : x ∈ (S.Z j).lower),
        S.mark base start stop i ⟨x, (S.Z i).upper_in hi⟩ =
          S.mark base start stop j ⟨x, (S.Z j).lower_in hj⟩ := by
  have he (x : W U) (hj : x ∈ (S.Z j).lower) :
      (S.product j).e ⟨x, (S.Z j).lower_in hj⟩ = (⟨x, hj⟩, 0) :=
    (S.product j).lower ⟨x, hj⟩
  have ht (x : W U) (hi : x ∈ (S.Z i).upper) :
      ((S.product i).e ⟨x, (S.Z i).upper_in hi⟩).2 = 1 :=
    ((S.product i).upper _).mp hi
  constructor
  · intro h x hi hj
    simp only [ChunkSystem.mark, he x hj, ht x hi, affineTime_zero, affineTime_one]
    exact (Prod.ext (h x hi hj).1 (h x hi hj).2).symm
  · intro h x hi hj
    have hm := h x hi hj
    simp only [ChunkSystem.mark, he x hj, ht x hi, affineTime_zero, affineTime_one] at hm
    exact ⟨congrArg Prod.fst hm.symm, congrArg Prod.snd hm.symm⟩

/-- On a continued line the itinerary's strict windows force the first leg and the last
leg. Its clock is strictly inside the unit interval at the seam. -/
theorem continuation_first_to_last
    (continuation : PairContinuation (S.product i) (base i) (stop i) (base j) (start j))
    (window : ∀ k y, start k y < stop k y)
    (two_legs : ∀ k y, start k y = 0 ∨ stop k y = 1)
    (x : W U) (hi : x ∈ (S.Z i).upper) (hj : x ∈ (S.Z j).lower) :
    let y := ((S.product i).e ⟨x, (S.Z i).upper_in hi⟩).1
    let z : (S.Z j).lower := ⟨x, hj⟩
    start i y = 0 ∧ stop j z = 1 ∧ 0 < stop i y ∧ start j z < 1 := by
  intro y z
  have hclock : start j z = stop i y := (continuation x hi hj).2
  have hpos : 0 < stop i y := lt_of_le_of_lt (start i y).property.1 (window i y)
  have hlt : start j z < 1 := lt_of_lt_of_le (window j z) (stop j z).property.2
  refine ⟨(two_legs i y).resolve_right ?_, (two_legs j z).resolve_left ?_, hpos, hlt⟩
  · rw [← hclock]
    exact ne_of_lt hlt
  · rw [hclock]
    exact ne_of_gt hpos

end Consumer

section Actual

variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] {U : Opens P}
  {R : OriginalRealization U} {E : Section10SkeletonR2.ImprovedEndsR2 R}
  {B : BlueprintR3 E} {T : RawMiddle B} {N : PassNormalization T}
  {C : PostPassConfiguration N} {X : PostPassTowers N C} {J : RequestFamily N C X}
  {H : ReturnedFamilyR3 J.toLegacy} {M : PrescribedMotionR3 H}
  {I : WhitneyActionR3 (N.toLegacy X) H M}

/-- The two original carriers use the very same successor transfer. -/
theorem first_exchange_formulas (C₀ : ExchangedChunk I 0) (C₁ : ExchangedChunk I 1) :
    C₀.triad.carrier = closure ((B.raw.z 0).carrier \ I.removed 0) ∪ I.removed 1 ∧
    C₁.triad.carrier = closure ((B.raw.z 1).carrier \ I.removed 1) ∪ I.removed 2 := by
  constructor
  · simpa only [exchangedCarrier, added_eq_removed_succ] using C₀.exchange
  · simpa only [exchangedCarrier, added_eq_removed_succ] using C₁.exchange

/-- At a transferred point, membership on the receiving side is automatic. Membership
on the donating side has the exact two alternatives of its own exchange formula. -/
theorem transferred_point_reads (C₀ : ExchangedChunk I 0) (C₁ : ExchangedChunk I 1)
    {x : W U} (hx : x ∈ I.removed 1) :
    x ∈ C₀.triad.carrier ∧
      (x ∈ C₁.triad.carrier ↔
        x ∈ closure ((B.raw.z 1).carrier \ I.removed 1) ∨ x ∈ I.removed 2) := by
  rw [(first_exchange_formulas C₀ C₁).1, (first_exchange_formulas C₀ C₁).2]
  exact ⟨Or.inr hx, Iff.rfl⟩

theorem firstExchangeIncidence_holds (I : WhitneyActionR3 (N.toLegacy X) H M) :
    FirstExchangeIncidenceTarget I := by
  intro C₀ C₁ owner
  obtain ⟨h₀, h₁⟩ := first_exchange_formulas C₀ C₁
  apply directed_overlap_of_owners
  intro x hx₀ hx₁ hs
  apply owner x (h₀ ▸ hx₀) (h₁ ▸ hx₁)
  intro hraw
  exact hs ⟨C₀.side_eq ▸ hraw.1, C₁.side_eq ▸ hraw.2⟩

theorem firstSeamAdapter_holds (I : WhitneyActionR3 (N.toLegacy X) H M) :
    FirstSeamAdapterTarget I := by
  intro Cc owner base stop D other paste
  refine ⟨?_, continuationPasting_holds (Cc.system.product 0) base stop D other paste⟩
  intro x hx
  change x ∈ (Cc.chunk 0).triad.carrier ∩ (Cc.chunk 1).triad.carrier at hx
  rw [firstExchangeIncidence_holds I (Cc.chunk 0) (Cc.chunk 1) owner] at hx
  exact hx.elim (fun h => Or.inl (Or.inl h)) Or.inr

/-- Forward consumer for an actual predecessor line whose endpoint has successor
carrier ownership off the common sides. The resulting lower read uses the same
point, and the first read recovers the given line. -/
theorem forwardFirst_of_successorCarrier
    (C₀ : ExchangedChunk I 0) (C₁ : ExchangedChunk I 1) (owner : FirstExchangeOwnership C₀ C₁)
    (p : TriadProduct C₀.triad) (base : C(C₀.triad.lower, P))
    (stop : C(C₀.triad.lower, unitInterval)) (baseLast : C(C₁.triad.lower, P))
    (startLast : C(C₁.triad.lower, unitInterval))
    (continuation : PairContinuation p base stop baseLast startLast)
    (y : C₀.triad.lower) :
    let x := (p.e.symm (y, 1)).val
    x ∈ C₁.triad.carrier → x ∉ C₀.triad.side ∩ C₁.triad.side →
      ∃ hj : x ∈ C₁.triad.lower, baseLast ⟨x, hj⟩ = base y ∧ startLast ⟨x, hj⟩ = stop y := by
  intro x hnext hside
  let q := p.e.symm (y, 1)
  have he : p.e q = (y, 1) := p.e.apply_symm_apply _
  have hu : x ∈ C₀.triad.upper := (p.upper q).mpr (congrArg Prod.snd he)
  have hx : x ∈ C₀.triad.carrier ∩ C₁.triad.carrier := ⟨q.property, hnext⟩
  rw [firstExchangeIncidence_holds I C₀ C₁ owner] at hx
  have hl := (hx.resolve_right hside).2
  have hread : (⟨x, C₀.triad.upper_in hu⟩ : C₀.triad.carrier) = q := Subtype.ext rfl
  have h := continuation x hu hl
  rw [hread, he] at h
  exact ⟨hl, h⟩

/-- The transferred sets in the initial-pair formula are the sets audited by H456.
The initial condition removes only the first subtraction. -/
theorem initial_carrier_eq (F : H456.LegacyH6.ActionR4 I) (C₀ : ExchangedChunk I 0) :
    C₀.triad.carrier =
      (B.raw.z 0).carrier ∪ ⋃ k, (I.Bmove 1).map 1 '' B.BhandleTrace 1 k := by
  rw [C₀.exchange]
  change closure ((B.raw.z 0).carrier \ F.removed 0) ∪ F.added 0 = _
  rw [F.removed_zero, F.added_eq_successor, sdiff_empty,
    (B.raw.z 0).compact.isClosed.closure_eq]

/-- On the common original side, the two preserved side clocks determine the two
face memberships. The oriented seam reads one on the left and zero on the right. -/
theorem first_seam_on_original_sides (C₀ : ExchangedChunk I 0) (C₁ : ExchangedChunk I 1)
    (x : W U) (h₀ : x ∈ (B.raw.z 0).side) (h₁ : x ∈ (B.raw.z 1).side) :
    (x ∈ C₀.triad.upper ∧ x ∈ C₁.triad.lower) ↔
      (sideCoordinate (B.raw.z 0) ⟨x, h₀⟩).2 = 1 ∧
      (sideCoordinate (B.raw.z 1) ⟨x, h₁⟩).2 = 0 := by
  let y₀ : C₀.triad.side := ⟨x, C₀.side_eq ▸ h₀⟩
  let y₁ : C₁.triad.side := ⟨x, C₁.side_eq ▸ h₁⟩
  have a₀ := congrArg Prod.snd (C₀.side_chart_eq y₀ h₀)
  have a₁ := congrArg Prod.snd (C₁.side_chart_eq y₁ h₁)
  change ((C₀.triad.side_chart y₀).2) = _ at a₀
  change ((C₁.triad.side_chart y₁).2) = _ at a₁
  change (y₀.val ∈ C₀.triad.upper ∧ y₁.val ∈ C₁.triad.lower) ↔ _
  rw [C₀.triad.side_upper, C₁.triad.side_lower, a₀, a₁]

theorem same_original_side_clock_excludes_first_seam
    (C₀ : ExchangedChunk I 0) (C₁ : ExchangedChunk I 1)
    (x : W U) (h₀ : x ∈ (B.raw.z 0).side) (h₁ : x ∈ (B.raw.z 1).side)
    (hclock : (sideCoordinate (B.raw.z 0) ⟨x, h₀⟩).2 =
      (sideCoordinate (B.raw.z 1) ⟨x, h₁⟩).2) :
    ¬ (x ∈ C₀.triad.upper ∧ x ∈ C₁.triad.lower) := by
  intro hx
  obtain ⟨a, b⟩ := (first_seam_on_original_sides C₀ C₁ x h₀ h₁).mp hx
  have impossible : (1 : unitInterval) = 0 := a.symm.trans (hclock.trans b)
  have hreal := congrArg Subtype.val impossible
  norm_num at hreal

end Actual
end Poincare4D.H7S
