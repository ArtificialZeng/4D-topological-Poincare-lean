import H2FRefutations
import H2FStatementsR2

/-! Suspect #2: `B3aTargetR2` + `B3bTargetR2` force `Disjoint (twoTrace j) (threeTrace k)`
and `Disjoint (range (ascendingTube j)) (range (descendingTube k))` whenever ANY third
critical point `r` has `S.f p < S.f r < S.f q`. -/
noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
open Set Metric Filter Topology TopologicalSpace
open scoped Manifold ContDiff ContinuousMap
namespace Poincare4D.H2F.HuntR3

open Section10Skeleton OriginalCountableMorseDecomposition ProperCobordism H2R5 H2F B2S
open CompactTriadInterface (Handle Foot)

variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ, Euclidean4) ∞ P] {U : Opens P}
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

private theorem handle_not_foot_dense (k : ℕ) :
    Dense ((Foot k)ᶜ : Set (Handle k)) := by
  rw [dense_iff_closure_eq]
  apply eq_univ_of_forall
  intro z
  rw [Metric.mem_closure_iff]
  intro ε hε
  by_cases hz : z ∈ Foot k
  · have hnorm : ‖(z.1 : EuclideanSpace ℝ (Fin k))‖ = 1 := hz
    set δ : ℝ := min (1 / 2) (ε / 2)
    have hδpos : 0 < δ := lt_min (by norm_num) (half_pos hε)
    have hδle1 : δ ≤ 1 / 2 := min_le_left _ _
    have hδltε : δ < ε := lt_of_le_of_lt (min_le_right _ _) (half_lt_self hε)
    let x' : EuclideanSpace ℝ (Fin k) := (1 - δ) • (z.1 : EuclideanSpace ℝ (Fin k))
    have hx'_norm : ‖x'‖ = 1 - δ := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by linarith), hnorm, mul_one]
    let z' : Handle k := (⟨x', by rw [mem_closedBall_zero_iff, hx'_norm]; linarith⟩, z.2)
    refine ⟨z', ?_, ?_⟩
    · intro hf
      have h1 : ‖(z'.1 : EuclideanSpace ℝ (Fin k))‖ = 1 := hf
      change ‖x'‖ = 1 at h1
      linarith
    · rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg]
      change dist (z.1 : EuclideanSpace ℝ (Fin k)) x' < ε
      rw [dist_eq_norm]
      have hsub : (z.1 : EuclideanSpace ℝ (Fin k)) - x' = δ • (z.1 : EuclideanSpace ℝ (Fin k)) := by
        dsimp [x']; rw [sub_smul, one_smul, sub_sub_cancel]
      rw [hsub, norm_smul, Real.norm_eq_abs, abs_of_pos hδpos, hnorm, mul_one]
      exact hδltε
  · exact ⟨z, hz, by simpa using hε⟩

/-- Any collared attached cut forces `S.f ≥ J.below` on the entire closed handle cell. -/
theorem collaredCut_cell_ge_below {Z : RelTriad U} {A : RoundedInput Z}
    {S : MorseState A.boundaryData} {p : Crit S}
    (J : NativeCutR2 S p) (C : CollaredAttachedCutR2 J)
    (q : Handle (Index S p)) : J.below ≤ S.f (J.cell q) := by
  have hcont : Continuous (fun z : Handle (Index S p) => S.f (J.cell z)) :=
    S.smooth.continuous.comp J.cell.continuous
  have hclosed : IsClosed {z : Handle (Index S p) | J.below ≤ S.f (J.cell z)} :=
    isClosed_Ici.preimage hcont
  have hsub : ((Foot (Index S p))ᶜ : Set (Handle (Index S p))) ⊆
      {z | J.below ≤ S.f (J.cell z)} := by
    intro z hz
    have hnotbefore : J.cell z ∉ J.before.carrier := by
      intro hb
      obtain ⟨a, ha⟩ := hb
      have heq : C.after.final (C.layer.cells (0, z)) = C.after.final (C.layer.inclusion a) := by
        rw [C.cell_eq, C.inclusion_eq, ha]
      have hlayer : C.layer.cells (0, z) = C.layer.inclusion a :=
        C.after.final_embedding.injective heq
      obtain ⟨f, hf⟩ := layer_cell_intersects_old_only_at_foot C.layer hlayer
      have hcell : C.layer.cells (0, z) = C.layer.cells (f.1, f.2.val) := by
        rw [C.layer.seam f, hf, hlayer]
      have hpair := C.layer.cells_embedding.injective hcell
      have hz_eq : z = f.2.val := congrArg Prod.snd hpair
      exact hz (hz_eq ▸ f.2.property)
    have hcarrier : J.cell z ∈ Z.carrier := by
      have hmem : J.cell z ∈ Z.carrier ∩ S.f ⁻¹' Iic J.above := by
        rw [J.carrier_eq]
        exact Or.inr (mem_range_self z)
      exact hmem.1
    by_contra hlt
    have hlt' : S.f (J.cell z) < J.below := not_le.mp hlt
    apply hnotbefore
    rw [J.before_eq]
    exact Or.inl ⟨hcarrier, le_of_lt hlt'⟩
  have hcl : closure ((Foot (Index S p))ᶜ : Set (Handle (Index S p))) ⊆
      {z | J.below ≤ S.f (J.cell z)} := closure_minimal hsub hclosed
  rw [(handle_not_foot_dense (Index S p)).closure_eq] at hcl
  exact hcl (mem_univ q)

/-- Every point of `range (M.cut p).cell` satisfies `S.f y ≤ (M.cut p).above`. -/
theorem nativeCut_cell_le_above {Z : RelTriad U} {A : RoundedInput Z}
    {S : MorseState A.boundaryData} {p : Crit S} (J : NativeCutR2 S p)
    {y : W U} (hy : y ∈ range J.cell) : S.f y ≤ J.above := by
  have hmem : y ∈ Z.carrier ∩ S.f ⁻¹' Iic J.above := by
    rw [J.carrier_eq]
    exact Or.inr hy
  exact hmem.2

/-- Strict value separation forced by `NativeCutR2.onlyCritical` whenever a third critical
point `r` lies strictly between `p` and `q`. -/
theorem cut_above_lt_below_of_between {Z : RelTriad U} {A : RoundedInput Z}
    {S : MorseState A.boundaryData} {p r q : Crit S}
    (Jp : NativeCutR2 S p) (Jq : NativeCutR2 S q)
    (hpr : S.f p < S.f r) (hrq : S.f r < S.f q) : Jp.above < Jq.below := by
  have hrp_ne : r.val ≠ p.val := fun h => ne_of_lt hpr (congrArg S.f h).symm
  have hrq_ne : r.val ≠ q.val := fun h => ne_of_lt hrq (congrArg S.f h)
  have h1 : Jp.above < S.f r := by
    by_contra hle
    exact hrp_ne (Jp.onlyCritical r.val r.property ⟨le_of_lt (Jp.levels.2.1.trans hpr), not_lt.mp hle⟩)
  have h2 : S.f r < Jq.below := by
    by_contra hle
    exact hrq_ne (Jq.onlyCritical r.val r.property ⟨not_lt.mp hle, le_of_lt (hrq.trans Jq.levels.2.2.1)⟩)
  exact h1.trans h2

/-- Main obstruction: `B3aTargetR2 M` and `B3bTargetR2 M` force the canonical 2-handle trace
of `p` and 3-handle trace of `q` to be DISJOINT whenever any third critical point `r` has
`S.f p < S.f r < S.f q`. -/
theorem b3a_b3b_forces_disjoint_traces {Z : RelTriad U} {A : RoundedInput Z}
    {S : MorseState A.boundaryData} {M : MorsePresentationR2 S}
    (ha : B3aTargetR2 M) (hb : B3bTargetR2 M)
    {p r q : Crit S} (hp : Index S p = 2) (hq : Index S q = 3)
    (hpr : S.f p < S.f r) (hrq : S.f r < S.f q) :
    ∃ (j : Fin M.core.canonical.triad.filtration.two)
      (k : Fin M.core.canonical.triad.filtration.three),
      M.core.canonical.final (M.core.canonical.twoCenter j) = p.val ∧
      M.core.canonical.final (M.core.canonical.threeCenter k) = q.val ∧
      Disjoint (M.core.canonical.twoTrace j) (M.core.canonical.threeTrace k) := by
  obtain ⟨j, hj_trace, hj_center⟩ := (hb.2.2 p).1 hp
  obtain ⟨k, hk_trace, hk_center⟩ := (hb.2.2 q).2 hq
  obtain ⟨Cq⟩ := ha q
  refine ⟨j, k, hj_center, hk_center, Set.disjoint_left.mpr ?_⟩
  intro y hy2 hy3
  rw [hj_trace] at hy2
  rw [hk_trace] at hy3
  obtain ⟨z, rfl⟩ := hy3
  have hle : S.f ((M.cut q).cell z) ≤ (M.cut p).above := nativeCut_cell_le_above (M.cut p) hy2
  have hge : (M.cut q).below ≤ S.f ((M.cut q).cell z) := collaredCut_cell_ge_below (M.cut q) Cq z
  have hsep : (M.cut p).above < (M.cut q).below :=
    cut_above_lt_below_of_between (M.cut p) (M.cut q) hpr hrq
  linarith

/-- Corollary on marked tubes: any touching belt/attaching spheres `(ascendingTube j, descendingTube k)`
with an intermediate critical point `S.f p < S.f r < S.f q` refutes `B3aTargetR2 M ∧ B3bTargetR2 M`. -/
theorem b3a_b3b_forces_disjoint_tubes {Z : RelTriad U} {A : RoundedInput Z}
    {S : MorseState A.boundaryData} {M : MorsePresentationR2 S}
    (ha : B3aTargetR2 M) (hb : B3bTargetR2 M)
    {p r q : Crit S} (hp : Index S p = 2) (hq : Index S q = 3)
    (hpr : S.f p < S.f r) (hrq : S.f r < S.f q) :
    ∃ (j : Fin M.core.canonical.triad.filtration.two)
      (k : Fin M.core.canonical.triad.filtration.three),
      M.core.canonical.final (M.core.canonical.twoCenter j) = p.val ∧
      M.core.canonical.final (M.core.canonical.threeCenter k) = q.val ∧
      Disjoint (range (M.core.canonical.ascendingTube j))
        (range (M.core.canonical.descendingTube k)) := by
  obtain ⟨j, k, hj_center, hk_center, hdisj⟩ :=
    b3a_b3b_forces_disjoint_traces ha hb hp hq hpr hrq
  refine ⟨j, k, hj_center, hk_center, Set.disjoint_left.mpr ?_⟩
  rintro y ⟨⟨s, a⟩, rfl⟩ ⟨⟨s', a'⟩, hy3⟩
  have h2 : M.core.canonical.ascendingTube j (s, a) ∈ M.core.canonical.twoTrace j := by
    refine ⟨(a, CompactTriadInterface.sphereDisk s), ?_⟩
    change M.core.canonical.middleMap (M.core.canonical.triad.filtration.twoLayer.cells _) =
      M.core.canonical.middleMap (M.core.canonical.triad.marks.ascending j (s, a)).val
    rw [M.core.canonical.triad.marks.belt_eq]
  have h3 : M.core.canonical.descendingTube k (s', a') ∈ M.core.canonical.threeTrace k := by
    refine ⟨(CompactTriadInterface.sphereFoot s' a').val, ?_⟩
    change M.core.canonical.final (M.core.canonical.triad.filtration.threeLayer.cells _) =
      M.core.canonical.middleMap (M.core.canonical.triad.marks.descending k (s', a')).val
    rw [M.core.canonical.triad.filtration.threeLayer.seam (k, CompactTriadInterface.sphereFoot s' a'),
      M.core.canonical.triad.marks.foot_eq]
    rfl
  exact Set.disjoint_left.mp hdisj h2 (hy3 ▸ h3)

end Poincare4D.H2F.HuntR3
