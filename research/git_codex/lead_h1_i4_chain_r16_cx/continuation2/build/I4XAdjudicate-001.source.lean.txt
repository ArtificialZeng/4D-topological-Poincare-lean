import I4XClopenRead

noncomputable section
set_option autoImplicit false
open Set Function Topology TopologicalSpace
open scoped Manifold ContDiff
namespace Poincare4D.H1.Handle.I4X
open Section10Skeleton OriginalCountableMorseDecomposition ProperCobordism
open DifferentialGeometry.Topology NativeComparisonTransport

variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] {U : Opens P}

def HasClopenObstruction (R : OriginalRealization U) (n : ℕ) (X : Set (W U)) : Prop :=
  ∃ (C : Set (W U)) (hX : IsClosed X) (hsub : C ⊆ frontier X)
    (hcl : IsClopen {x : frontier X | x.val ∈ C}) (hint : C ⊆ interiorStratum U),
    ∃ a : integralRelativeHomology 2 (minusBoundary n X),
      I4C.clopenObstructionMap (I4C.clopen_in_minusBoundary R hX hsub hcl hint) a ≠ 0

/-- Exact admissible witness with the depth parameter supplied by the target. -/
def AdmissibleObstructedTail (R : OriginalRealization U) (d : ℕ) : Prop :=
  ∃ (m n h : ℕ) (X : Set (W U)) (_ : NeatFrontier U X),
    TailInput R d m n h X ∧ HasClopenObstruction R n X

theorem no_disk_generation_of_clopen_obstruction (R : OriginalRealization U)
    {n : ℕ} {X : Set (W U)} (h : HasClopenObstruction R n X) :
    Submodule.span ℤ (diskClasses n X) ≠ ⊤ := by
  obtain ⟨C, hX, hsub, hcl, hint, a, ha⟩ := h
  let hc := I4C.clopen_in_minusBoundary R (n := n) hX hsub hcl hint
  intro htop
  have hs := diskSpan_le_obstruction_ker n X hc
  rw [htop] at hs
  exact ha (LinearMap.mem_ker.mp (hs (Submodule.mem_top (x := a))))

theorem no_finiteDiskSpan_of_clopen_obstruction (R : OriginalRealization U)
    {n : ℕ} {X : Set (W U)} (h : HasClopenObstruction R n X) : ¬ FiniteDiskSpan n X := by
  rintro ⟨T, hT, ht⟩
  apply no_disk_generation_of_clopen_obstruction R h
  apply top_unique
  rw [← ht]
  exact Submodule.span_mono hT

theorem not_diskGenerationLeaf_of_admissible_obstruction (R : OriginalRealization U)
    {d : ℕ} (h : AdmissibleObstructedTail R d) : ¬ DiskGenerationLeaf R := by
  rintro hdisks
  obtain ⟨m, n, k, X, N, ht, hc⟩ := h
  exact no_disk_generation_of_clopen_obstruction R hc (hdisks d m n k X N ht)

/-- A single admissible witness, at any depth, contradicts this first-run leaf. -/
theorem not_connectingDiskImageLeaf_of_admissible_obstruction (R : OriginalRealization U)
    {d : ℕ} (h : AdmissibleObstructedTail R d) : ¬ ConnectingDiskImageLeaf R := by
  rintro hgen
  obtain ⟨m, n, k, X, N, ht, C, hclosed, hsub, hcl, hint, a, ha⟩ := h
  let hc := I4C.clopen_in_minusBoundary R (n := n) hclosed hsub hcl hint
  let A := minusBoundary n X
  let δ := integralRelativeConnecting 1 A
  have hker : integralSingularHomologyMap 1 (singularSubspaceInclusion A) (δ a) = 0 :=
    (integralRelative_exact_subspace 1 A (δ a)).mpr ⟨a, rfl⟩
  obtain ⟨z, hz, hzδ⟩ := hgen d m n k X N ht (δ a) hker
  have hz0 : I4C.clopenObstructionMap hc z = 0 :=
    LinearMap.mem_ker.mp (diskSpan_le_obstruction_ker n X hc hz)
  have hread : I4C.clopenObstructionMap hc a = I4C.clopenObstructionMap hc z := by
    change (integralSingularHomologyMap 1
      ((singularSubspaceInclusion A).comp (singularSubspaceInclusion _)))
        (I4C.clopenProjection1 hc (δ a)) =
      (integralSingularHomologyMap 1
      ((singularSubspaceInclusion A).comp (singularSubspaceInclusion _)))
        (I4C.clopenProjection1 hc (δ z))
    rw [show δ z = δ a from hzδ]
  exact ha (hread.trans hz0)

def I4GeometryAtDepth (R : OriginalRealization U) (d : ℕ) : Prop :=
  ∀ (m n h : ℕ) (X : Set (W U)) (N : NeatFrontier U X), TailInput R d m n h X →
    ∃ b, h ≤ b ∧ seqProg (stepW i4Allowed) (band R m b) X N (fun Y _ => InvUpTo 4 n Y)

theorem i4GeometryWR21_iff_exists_depth (R : OriginalRealization U) :
    i4GeometryWR21 R ↔ ∃ d, I4GeometryAtDepth R d := by
  constructor
  · rintro ⟨d, hd⟩
    exact ⟨d, fun m n h X N ht =>
      hd m n ht.positive X N ht.closed ht.invariants ht.meets ht.above h ht.deep⟩
  · rintro ⟨d, hd⟩
    exact ⟨d, fun m n hn X N hX hI hC hlo h hhi =>
      hd m n h X N ⟨hn, hX, hI, hC, hlo, hhi⟩⟩

theorem not_i4GeometryAtDepth_of_admissible_obstruction (R : OriginalRealization U)
    {d : ℕ} (hbad : AdmissibleObstructedTail R d) : ¬ I4GeometryAtDepth R d := by
  intro hgood
  obtain ⟨m, n, h, X, N, ht, C, hX, hsub, hcl, hint, a, ha⟩ := hbad
  obtain ⟨b, hhb, hprog⟩ := hgood m n h X N ht
  have hdeep : originalTail R b ⊆ X := fun _ hx =>
    ht.deep (((level_strictMono R).monotone hhb).trans hx)
  exact I4C.not_seqProg_i4Allowed_of_clopen_obstruction R ht.positive N hdeep
    hsub hcl hint ⟨a, ha⟩ hprog

/-- Uniformity matters: a different witness is allowed at each proposed depth. -/
theorem not_i4GeometryWR21_of_obstructed_at_all_depths (R : OriginalRealization U)
    (h : ∀ d, AdmissibleObstructedTail R d) : ¬ i4GeometryWR21 R := by
  intro hg
  obtain ⟨d, hd⟩ := (i4GeometryWR21_iff_exists_depth R).mp hg
  exact not_i4GeometryAtDepth_of_admissible_obstruction R (h d) hd

end Poincare4D.H1.Handle.I4X
