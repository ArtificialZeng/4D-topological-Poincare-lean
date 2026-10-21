import CompactBlockStageTarget

/-! Finite closed pasting upstream of CL-Q-CORE. The named missing geometric
input is ActualCompactBlockCharts; all cumulative-stage maps are constructed. -/
noncomputable section
set_option autoImplicit false
open Set Topology

namespace Poincare4D.CompactBlockStage
universe u v

theorem stageUnion_eq_iUnion {X : Type u} (B : ℕ → Set X) (n : ℕ) :
    stageUnion B n = ⋃ i : Fin (n+1), B i := by
  ext x
  constructor
  · rintro ⟨i, hi, hx⟩
    exact mem_iUnion.2 ⟨⟨i, Nat.lt_succ_of_le hi⟩, hx⟩
  · intro hx
    obtain ⟨i, hi⟩ := mem_iUnion.1 hx
    exact ⟨i, Nat.le_of_lt_succ i.isLt, hi⟩

theorem stageUnion_mono {X : Type u} (B : ℕ → Set X) {n m : ℕ} (hnm : n ≤ m) :
    stageUnion B n ⊆ stageUnion B m := by
  rintro x ⟨i, hi, hx⟩
  exact ⟨i, hi.trans hnm, hx⟩

theorem compact_stageUnion {X : Type u} [TopologicalSpace X]
    (B : ℕ → Set X) (hB : ∀ i, IsCompact (B i)) (n : ℕ) :
    IsCompact (stageUnion B n) := by
  rw [stageUnion_eq_iUnion]
  exact isCompact_iUnion fun i => hB i

/-- Interior coverage supplies genuine compact cofinality, in either ambient
space, rather than just pointwise membership in the countable union. -/
theorem cofinal_stageUnion {X : Type u} [TopologicalSpace X]
    (B : ℕ → Set X) (hcover : ∀ x, ∃ n, x ∈ interior (stageUnion B n))
    (S : Set X) (hS : IsCompact S) : ∃ n, S ⊆ interior (stageUnion B n) := by
  apply hS.elim_directed_cover (fun n => interior (stageUnion B n)) (fun _ => isOpen_interior)
  · intro x _
    obtain ⟨n, hn⟩ := hcover x
    exact mem_iUnion.2 ⟨n, hn⟩
  · intro n m
    exact ⟨max n m, interior_mono (stageUnion_mono B (le_max_left n m)),
      interior_mono (stageUnion_mono B (le_max_right n m))⟩

namespace CompactBlockCharts
variable {X : Type u} {Y : Type v} [TopologicalSpace X] [TopologicalSpace Y]
  (D : CompactBlockCharts X Y)

/-- The inverse block charts agree on overlaps; this is derived from the raw
forward overlap equality and the exact matching incidence condition. -/
def symm : CompactBlockCharts Y X where
  B := D.C
  C := D.B
  compactB := D.compactC
  compactC := D.compactB
  chart := fun i => (D.chart i).symm
  overlap := by
    intro i j y hi hj
    let x : D.B i := (D.chart i).symm ⟨y, hi⟩
    have hxj : (x : X) ∈ D.B j := (D.incidence i j x).1 (by simpa [x] using hj)
    have he : D.chart j ⟨x, hxj⟩ = ⟨y, hj⟩ := by
      apply Subtype.ext
      exact (D.overlap i j x x.2 hxj).symm.trans (by simp [x])
    have hx : (D.chart j).symm ⟨y, hj⟩ = ⟨x, hxj⟩ := by
      rw [← he, Homeomorph.symm_apply_apply]
    exact (congrArg Subtype.val hx).symm
  incidence := by
    intro i j y
    simpa using (D.incidence i j ((D.chart i).symm y)).symm
  coverB := D.coverC
  coverC := D.coverB

def blockIndex (n : ℕ) (x : stageUnion D.B n) : ℕ := x.2.choose

theorem blockIndex_le (n : ℕ) (x : stageUnion D.B n) : D.blockIndex n x ≤ n :=
  x.2.choose_spec.1

theorem mem_blockIndex (n : ℕ) (x : stageUnion D.B n) : (x : X) ∈ D.B (D.blockIndex n x) :=
  x.2.choose_spec.2

/-- Map a finite union by any block containing the point. -/
def stageMap (n : ℕ) (x : stageUnion D.B n) : stageUnion D.C n :=
  ⟨D.chart (D.blockIndex n x) ⟨x, D.mem_blockIndex n x⟩,
    D.blockIndex n x, D.blockIndex_le n x,
    (D.chart (D.blockIndex n x) ⟨x, D.mem_blockIndex n x⟩).2⟩

/-- In particular the map on a seam is independent of the chosen block. -/
theorem stageMap_eq (n : ℕ) (x : stageUnion D.B n) (i : ℕ) (hi : (x : X) ∈ D.B i) :
    (D.stageMap n x : Y) = (D.chart i ⟨x, hi⟩ : Y) :=
  D.overlap (D.blockIndex n x) i x (D.mem_blockIndex n x) hi

theorem stageMap_left_inv (n : ℕ) (x : stageUnion D.B n) :
    D.symm.stageMap n (D.stageMap n x) = x := by
  apply Subtype.ext
  let i := D.blockIndex n x
  have hxi : (x : X) ∈ D.B i := D.mem_blockIndex n x
  have hf := D.stageMap_eq n x i hxi
  have hy : (D.stageMap n x : Y) ∈ D.C i := by
    rw [hf]
    exact (D.chart i ⟨x, hxi⟩).2
  rw [D.symm.stageMap_eq n (D.stageMap n x) i hy]
  change ((D.chart i).symm ⟨(D.stageMap n x : Y), hy⟩ : X) = x
  have he : (⟨(D.stageMap n x : Y), hy⟩ : D.C i) = D.chart i ⟨x, hxi⟩ := Subtype.ext hf
  rw [he, Homeomorph.symm_apply_apply]

theorem stageMap_right_inv (n : ℕ) (y : stageUnion D.C n) :
    D.stageMap n (D.symm.stageMap n y) = y :=
  D.symm.stageMap_left_inv n y

/-- Finite closed pasting on the actual compact blocks. The inverse uses the
same argument on the inverse charts, not a pointwise stabilization assumption. -/
theorem continuous_stageMap [T2Space X] (n : ℕ) : Continuous (D.stageMap n) := by
  let pieces : Fin (n+1) → Set (stageUnion D.B n) := fun i => {x | (x : X) ∈ D.B i}
  have hcover : ⋃ i, pieces i = univ := by
    apply eq_univ_of_forall
    intro x
    obtain ⟨i, hi, hx⟩ := x.2
    exact mem_iUnion.2 ⟨⟨i, Nat.lt_succ_of_le hi⟩, hx⟩
  have hclosed : ∀ i, IsClosed (pieces i) := fun i =>
    (D.compactB i).isClosed.preimage continuous_subtype_val
  have hlocal : ∀ i, ContinuousOn (fun x => (D.stageMap n x : Y)) (pieces i) := by
    intro i
    rw [continuousOn_iff_continuous_domRestrict]
    let incl : pieces i → D.B i := fun x => ⟨x.1.1, x.2⟩
    have hc : Continuous incl :=
      (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
    have he : (pieces i).domRestrict (fun x => (D.stageMap n x : Y)) =
        fun x => (D.chart i (incl x) : Y) := by
      funext x
      exact D.stageMap_eq n x.1 i x.2
    rw [he]
    exact continuous_subtype_val.comp ((D.chart i).continuous.comp hc)
  exact ((locallyFinite_of_finite pieces).continuous hcover hclosed hlocal).subtype_mk _

/-- A newly constructed homeomorphism of the cumulative finite unions. -/
def stageHomeomorph [T2Space X] [T2Space Y] (n : ℕ) :
    stageUnion D.B n ≃ₜ stageUnion D.C n where
  toFun := D.stageMap n
  invFun := D.symm.stageMap n
  left_inv := D.stageMap_left_inv n
  right_inv := D.stageMap_right_inv n
  continuous_toFun := D.continuous_stageMap n
  continuous_invFun := D.symm.continuous_stageMap n

/-- The exact CL-Q-CORE input. No cumulative chart or compatibility field was
assumed: both are built from the original local block maps. -/
def exhaustion [T2Space X] [T2Space Y] :
    ProperExhaustionProduct.CompatibleExhaustionHomeomorphs X Y where
  K := stageUnion D.B
  L := stageUnion D.C
  e := D.stageHomeomorph
  K_mono := fun n => stageUnion_mono D.B (Nat.le_succ n)
  K_cover := D.coverB
  L_cover := D.coverC
  compat := by
    intro n x hx
    obtain ⟨i, hi, hxi⟩ := hx
    exact (D.stageMap_eq (n+1) ⟨x, ⟨i, hi.trans (Nat.le_succ n), hxi⟩⟩ i hxi).trans
      (D.stageMap_eq n ⟨x, ⟨i, hi, hxi⟩⟩ i hxi).symm

theorem realizes_exhaustion [T2Space X] [T2Space Y] : Realizes D D.exhaustion := by
  refine ⟨rfl, rfl, ?_⟩
  intro n i hi x hx
  exact D.stageMap_eq n ⟨x, hx⟩ i x.2

theorem compact_K [T2Space X] [T2Space Y] (n : ℕ) : IsCompact (D.exhaustion.K n) :=
  compact_stageUnion D.B D.compactB n

theorem compact_L [T2Space X] [T2Space Y] (n : ℕ) : IsCompact (D.exhaustion.L n) :=
  compact_stageUnion D.C D.compactC n

theorem cofinal_K [T2Space X] [T2Space Y] (S : Set X) (hS : IsCompact S) :
    ∃ n, S ⊆ interior (D.exhaustion.K n) :=
  cofinal_stageUnion D.B D.coverB S hS

theorem cofinal_L [T2Space X] [T2Space Y] (S : Set Y) (hS : IsCompact S) :
    ∃ n, S ⊆ interior (D.exhaustion.L n) :=
  cofinal_stageUnion D.C D.coverC S hS

/-- All prescribed marked traces pass to every stage, including seams. -/
theorem stage_marked [T2Space X] [T2Space Y] (A : Set X) (mark : X → Y)
    (hmark : ∀ i (x : D.B i), (x : X) ∈ A → (D.chart i x : Y) = mark x)
    (n : ℕ) (x : D.exhaustion.K n) (hx : (x : X) ∈ A) :
    (D.exhaustion.e n x : Y) = mark x := by
  obtain ⟨i, hi, hxi⟩ := x.2
  exact (D.stageMap_eq n x i hxi).trans (hmark i ⟨x, hxi⟩ hx)

end CompactBlockCharts

/-- Q1 on the literal actual capped cylinder, with the frozen raw quantifiers. -/
theorem compactBlockStageTarget_holds : compactBlockStageTarget.{u} := by
  intro M _ _ p U D
  exact ⟨D.exhaustion, D.realizes_exhaustion⟩

/-- Conditional endpoint Core. The explicit residual is the named geometric
Prop ActualCompactBlockCharts p U, not an asserted cancellation theorem. -/
theorem sameWBareProductCore {M : Type u} [TopologicalSpace M] [T2Space M]
    (p : M) (U : TopologicalSpace.Opens ({p}ᶜ : Set M))
    (H : ActualCompactBlockCharts p U) :
    Nonempty (ProperCobordism.CappedCylinder (U : Set ({p}ᶜ : Set M)) ≃ₜ
      ({p}ᶜ : Set M) × unitInterval) := by
  obtain ⟨D⟩ := H
  exact ProperExhaustionProduct.sameWBareProductOfExhaustionTarget_holds p U D.exhaustion

end Poincare4D.CompactBlockStage

#print axioms Poincare4D.CompactBlockStage.compactBlockStageTarget_holds
#print axioms Poincare4D.CompactBlockStage.sameWBareProductCore
