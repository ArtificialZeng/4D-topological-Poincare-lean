import ActualTwoFootGluing
import Mathlib.Topology.CompactOpen
import Mathlib.Topology.Homeomorph.Lemmas

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000
open Set Function Topology TopologicalSpace
open scoped Manifold ContDiff unitInterval

namespace Poincare4D.ActualHalfhandleAdjunction
open ProperCobordism OriginalCountableMorseDecomposition ActualCompactEndCollar
  ManifoldArcRealization RegularEmbeddedArcTube ActualOriginalNeatTube
  CollaredNeatTubeProducer SourceSafeRetainedHalfspaceChart RetainedClosedComponents
  ActualWholeCalibratedHalfhandle ActualSmoothRetainedHalfhandle
  ActualClosedTailCompactRegion ActualWholeHalfhandleTailAdjunction
  ActualWholeHalfhandleSeparation ActualWholeHalfhandleNativeExtension
  ActualFiniteSmoothRetainedHalfhandles

variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P]
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace
variable {U : Opens P} {R : OriginalRealization U}

variable {Ib Jt : Type} [Fintype Ib] [Fintype Jt]
variable {m : ℕ}
variable {Db : Ib → Set P} {pb qb : Ib → P}
variable {Tb : ∀ i, RegularArcTube (Db i) (pb i) (qb i)}
variable {Cb : ∀ i, CollaredNeatTube (Tb i) R.bottom_function (R.inputs.level m)
  {x | bottom (U:Set P) x ∈ retainedSet R m}}
variable {Hb : ∀ i, RetainedHalfspaceChart (Cb i) R.function (bottom (U:Set P))}
variable {Dt : Jt → Set U} {pt qt : Jt → U}
variable {Tt : ∀ j, RegularArcTube (Dt j) (pt j) (qt j)}
variable {Ct : ∀ j, CollaredNeatTube (Tt j) R.top_function (R.inputs.level m)
  {x | top (U:Set P) x ∈ retainedSet R m}}
variable {Ht : ∀ j, RetainedHalfspaceChart (Ct j) R.function (top (U:Set P))}

variable (F : FiniteSmoothRetainedFamily R m Tb Cb Hb Tt Ct Ht)


/-- The literal original enlarged subset, parameterized by the actual F. -/
abbrev Enlarged : Type :=
  ↑(Aplus R m (fun i => (F.Sb i).calibrated) (fun j => (F.St j).calibrated))


/-! ## The actual glued relative homotopy

The construction below is on the literal total space of the geometric gluing:
the old tail is fixed pointwise and each whole branch is moved by its own
arbitrary actual branch homotopy.  The sole hypothesis on a branch homotopy is
that it fixes the two geometric feet at every time. -/

/-- The exact input interface of the relative gluing: one arbitrary actual
continuous homotopy of every whole half-handle domain, with the sole law that
both geometric feet are fixed at every time.  No inverse, quotient
factorization, kernel certificate or final continuous homotopy is supplied. -/
structure ActualBranchHomotopies
    (F : FiniteSmoothRetainedFamily R m Tb Cb Hb Tt Ct Ht) where
  H : ∀ s : Sum Ib Jt,
    C(I × WholeHalfHandleDomain (handleRadius F s),
      WholeHalfHandleDomain (handleRadius F s))
  foot_fixing : ∀ (s : Sum Ib Jt) (u : I)
    (z : WholeHalfHandleDomain (handleRadius F s)),
    ((z.1.1 : ℝ) = 0 ∨ (z.1.1 : ℝ) = 1) → H s (u, z) = z

/-- The actual old-tail point, as the corresponding literal point of the
enlarged tail. -/
def gluedOldPoint (a : Aold R m) : Enlarged F :=
  ⟨a.val, Aold_subset_Aplus R m (fun i => (F.Sb i).calibrated)
    (fun j => (F.St j).calibrated) a.2⟩

/-- Every actual whole branch value lies in the literal enlarged tail. -/
theorem gluedBranchPoint_mem (s : Sum Ib Jt)
    (z : WholeHalfHandleDomain (handleRadius F s)) :
    totalHandleMap F ⟨s, z⟩ ∈ Aplus R m (fun i => (F.Sb i).calibrated)
      (fun j => (F.St j).calibrated) := by
  cases s with
  | inl i =>
      exact bottom_range_subset_Aplus R m (fun i => (F.Sb i).calibrated)
        (fun j => (F.St j).calibrated) i ⟨z, rfl⟩
  | inr j =>
      exact top_range_subset_Aplus R m (fun i => (F.Sb i).calibrated)
        (fun j => (F.St j).calibrated) j ⟨z, rfl⟩

/-- The actual whole branch point in the literal enlarged tail. -/
def gluedBranchPoint (s : Sum Ib Jt)
    (z : WholeHalfHandleDomain (handleRadius F s)) : Enlarged F :=
  ⟨totalHandleMap F ⟨s, z⟩, gluedBranchPoint_mem F s z⟩

/-- The raw jointly defined map on the actual total space: the old tail is
fixed and every whole branch is moved by the actual branch homotopy. -/
def gluedOnSum (H : ActualBranchHomotopies F) :
    I × TotalSpace F → Enlarged F
  | (_, Sum.inl a) => gluedOldPoint F a
  | (u, Sum.inr ⟨s, z⟩) => gluedBranchPoint F s ((H.H s) (u, z))

/-! ### Joint continuity of the raw map

This is proved on the whole product, not merely at each fixed time.  The
product of the actual sum decomposition is distributed into the corresponding
sum of products, and both summands are proved continuous jointly. -/

/-- The old-tail summand is jointly continuous. -/
theorem continuous_gluedOld :
    Continuous (fun p : I × Aold R m => gluedOldPoint F p.2) := by
  apply Continuous.subtype_mk
  exact continuous_subtype_val.comp continuous_snd

/-- One actual whole branch is jointly continuous in time and its whole
half-handle parameter. -/
theorem continuous_gluedBranch (H : ActualBranchHomotopies F) (s : Sum Ib Jt) :
    Continuous (fun p : I × WholeHalfHandleDomain (handleRadius F s) =>
      gluedBranchPoint F s ((H.H s) p)) := by
  apply Continuous.subtype_mk
  exact (handleClosedEmbedding F s).continuous.comp (H.H s).continuous

/-- The sum of the two continuous summands on the distributed domain. -/
theorem continuous_gluedOnSum_elim (H : ActualBranchHomotopies F) :
    Continuous (Sum.elim
      (fun p : I × Aold R m => gluedOldPoint F p.2)
      (fun p : Σ s : Sum Ib Jt,
          WholeHalfHandleDomain (handleRadius F s) × I =>
        gluedBranchPoint F p.1 ((H.H p.1) (p.2.2, p.2.1)))) := by
  apply Continuous.sumElim
  · exact continuous_gluedOld F
  · apply continuous_sigma
    intro s
    exact (continuous_gluedBranch F H s).comp continuous_swap

/-- The actual product-to-sum distribution used to prove joint continuity. -/
def gluedDistribution :
    I × (Aold R m ⊕ (Σ s : Sum Ib Jt, WholeHalfHandleDomain (handleRadius F s))) ≃ₜ
      (I × Aold R m) ⊕ (Σ s : Sum Ib Jt,
        WholeHalfHandleDomain (handleRadius F s) × I) :=
  (Homeomorph.prodSumDistrib).trans
    (Homeomorph.sumCongr (Homeomorph.refl _)
      ((Homeomorph.prodComm I (Σ s : Sum Ib Jt,
          WholeHalfHandleDomain (handleRadius F s))).trans
        Homeomorph.sigmaProdDistrib))

@[simp] theorem gluedDistribution_inl (u : I) (a : Aold R m) :
    gluedDistribution F (u, Sum.inl a) = Sum.inl (u, a) := by
  rfl

@[simp] theorem gluedDistribution_inr (u : I)
    (p : Σ s : Sum Ib Jt, WholeHalfHandleDomain (handleRadius F s)) :
    gluedDistribution F (u, Sum.inr p) = Sum.inr ⟨p.1, (p.2, u)⟩ := by
  rcases p with ⟨s, z⟩
  rfl

/-- The raw map on the actual total space is continuous JOINTLY. -/
theorem continuous_gluedOnSum (H : ActualBranchHomotopies F) :
    Continuous (gluedOnSum F H) := by
  have h := (continuous_gluedOnSum_elim F H).comp (gluedDistribution F).continuous
  refine h.congr ?_
  rintro ⟨u, x⟩
  cases x with
  | inl a => rfl
  | inr p =>
      rcases p with ⟨s, z⟩
      rfl
/-! ### Descent through the actual geometric gluing

The single input law used below is geometric: at every time the moved whole
branch agrees with the fixed old tail on the two feet.  That is precisely the
relation whose equivalence closure is the actual `glueSetoid` of DS144. -/

/-- A single actual geometric gluing step is preserved at every time. -/
theorem glueRel_gluedOnSum (H : ActualBranchHomotopies F) (u : I)
    {x y : TotalSpace F} (h : glueRel F x y) :
    gluedOnSum F H (u, x) = gluedOnSum F H (u, y) := by
  rcases h with ⟨a, s, z, hfoot, ha, hx, hy⟩
  subst hx
  subst hy
  apply Subtype.ext
  show a.val = totalHandleMap F ⟨s, (H.H s) (u, z)⟩
  rw [H.foot_fixing s u z hfoot]
  exact ha

/-- The raw map descends through the equivalence closure of the geometric
relation, at every fixed time. -/
theorem gluedOnSum_respects (H : ActualBranchHomotopies F) (u : I)
    {x y : TotalSpace F} (h : Relation.EqvGen (glueRel F) x y) :
    gluedOnSum F H (u, x) = gluedOnSum F H (u, y) := by
  induction h with
  | rel x y hxy => exact glueRel_gluedOnSum F H u hxy
  | refl x => rfl
  | symm x y _ ih => exact ih.symm
  | trans x y z _ _ ihxy ihyz => exact ihxy.trans ihyz

/-- The actual time-`u` map on the genuine geometric quotient. -/
def gluedQuotient (H : ActualBranchHomotopies F) (u : I) :
    Quotient (glueSetoid F) → Enlarged F :=
  Quotient.lift (fun x => gluedOnSum F H (u, x))
    (fun x y h => gluedOnSum_respects F H u h)

/-- The same descended map as a jointly defined map on time times quotient. -/
def gluedQuotientMap (H : ActualBranchHomotopies F) :
    I × Quotient (glueSetoid F) → Enlarged F :=
  fun p => gluedQuotient F H p.1 p.2

/-- JOINT continuity of the descended map, via the tested quotient-map lifting
lemma `continuous_lift_prod_right` (the time interval is locally compact). -/
theorem continuous_gluedQuotientMap (H : ActualBranchHomotopies F) :
    Continuous (gluedQuotientMap F H) := by
  apply Topology.IsQuotientMap.continuous_lift_prod_right
    (f := @Quotient.mk' (TotalSpace F) (glueSetoid F))
    (g := gluedQuotientMap F H)
  · exact isQuotientMap_quotient_mk' (s := glueSetoid F)
  · exact continuous_gluedOnSum F H

/-- The actual map on the literal enlarged tail, obtained by composing the
descended quotient map with the actual DS144 gluing homeomorphism. -/
def gluedMapFun (H : ActualBranchHomotopies F) :
    I × Enlarged F → Enlarged F :=
  fun p => gluedQuotientMap F H (p.1, (glueHomeomorph F).symm p.2)

/-- Joint continuity after composing the actual geometric homeomorphism. -/
theorem continuous_gluedMapFun (H : ActualBranchHomotopies F) :
    Continuous (gluedMapFun F H) := by
  exact (continuous_gluedQuotientMap F H).comp
    (continuous_fst.prodMk
      ((glueHomeomorph F).symm.continuous.comp continuous_snd))

/-- The actual relative homotopy `A : C(I × Enlarged F, Enlarged F)` on the
literal actual enlarged tail. -/
def gluedMap (H : ActualBranchHomotopies F) :
    C(I × Enlarged F, Enlarged F) :=
  ⟨gluedMapFun F H, continuous_gluedMapFun F H⟩

/-- At every time the actual map fixes every literal old-tail point exactly. -/
theorem gluedMap_old (H : ActualBranchHomotopies F) (u : I) (a : Aold R m) :
    gluedMap F H
        (u, (glueHomeomorph F) (Quotient.mk (glueSetoid F) (Sum.inl a))) =
      gluedOldPoint F a := by
  change gluedMapFun F H
      (u, (glueHomeomorph F) (Quotient.mk (glueSetoid F) (Sum.inl a))) =
    gluedOldPoint F a
  unfold gluedMapFun gluedQuotientMap gluedQuotient
  rw [Homeomorph.symm_apply_apply]
  rfl

/-- The literal ambient value at every old-tail point is exactly the old value. -/
@[simp] theorem gluedMap_old_val (H : ActualBranchHomotopies F) (u : I)
    (a : Aold R m) :
    (gluedMap F H
        (u, (glueHomeomorph F) (Quotient.mk (glueSetoid F) (Sum.inl a)))).val =
      a.val := by
  rw [gluedMap_old]
  rfl

/-- At every time and every whole branch point the actual map is exactly the
actual whole branch value built from the input branch homotopy. -/
theorem gluedMap_branch (H : ActualBranchHomotopies F) (u : I) (s : Sum Ib Jt)
    (z : WholeHalfHandleDomain (handleRadius F s)) :
    gluedMap F H
        (u, (glueHomeomorph F) (Quotient.mk (glueSetoid F) (Sum.inr ⟨s, z⟩))) =
      gluedBranchPoint F s ((H.H s) (u, z)) := by
  change gluedMapFun F H
      (u, (glueHomeomorph F) (Quotient.mk (glueSetoid F) (Sum.inr ⟨s, z⟩))) =
    gluedBranchPoint F s ((H.H s) (u, z))
  unfold gluedMapFun gluedQuotientMap gluedQuotient
  rw [Homeomorph.symm_apply_apply]
  rfl

/-- The literal ambient value at every whole branch point is exactly
`totalHandleMap F ⟨s, H_s(u,z)⟩`, not merely some abstract map. -/
@[simp] theorem gluedMap_branch_val (H : ActualBranchHomotopies F) (u : I)
    (s : Sum Ib Jt) (z : WholeHalfHandleDomain (handleRadius F s)) :
    (gluedMap F H
        (u, (glueHomeomorph F) (Quotient.mk (glueSetoid F) (Sum.inr ⟨s, z⟩)))).val =
      totalHandleMap F ⟨s, (H.H s) (u, z)⟩ := by
  rw [gluedMap_branch]
  rfl

/-- If every actual branch homotopy is the identity at time zero, then the
actual relative homotopy starts at the identity of the literal enlarged tail. -/
theorem gluedMap_start (H : ActualBranchHomotopies F)
    (h0 : ∀ (s : Sum Ib Jt) (z : WholeHalfHandleDomain (handleRadius F s)),
      H.H s ((0 : I), z) = z) (y : Enlarged F) :
    gluedMap F H ((0 : I), y) = y := by
  obtain ⟨q, rfl⟩ := (glueHomeomorph F).surjective y
  refine Quotient.inductionOn q ?_
  intro x
  cases x with
  | inl a =>
      rw [gluedMap_old F H (0 : I) a]
      apply Subtype.ext
      rfl
  | inr p =>
      rcases p with ⟨s, z⟩
      rw [gluedMap_branch F H (0 : I) s z, h0 s z]
      apply Subtype.ext
      rfl

end Poincare4D.ActualHalfhandleAdjunction
