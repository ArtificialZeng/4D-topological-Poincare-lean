import H3XC3State

/-! T2 — H3c part 2: PROVED initial-state bookkeeping (`initialPassState_of_leaves`),
inductive word execution (`PassState.applyOps`), and full H3c reduction
`canonicalPassR5_of_c3_leaves` (C1 + C2 + C3 + C4 ⇒ `CanonicalPassR5 M`). -/
noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
open Set Function Topology TopologicalSpace
open scoped Manifold ContDiff ContinuousMap BigOperators

namespace Poincare4D.H3X.Passes
open Poincare4D.H2R5 (BlueprintCore BlueprintR21)
open Poincare4D.H3 Poincare4D.H3X.R5 Poincare4D.H3X.C2
open Section10Skeleton H2R5Port H2R5PortBridge OriginalCountableMorseDecomposition
open FiniteBranchingPlumbingTower Consumers

variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ, Euclidean4) ∞ P] {U : Opens P}
  {R : OriginalRealization U} {O : H1.H1Output R}

private theorem ascending_injective {B : BlueprintR21 O} {F : FlowExportR3 B}
    (M : CanonicalMiddleR5 B F) (i : ℕ) (a : AIndex M.T i) :
    Injective ((M.T.Xsystem i).ascending a) := by
  rcases a with j | (c | c)
  · intro x y h
    exact ((B.raw.Xhandles i).ascending_emb j).injective
      (Subtype.ext (congrArg (fun z : M.T.M1 i => z.val) h))
  · intro x y h; exact Subtype.ext ((M.a.xsys i).pushPlus_embedding.injective h)
  · intro x y h; exact Subtype.ext ((M.a.xsys i).pushMinus_embedding.injective h)

private theorem descending_injective {B : BlueprintR21 O} {F : FlowExportR3 B}
    (M : CanonicalMiddleR5 B F) (i : ℕ) (k : Fin (B.core.raw.Xhandles i).three) :
    Injective ((M.T.Xsystem i).descending k) := fun _ _ h =>
  ((B.raw.Xhandles i).descending_emb k).injective
    (Subtype.ext (congrArg (fun z : M.T.M1 i => z.val) h))

/-- PROVED bookkeeping: construct the initial `PassState M i` (`basis = id`) from `B.Xexport i`,
`M.a.xsys i`, `M.prov`, `M.origD_off_*_collar`, `InitialTransverseLiftLeaf`, and `InitialJointNegligibleLeaf`. -/
def initialPassState_of_leaves {B : BlueprintR21 O} {F : FlowExportR3 B}
    (M : CanonicalMiddleR5 B F) (i : ℕ)
    (hLift : InitialTransverseLiftLeaf M i) (hNeg : InitialJointNegligibleLeaf M i) :
    PassState M i := by
  classical
  let ι := inc (M.T.M1 i) (M.T.M2 i) (M.T.M1inM2 i)
  let desc : Fin (B.core.raw.Xhandles i).three → C(Sphere2, M.T.M2 i) :=
    fun k => ι.comp ((M.T.Xsystem i).descending k)
  let q := M.T.unverifiedCoefficients i
  have hhitM1 : ∀ (k : Fin (B.core.raw.Xhandles i).three) (a : AIndex M.T i)
      (p : HitOf M i desc k a),
      (M.T.Xsystem i).descending k p.val.1 = (M.T.Xsystem i).ascending a p.val.2 :=
    fun _ _ p => Subtype.ext (congrArg (fun z : M.T.M2 i => z.val) p.property)
  have hmem : ∀ (k : Fin (B.core.raw.Xhandles i).three) (a : AIndex M.T i)
      (p : HitOf M i desc k a), (M.T.Xsystem i).descending k p.val.1 ∈ q.hits k a := by
    intro k a p
    have hset : (M.T.Xsystem i).descending k p.val.1 ∈ (↑(q.hits k a) : Set (M.T.M1 i)) := by
      rw [q.exact_hits]; exact ⟨⟨p.val.1, rfl⟩, ⟨p.val.2, (hhitM1 k a p).symm⟩⟩
    exact hset
  let toHit (k : Fin (B.core.raw.Xhandles i).three) (a : AIndex M.T i) :
      HitOf M i desc k a ≃ { x : M.T.M1 i // x ∈ q.hits k a } :=
    Equiv.ofBijective (fun p => ⟨(M.T.Xsystem i).descending k p.val.1, hmem k a p⟩)
      ⟨fun p₁ p₂ h => by
        have hx : p₁.val.1 = p₂.val.1 := descending_injective M i k (congrArg Subtype.val h)
        have h2 : (M.T.Xsystem i).ascending a p₁.val.2 = (M.T.Xsystem i).ascending a p₂.val.2 := by
          rw [← hhitM1 k a p₁, ← hhitM1 k a p₂, hx]
        exact Subtype.ext (Prod.ext hx (ascending_injective M i a h2)),
      fun ⟨x, hx⟩ => by
        have hx' : x ∈ (↑(q.hits k a) : Set (M.T.M1 i)) := hx
        rw [q.exact_hits] at hx'
        obtain ⟨⟨s, hs⟩, ⟨y, hy⟩⟩ := hx'
        exact ⟨⟨(s, y), Subtype.ext (congrArg (fun z : M.T.M1 i => z.val) (hs.trans hy.symm))⟩,
          Subtype.ext hs⟩⟩
  refine
    { basis := LinearEquiv.refl ℤ _, passed := B.raw.Xhandles i, passedExport := B.Xexport i
      three_eq := rfl, two_eq := rfl, middle_eq := rfl, ascending_eq := fun _ _ => rfl
      descending := desc
      embedded := fun k => (desc k).continuous.isClosedEmbedding fun _ _ h =>
        descending_injective M i k (Subtype.ext (congrArg (fun z : M.T.M2 i => z.val) h))
      descending_eq := fun _ _ => rfl, boundary_eq := fun _ _ => rfl
      passedD := (M.a.xsys i).orient.D, passedD_regular := (M.a.xsys i).orient.D_regular
      finite := fun k a => Fintype.ofEquiv _ (toHit k a).symm
      sign := fun k a p => q.sign k a ((M.T.Xsystem i).descending k p.val.1)
      sign_unit := fun k a p => q.sign_unit k a _ (hmem k a p)
      on_main := fun k a p => by
        obtain ⟨y, hy, heq⟩ := q.on_main k a _ (hmem k a p)
        rw [ascending_injective M i a ((hhitM1 k a p).symm.trans heq.symm)]; exact hy
      transverse := fun k a p => hLift k a _ (hmem k a p)
      agrees := fun k a p => by
        obtain ⟨y, hy, heq⟩ := q.on_main k a _ (hmem k a p)
        have hp2 : p.val.2 ∈ (M.T.Xsystem i).mainSection a := by
          rw [ascending_injective M i a ((hhitM1 k a p).symm.trans heq.symm)]; exact hy
        exact M.prov.2.2.2.2 i k a p.val.1 p.val.2 hp2 (hhitM1 k a p)
      entry_eq := fun k a => by
        letI : Fintype (HitOf M i desc k a) := Fintype.ofEquiv _ (toHit k a).symm
        let k' : Fin (B.core.raw.Xhandles i).three := k
        change q.intersectionMap (Pi.single k' 1) a = _
        rw [intersectionMap_apply]
        have hsingle : ∑ l : Fin (B.core.raw.Xhandles i).three,
            q.entry l a * (Pi.single k' (1 : ℤ) : Fin (B.core.raw.Xhandles i).three → ℤ) l =
            q.entry k' a := by
          rw [Finset.sum_eq_single k']
          · simp
          · intro l _ hl; simp [Pi.single_eq_of_ne hl]
          · intro h; exact (h (Finset.mem_univ k')).elim
        rw [hsingle]; unfold Section10SkeletonR2.SignedIntersectionsR2.entry
        rw [← Finset.sum_coe_sort (q.hits k' a)]
        exact (Fintype.sum_equiv (toHit k a) _ _ fun _ => rfl).symm
      off_plus_collar := fun j st k h => M.origD_off_plus_collar i j st k (by
        obtain ⟨_, ⟨s, rfl⟩, hs⟩ := h; exact ⟨_, ⟨s, rfl⟩, hs⟩)
      off_minus_collar := fun j st k h => M.origD_off_minus_collar i j st k (by
        obtain ⟨_, ⟨s, rfl⟩, hs⟩ := h; exact ⟨_, ⟨s, rfl⟩, hs⟩)
      negligible := hNeg }

/-- Walk any elementary operation list `ops` on `PassState M i` (PROVED by `List.rec`). -/
theorem PassState.applyOps {B : BlueprintR21 O} {F : FlowExportR3 B}
    {M : CanonicalMiddleR5 B F} {i : ℕ}
    (hFlip : OneSignFlipStep M i) (hSlide : OneSlideStep M i)
    (S0 : PassState M i) : ∀ ops : List (ElemOp (B.raw.Xhandles i).three),
      ∃ S : PassState M i, S.basis = (evalOps ops).trans S0.basis
  | [] => ⟨S0, rfl⟩
  | op :: rest => by
    obtain ⟨S1, hS1⟩ := S0.applyOps hFlip hSlide rest
    cases op with
    | swap a b =>
      refine ⟨S1.applySwap a b, ?_⟩
      change (ElemOp.swap a b).toEquiv.trans S1.basis = _; rw [hS1]; rfl
    | signFlip k =>
      obtain ⟨S2, hS2⟩ := hFlip S1 k; exact ⟨S2, by rw [hS2, hS1]; rfl⟩
    | unitSlide k₁ k₂ hne add =>
      obtain ⟨S2, hS2⟩ := hSlide S1 k₁ k₂ hne add; exact ⟨S2, by rw [hS2, hS1]; rfl⟩

/-- T2 MAIN THEOREM: C1 + C2 (`exists_elemOps_eq`) + C3 (`applySwap` + 4 named geometric leaves)
+ C4 (`exists_positive_hit_of_sum_one` + `coefficient_comparison_of_entrywise`) ⇒ `CanonicalPassR5 M`. -/
theorem canonicalPassR5_of_c3_leaves {B : BlueprintR21 O} {F : FlowExportR3 B}
    (M : CanonicalMiddleR5 B F) (hNS : AugmentedNonsingular M.T)
    (hLift : ∀ i, InitialTransverseLiftLeaf M i) (hNeg : ∀ i, InitialJointNegligibleLeaf M i)
    (hFlip : ∀ i, OneSignFlipStep M i) (hSlide : ∀ i, OneSlideStep M i) :
    Nonempty (CanonicalPassR5 M) := by
  classical
  have hchunk : ∀ i, ∃ (Sf : PassState M i)
      (match_i : Fin (B.raw.Xhandles i).three ≃ AIndex M.T i),
      ∀ v a, (M.T.unverifiedCoefficients i).intersectionMap (Sf.basis v) a =
        v (match_i.symm a) := fun i => by
    obtain ⟨basis_i, match_i, hdelta⟩ := passNormalForm_of_nonsingular hNS i
    let basis_i' : (Fin (B.raw.Xhandles i).three → ℤ) ≃ₗ[ℤ] (Fin (B.raw.Xhandles i).three → ℤ) :=
      basis_i
    obtain ⟨ops, hops⟩ := exists_elemOps_eq basis_i'
    let S0 := initialPassState_of_leaves M i (hLift i) (hNeg i)
    obtain ⟨Sf, hSf⟩ := S0.applyOps (hFlip i) (hSlide i) ops
    have hbeq : Sf.basis = basis_i' := by rw [hSf, hops]; rfl
    exact ⟨Sf, match_i, fun v a => by rw [hbeq]; exact hdelta v a⟩
  let Sf := fun i => (hchunk i).choose
  let match_i := fun i => (hchunk i).choose_spec.choose
  have hdelta := fun i => (hchunk i).choose_spec.choose_spec
  let N : PassNormalization M.T :=
    { basis := fun i => (Sf i).basis, matching := match_i, delta := hdelta
      descending := fun i => (Sf i).descending, embedded := fun i => (Sf i).embedded }
  let hitEq (i : ℕ) (k : Fin (B.raw.Xhandles i).three) (a : AIndex M.T i) :
      SheetIntersection N i k a ≃ HitOf M i (Sf i).descending k a :=
    ⟨fun p => ⟨(p.d, p.ap), p.equal⟩, fun q => ⟨q.val.1, q.val.2, q.property⟩,
     fun _ => rfl, fun _ => rfl⟩
  let fin := fun i k a => letI := (Sf i).finite k a; Fintype.ofEquiv _ (hitEq i k a).symm
  let sgn := fun i k a (p : SheetIntersection N i k a) => (Sf i).sign k a (hitEq i k a p)
  have hentry : ∀ i k a, letI := fin i k a;
      (M.T.unverifiedCoefficients i).intersectionMap (N.basis i (Pi.single k 1)) a =
        ∑ p : SheetIntersection N i k a, sgn i k a p := fun i k a => by
    letI := fin i k a; letI := (Sf i).finite k a
    exact ((Sf i).entry_eq k a).trans (Fintype.sum_equiv (hitEq i k a) _ _ fun _ => rfl).symm
  have hpos : ∀ i k, ∃ p : SheetIntersection N i k (N.matching i k), sgn i k (N.matching i k) p = 1 :=
    fun i k => by
      letI := fin i k (N.matching i k)
      apply exists_positive_hit_of_sum_one (sgn i k (N.matching i k)) (fun p => (Sf i).sign_unit k _ _)
      rw [← hentry i k (N.matching i k), N.delta i (Pi.single k 1) (N.matching i k)]; simp
  let C : PostPassConfiguration N :=
    { finite := fin, sign := sgn
      sign_unit := fun i k a p => (Sf i).sign_unit k a (hitEq i k a p)
      on_main := fun i k a p => (Sf i).on_main k a (hitEq i k a p)
      standard := fun i k => (hpos i k).choose
      standard_positive := fun i k => (hpos i k).choose_spec
      coefficient_comparison := fun i v a => coefficient_comparison_of_entrywise N i
        (fin i) (sgn i) (hentry i) v a }
  let c : HandlePassCertificateR2 (M.a.toR2 F.flow) N C :=
    { passed := fun i => (Sf i).passed, passedExport := fun i => (Sf i).passedExport
      three_eq := fun i => (Sf i).three_eq, two_eq := fun i => (Sf i).two_eq
      middle_eq := fun i => (Sf i).middle_eq, ascending_eq := fun i => (Sf i).ascending_eq
      descending_eq := fun i => (Sf i).descending_eq, boundary_eq := fun i => (Sf i).boundary_eq
      transverse := fun i k a p => (Sf i).transverse k a (hitEq i k a p)
      passedD := fun i => (Sf i).passedD, passedD_regular := fun i => (Sf i).passedD_regular }
  exact ⟨⟨N, C, c, fun i k a p => (Sf i).agrees k a (hitEq i k a p),
    fun i => (Sf i).off_plus_collar, fun i => (Sf i).off_minus_collar, fun i => (Sf i).negligible⟩⟩

end Poincare4D.H3X.Passes
