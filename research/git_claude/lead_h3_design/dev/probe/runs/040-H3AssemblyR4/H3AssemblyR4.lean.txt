import H3TargetR4

/-! R4 compiled reductions. No geometric producer is supplied. -/
noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
open Set Function Topology TopologicalSpace
open scoped Manifold ContDiff ContinuousMap BigOperators
namespace Poincare4D.H3
open Poincare4D.H2R5 (BlueprintCore BlueprintR21)
open Section10Skeleton H2R5Port H2R5PortBridge OriginalCountableMorseDecomposition
open FiniteBranchingPlumbingTower Consumers
variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] {U : Opens P}
section Excision
variable {R : OriginalRealization U} {E : Section10SkeletonR2.ImprovedEndsR2 R}
  {Bc : BlueprintCore E}

theorem colHandleR4_lower (i : ℕ) (β : ExchangedTwo Bc i) :
    ¬ (colHandleR4 i β).is3 i ∧ i ≤ (colHandleR4 i β).1 := by
  rcases β with j | j
  · exact ⟨hX2_not_is3 i j, le_refl _⟩
  · rcases j with j | k
    · exact ⟨hB2_not_is3 i j, le_refl _⟩
    · exact ⟨hB3_succ_not_is3 i k, Nat.le_succ _⟩

theorem PairCompatibilityR4.row_tail {Γ : CellularExportR3 Bc} {i : ℕ}
    (S : PairCompatibilityR4 Γ i) (v : Fin (Bc.raw.Xhandles i).three → ℤ) :
    Tail3R4 i (S.rowLift v) := by
  intro σ hσ
  obtain ⟨k, rfl⟩ := S.row_support v σ hσ
  exact ⟨hX3_is3 i k, le_refl _⟩

theorem boundary_subR4 (Γ : CellularExportR3 Bc) (i : ℕ)
    (v w : Fin (Bc.raw.Xhandles i).three → ℤ) :
    Γ.boundary i (v-w) = Γ.boundary i v - Γ.boundary i w := by
  ext β
  simp [CellularExportR3.boundary, sub_mul, Finset.sum_sub_distrib]

/-- Excision DERIVED from explicit relative-pair comparison and tail equations.
No global inverse, block inverse or bijectivity is a field of the new inputs. -/
theorem excisionR4 (G : CellularExportR4 Bc) : G.toR3.Excision := by
  classical
  intro i
  let S := G.pairs i
  constructor
  · intro v w hvw
    have hz : G.toR3.boundary i (v-w) = 0 := by
      rw [boundary_subR4, hvw, sub_self]
    have hc : ∀ τ, ¬ τ.is3 i → i ≤ τ.1 →
        tailBoundaryR4 G.toR3 i (S.rowLift (v-w)) τ = 0 := by
      intro τ ht hge
      rw [S.include_d _ _ ht hge, hz, map_zero]
      rfl
    have hk := (G.toR3.tail_ker i (S.rowLift (v-w)) (S.row_tail _)).mp hc
    funext k
    apply sub_eq_zero.mp
    have he := S.row_eval (v-w) k
    have hzero : S.rowLift (v-w) (rowHandleR4 i k) = 0 := by
      by_contra hn
      obtain ⟨j, hj⟩ := hk _ (Finsupp.mem_support_iff.mpr hn)
      simp [rowHandleR4, hX3, hB3] at hj
    simpa using he.symm.trans hzero
  · intro c
    have hs : ∀ τ ∈ (S.colLift c).support, ¬ τ.is3 i ∧ i ≤ τ.1 := by
      intro τ hτ
      obtain ⟨β, rfl⟩ := S.col_support c τ hτ
      exact colHandleR4_lower i β
    obtain ⟨b, hb, hd⟩ := G.toR3.tail_surj i (S.colLift c) hs
    refine ⟨fun k => b (rowHandleR4 i k), ?_⟩
    funext β
    rw [S.restrict_d b hb β]
    calc
      tailBoundaryR4 G.toR3 i b (colHandleR4 i β) = S.colLift c (colHandleR4 i β) :=
        hd _ (colHandleR4_lower i β).1 (colHandleR4_lower i β).2
      _ = c β := S.col_eval c β

/-- The initial condition is visible to every consumer. -/
theorem no_B0_threeR4 (G : CellularExportR4 Bc) (k : Fin (Bc.raw.Bhandles 0).three) : False :=
  (Fin.cast G.initialEmpty k).elim0

theorem no_B0_towerR4 (G : CellularExportR4 Bc) {T : RawMiddle Bc}
    (A : H3aCertificateR3 T) (j : Fin (T.Bconstructed 0).count) : False :=
  no_B0_threeR4 G ((A.bsys 0).cover.coverage ⟨j, false⟩).1

theorem B0_tower_countR4 (G : CellularExportR4 Bc) {T : RawMiddle Bc}
    (A : H3aCertificateR3 T) : (T.Bconstructed 0).count = 0 := by
  by_contra hn
  exact no_B0_towerR4 G A ⟨0, Nat.pos_of_ne_zero hn⟩

end Excision
section Assembly
variable {R : OriginalRealization U} {O : H1.H1Output R} {B : BlueprintR21 O}

theorem h3b_of_jointR4 (Q : JointExportR4 B) : H3bTargetR3 B Q.flowExport :=
  fun _ a hG => nonsingular_of_cellular Q.identified (excisionR4 Q.cellular) a hG

theorem h3_assemblyR4 (Q : JointExportR4 B) (ha : H3aTargetR4 B Q)
    (hc : H3cTargetR4 B Q) (hd : H3dTargetR4 B Q) : H3TargetAtR4 B Q := by
  obtain ⟨p⟩ := h3_assemblyR3 Q.flowExport ha (h3b_of_jointR4 Q) hc hd
  exact ⟨⟨p⟩⟩

theorem h3StatementR4_of_subtargets
    (h : ∀ (O : H1.H1Output R) (B : BlueprintR21 O) (Q : JointExportR4 B), Hypotheses B →
      H3aTargetR4 B Q ∧ H3cTargetR4 B Q ∧ H3dTargetR4 B Q) : H3StatementR4 R :=
  fun O B Q hB => h3_assemblyR4 Q (h O B Q hB).1 (h O B Q hB).2.1 (h O B Q hB).2.2

/-- Field convention is coherent with the R3 even transposition. -/
theorem joint_evenR4 (Q : JointExportR4 B) (i : ℕ) (h : i % 2 ≠ 1)
    (σ τ : Handle B.core) : Q.toCellularR3.chunkInc i σ τ = Q.cellular.toR3.inc τ σ := by
  simp [JointExportR4.toCellularR3, CellularExportR3.chunkInc, h]

theorem joint_signR4 (Q : JointExportR4 B) (σ τ : Handle B.core) (p : W U)
    (hp : p ∈ Q.orbitSamples σ τ) : Q.orientation σ τ p ≠ 0 := by
  rcases Q.orientation_unit σ τ p hp with h | h <;> simp [h]
end Assembly
section Endpoint
variable {R : OriginalRealization U} {E : Section10SkeletonR2.ImprovedEndsR2 R}
  {Bc : BlueprintCore E} {Φ : ThreadingContract.LocalMorseFlow R} {T : RawMiddle Bc}
  {A : H3aCertificateR3 T} {N : PassNormalization T} {C : PostPassConfiguration N}
  {X : PostPassTowers N C} {J : RequestFamily N C X} {D : H3dCertificateR3 Φ A X J}
  {H : ReturnedFamilyR3 J.toLegacy} {Hm : MinusReturned D.base}

theorem secondHalf_oneR4 : secondHalf 1 = 1 := Subtype.ext (by simp [secondHalf])
theorem firstHalf_one_eq_secondHalf_zeroR4 : firstHalf 1 = secondHalf 0 := by
  apply Subtype.ext
  norm_num [firstHalf, secondHalf]

theorem full_endpointR4 (act : OneMoveActionR4 Φ D H Hm) (i : ℕ) (x : W U) :
    (act.Bmove i).map 1 x = (act.whitney i).map 1 ((A.bsys i).casson.map 1 x) := by
  simpa only [secondHalf_oneR4] using act.half_whitney i 1 x

theorem plus_source_full_endpointR4 (act : OneMoveActionR4 Φ D H Hm)
    (L : FinalBeltDataR4 Φ A act.Bmove act.whitney) (i : ℕ) (j) (s : Sphere2) :
    (act.Bmove i).map 1 ((A.bsys i).a j s).val = ((A.bsys i).a j s).val := by
  rw [full_endpointR4 act, L.casson_fixes_a, L.whitney_fixes_a]

/-- Initial formula families remain syntactically present, but have no arguments. -/
theorem formula0_uniqueR4 (G : CellularExportR4 Bc) (act act' : OneMoveActionR4 Φ D H Hm) :
    act.formula0 = act'.formula0 := by
  funext j
  exact (no_B0_towerR4 G A j).elim

/-- Named pairing obligation transfers the complex delta calculation to the
sphere-valued H6 data for ALL columns. -/
theorem final_deltaR4 (Bmove whitney Xmove : ℕ → Section10SkeletonR2.AmbientIsotopyR2 U)
    (L : FinalBeltDataR4 Φ A Bmove whitney)
    (hp : FinalPairingR4 X Bmove whitney Xmove L)
    (i : ℕ) (k : Fin (Bc.raw.Xhandles i).three) (α : AIndex T i)
    (p : W U) (hm : N.matching i k = α)
    (he : ((Xmove i).map 1 '' (Subtype.val '' range (N.descending i k))) ∩
      (match α with
      | Sum.inl _ => (T.withPostPass X).Xascending i α
      | Sum.inr (Sum.inl _) => (Bmove i).map 1 '' (T.withPostPass X).Xascending i α
      | Sum.inr (Sum.inr _) => (Bmove (i+1)).map 1 '' (T.withPostPass X).Xascending i α) = {p}) :
    ((Xmove i).map 1 '' (Subtype.val '' range (N.descending i k))) ∩ range (L.belt i α) = {p} ∧
    Nonempty (Section10SkeletonR2.StandardTransversePointR2 (T.M2 i) (range (L.belt i α))
      ((Xmove i).map 1 '' (Subtype.val '' range (N.descending i k))) p) :=
  by
    rcases α with α | (α | α) <;>
      exact ⟨(hp i k _).1.trans he, (hp i k _).2 hm p he⟩
end Endpoint

section InitialH6
variable {R : OriginalRealization U} {E : Section10SkeletonR2.ImprovedEndsR2 R}
  {Bc : BlueprintCore E} {T : RawMiddleR3 Bc} {N : PassNormalizationR3 T}
  {J : RequestFamilyR3 T} {H : ReturnedFamilyR3 J} {M : PrescribedMotionR3 H}

theorem port_removed_zeroR4 (G : CellularExportR4 Bc) (I : WhitneyActionR3 N H M) :
    I.removed 0 = ∅ := by
  ext p
  simp only [WhitneyActionR3.removed, Set.mem_iUnion, Set.mem_empty_iff_false, iff_false]
  rintro ⟨k, _⟩
  exact no_B0_threeR4 G k
end InitialH6
end Poincare4D.H3
