import H3XReflectCharts
import H3XProbeMaster

/-! The R4 input can change orientation on K sheets without changing the marked
middle, the flow, the physical hits or the row/column identifications. -/
noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
open Set Function Topology TopologicalSpace
open scoped ContDiff ContinuousMap Manifold BigOperators
namespace Poincare4D.H3X

open OriginalCountableMorseDecomposition Section10Skeleton
open Section10SkeletonR2 (XSystemR2 SignedIntersectionsR2 AIndexR2)
open H2R5 H2R5PortBridge H3

variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] {U : Opens P}
  {R : OriginalRealization U} {O : H1.H1Output R} {B : BlueprintR21 O}

section Generic

variable {Z : RelTriad U} {H : Relative23 Z} {K : Section10SkeletonR2.KFamilyR2 U}
  {i : ℕ} {S S₂ : Set (W U)} {F : XSystemR2 H K i S} {h : S ⊆ S₂}

private def flipKSign (α : AIndexR2 H K i) (z : ℤ) : ℤ :=
  match α with
  | .inl _ => z
  | .inr _ => -z

def reflectedCoefficients (q : SignedIntersectionsR2 F) : SignedIntersectionsR2 F where
  hits := q.hits
  exact_hits := q.exact_hits
  on_main := q.on_main
  sign k α p := flipKSign α (q.sign k α p)
  sign_unit k α p hp := by
    rcases α with α | α
    · exact q.sign_unit k (.inl α) p hp
    · rcases q.sign_unit k (.inr α) p hp with ha | ha <;> simp [flipKSign, ha]

theorem reflected_map_honest (q : SignedIntersectionsR2 F) (v : Fin H.three → ℤ) (j : Fin H.two) :
    (reflectedCoefficients q).intersectionMap v (.inl j) = q.intersectionMap v (.inl j) := rfl

theorem reflected_map_augmented (q : SignedIntersectionsR2 F) (v : Fin H.three → ℤ)
    (α : ConnectedComponents (K.plus i) ⊕ ConnectedComponents (K.minus (i+1))) :
    (reflectedCoefficients q).intersectionMap v (.inr α) = -q.intersectionMap v (.inr α) := by
  simp [SignedIntersectionsR2.intersectionMap, SignedIntersectionsR2.entry, reflectedCoefficients,
    flipKSign, Finset.sum_neg_distrib]

private def reflectedOrientation (o : AugmentedOrientation F h) : AugmentedOrientation F h where
  ambient := o.ambient
  D := o.D
  A α := match α with
    | .inl j => o.A (.inl j)
    | .inr c => ImmersedSurface.opposite (o.A (.inr c))
  D_regular := o.D_regular
  A_regular α y hy := by
    cases α with
    | inl j => exact o.A_regular (.inl j) y hy
    | inr c => exact o.A_regular (.inr c) y hy
  main_connected := o.main_connected

private theorem reflected_agrees (o : AugmentedOrientation F h) (q : SignedIntersectionsR2 F)
    (ho : o.Agrees q) : (reflectedOrientation o).Agrees (reflectedCoefficients q) := by
  intro k α x y hy he
  obtain ⟨ht, hs⟩ := ho k α x y hy he
  rcases α with j | α
  · exact ⟨ht, hs⟩
  · refine ⟨opposite_second_transverse ht, ?_⟩
    change -q.sign k (.inr α) (F.descending k x) =
      Thm51Rows34.R2.intersectionSign (o.D k) (ImmersedSurface.opposite (o.A (.inr α))) x y
    rw [opposite_second_sign ht, hs]

end Generic

variable {T : RawMiddle B.core}

def reflectedMiddle (T : RawMiddle B.core) : RawMiddle B.core :=
  { T with unverifiedCoefficients := fun i => reflectedCoefficients (T.unverifiedCoefficients i) }

private def reflectedSlab (L : SlabLevelsR2 T) : SlabLevelsR2 (reflectedMiddle T) where
  slab := L.slab
  slab_injective := L.slab_injective
  N_in := L.N_in
  N_middle := L.N_middle
  M1_in := L.M1_in
  M1_middle := L.M1_middle
  M2_in := L.M2_in

private def reflectedB {L : SlabLevelsR2 T} {i : ℕ}
    (b : BSystemR2 T L i) :
    BSystemR2 (reflectedMiddle T) (reflectedSlab L) i :=
  ⟨b.casson, b.casson_level, b.casson_boundary, b.casson_support, b.d, b.a, b.d_eq, b.a_eq,
    b.d_first, b.ambient, b.sheets, b.cover, b.towers_off_sheets, b.negligible⟩

private def reflectedK {L : SlabLevelsR2 T} {i : ℕ} {b : BSystemR2 T L i}
    (k : KSourceR2 b) : KSourceR2 (reflectedB b) :=
  ⟨k.plusIndex, k.minusIndex, k.plusCore, k.minusCore, k.plusIso, k.minusIso⟩

private def reflectedMinus (m : MinusThreads T) : MinusThreads (reflectedMiddle T) := ⟨m.thread⟩

private def reflectedX {m : MinusThreads T} {i : ℕ} (x : XCertificateR2 T m i) :
    XCertificateR2 (reflectedMiddle T) (reflectedMinus m) i where
  orient := reflectedOrientation x.orient
  transverse := x.transverse
  honest_block v j :=
    (reflected_map_honest (T.unverifiedCoefficients i) v j).trans (x.honest_block v j)
  A_negligible := x.A_negligible
  D_negligible := x.D_negligible
  pushPlus_embedding := x.pushPlus_embedding
  pushMinus_embedding := x.pushMinus_embedding
  push_disjoint := x.push_disjoint
  honest_disjoint := x.honest_disjoint
  thread_level := x.thread_level
  copies_disjoint := x.copies_disjoint
  plus_off_D := x.plus_off_D
  minus_off_D := x.minus_off_D

def reflectedCertificate (a : H3aCertificateR3 T) : H3aCertificateR3 (reflectedMiddle T) where
  slabs := reflectedSlab a.slabs
  bsys i := reflectedB (a.bsys i)
  ksrc i := reflectedK (a.ksrc i)
  minus := reflectedMinus a.minus
  xsys i := reflectedX (a.xsys i)
  xdisj i := ⟨(a.xdisj i).plus_pairwise, (a.xdisj i).minus_pairwise,
    (a.xdisj i).plus_off_honest, (a.xdisj i).minus_off_honest⟩

theorem reflected_g0 {Φ : ThreadingContract.LocalMorseFlow R} (a : H3aCertificateR3 T)
    (ha : G0middleR3 Φ T a) :
    G0middleR3 Φ (reflectedMiddle T) (reflectedCertificate a) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro i
    let k := ha.1 i
    exact ⟨k.plus_in, k.minus_in, k.plus_off_d, k.minus_off_a, k.plus_keeps_a, k.minus_keeps_d,
      k.plus_spine, k.minus_spine, k.plus_label, k.minus_label, k.plus_main, k.minus_main⟩
  · intro i
    obtain ⟨k⟩ := ha.2.1 i
    exact ⟨⟨k.plus, k.plus_dir, k.minus, k.minus_dir⟩⟩
  · intro i
    obtain ⟨k⟩ := ha.2.2.1 i
    exact ⟨⟨k.pushPlus, k.pushPlus_dir, k.pushMinus, k.pushMinus_dir, k.threadPlus,
      k.threadPlus_dir, k.threadMinus, k.threadMinus_dir⟩⟩
  · intro i
    obtain ⟨k⟩ := ha.2.2.2.1 i
    exact ⟨⟨k.plus, k.minus⟩⟩
  · exact fun i => reflected_agrees (a.xsys i).orient (T.unverifiedCoefficients i) (ha.2.2.2.2 i)

theorem identified_k_column_zero {Q : JointExportR4 B} (a : H3aCertificateR3 T)
    (ha : G0middleR3 Q.flowExport.flow T a) (i : ℕ)
    (α : ConnectedComponents (T.K.plus i) ⊕ ConnectedComponents (T.K.minus (i+1)))
    (v : Fin (B.core.raw.Xhandles i).three → ℤ) :
    (T.unverifiedCoefficients i).intersectionMap v (.inr α) = 0 := by
  have h := Q.identified T a ha i v (.inr α)
  have h' := Q.identified (reflectedMiddle T) (reflectedCertificate a)
      (reflected_g0 a ha) i v (.inr α)
  change (reflectedCoefficients (T.unverifiedCoefficients i)).intersectionMap v (.inr α) =
    Q.cellular.toR3.boundary i v (aIndexEquivR3 a i (.inr α)) at h'
  rw [reflected_map_augmented, ← h] at h'
  omega

/-- The universal IDENT field alone excludes every populated K column. -/
theorem universal_ident_no_K {Q : JointExportR4 B} (a : H3aCertificateR3 T)
    (ha : G0middleR3 Q.flowExport.flow T a) (i : ℕ) :
    IsEmpty (ConnectedComponents (T.K.plus i) ⊕ ConnectedComponents (T.K.minus (i+1))) := by
  refine ⟨fun α => ?_⟩
  obtain ⟨v, hv⟩ := (h3b_of_jointR4 Q T a ha i).2 (fun _ => 1)
  have h := congrFun hv (.inr α)
  rw [identified_k_column_zero a ha i α v] at h
  exact zero_ne_one h

theorem h3a_false_of_B2 {Q : JointExportR4 B} (i : ℕ)
    (j : Fin (B.core.raw.Bhandles i).two) : ¬ H3aTargetR4 B Q := by
  rintro ⟨T, a, ha⟩
  exact (universal_ident_no_K a ha i).false (.inl ((a.ksrc i).plusIndex.symm j))

theorem h3a_false_of_successor_B3 {Q : JointExportR4 B} (i : ℕ)
    (j : Fin (B.core.raw.Bhandles (i+1)).three) : ¬ H3aTargetR4 B Q := by
  rintro ⟨T, a, ha⟩
  exact (universal_ident_no_K a ha i).false (.inr ((a.ksrc (i+1)).minusIndex.symm j))

theorem universal_ident_no_successor_B {Q : JointExportR4 B} (a : H3aCertificateR3 T)
    (ha : G0middleR3 Q.flowExport.flow T a) (i : ℕ) :
    (T.Bconstructed (i+1)).count = 0 := by
  by_contra hn
  let j : Fin (T.Bconstructed (i+1)).count := ⟨0, Nat.pos_of_ne_zero hn⟩
  let k := ((a.bsys (i+1)).cover.pair j).k
  exact (universal_ident_no_K a ha i).false (.inr ((a.ksrc (i+1)).minusIndex.symm k))

theorem no_active_R4_joint {Q : JointExportR4 B} :
    IsEmpty {p : PackageR4 B Q // ∃ i, 0 < (p.toR3.T.Bconstructed (i+1)).count} :=
  ⟨fun ⟨p, i, hp⟩ => by simp [universal_ident_no_successor_B p.toR3.a p.toR3.prov.1 i] at hp⟩

#print axioms reflected_g0
#print axioms universal_ident_no_K
#print axioms no_active_R4_joint
#print axioms h3a_false_of_B2
#print axioms h3a_false_of_successor_B3
end Poincare4D.H3X
