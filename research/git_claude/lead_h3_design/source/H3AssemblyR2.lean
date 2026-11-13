import H3TargetR2

/-!
# §10 H3, revision 2 — assembly, rejected sign flip, consumers (LEAD-CL-H3-DESIGN)

Original theorem INCOMPLETE. Elementary statements only; no geometric producer.
* `h3_assemblyR2`: the four sub-targets for the FROZEN provenance give `H3TargetAtR2`.
* `AugmentedOrientation.agrees_unique`, `flip_rejected`, `resign_rejected`: with fixed
  orientation data the signs are determined; the review's re-signing is rejected.
* `honest_block_iff_entry`: the honest block condition is the entrywise incidence.
* `h3b_of_exchangedChain`: the chain-level supplier (R7) gives H3b.
* `m8_subset_m2`, `SlabLevelsR2.M8_in`: `M⁸` is located (R6).
* `bsupportR2_of_port`: the proposed H5 support statement is weaker than the port's.
* `PackageR2.*`: consumers.
-/
noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
open Set Function Topology TopologicalSpace
open scoped Manifold ContDiff ContinuousMap BigOperators
namespace Poincare4D.H3
open Poincare4D.H2R5 (BlueprintCore BlueprintR21 PresentationExportR21)
open Section10Skeleton H2R5Port H2R5PortBridge OriginalCountableMorseDecomposition
open FiniteBranchingPlumbingTower Consumers
open Thm51Rows34.R2 (IntersectionAmbient ImmersedSurface TransverseAt intersectionSign)

variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] {U : Opens P}

/-! ## R2: signs are determined by the orientation data -/
section Signs
variable {Z : RelTriad U} {Q : Relative23 Z} {K : Section10SkeletonR2.KFamilyR2 U} {i : ℕ}
  {S S₂ : Set (W U)} {F : Section10SkeletonR2.XSystemR2 Q K i S} {h : S ⊆ S₂}

/-- Two coefficient records that agree with the SAME orientation data have the same
sign at every hit. -/
theorem AugmentedOrientation.agrees_unique (o : AugmentedOrientation F h)
    {q q' : Section10SkeletonR2.SignedIntersectionsR2 F} (hq : o.Agrees q) (hq' : o.Agrees q')
    (k : Fin Q.three) (α : Section10SkeletonR2.AIndexR2 Q K i) (p : S) (hp : p ∈ q.hits k α) :
    q.sign k α p = q'.sign k α p := by
  have hp' : p ∈ (↑(q.hits k α) : Set S) := hp
  rw [q.exact_hits] at hp'
  obtain ⟨⟨x, hx⟩, -⟩ := hp'
  obtain ⟨y, hy, hyp⟩ := q.on_main k α p hp
  have e : F.descending k x = F.ascending α y := hx.trans hyp.symm
  have h1 := (hq k α x y hy e).2
  have h2 := (hq' k α x y hy e).2
  rw [hx] at h1 h2
  exact h1.trans h2.symm

/-- REJECTED VARIANT (sign flip): a record whose sign at one hit is the opposite does
not agree with the orientation data. -/
theorem AugmentedOrientation.flip_rejected (o : AugmentedOrientation F h)
    {q q' : Section10SkeletonR2.SignedIntersectionsR2 F} (hq : o.Agrees q)
    {k : Fin Q.three} {α : Section10SkeletonR2.AIndexR2 Q K i} {p : S} (hp : p ∈ q.hits k α)
    (hflip : q'.sign k α p = - q.sign k α p) : ¬ o.Agrees q' := by
  intro hq'
  have h1 := o.agrees_unique hq hq' k α p hp
  rcases q.sign_unit k α p hp with h2 | h2 <;> omega

/-- The review's re-signing (`sigResign` of `RevH3Check`): same geometry, signs
multiplied by arbitrary units. -/
def resign (q : Section10SkeletonR2.SignedIntersectionsR2 F)
    (ε : Fin Q.three → Section10SkeletonR2.AIndexR2 Q K i → S → ℤ)
    (hε : ∀ k a p, ε k a p = 1 ∨ ε k a p = -1) : Section10SkeletonR2.SignedIntersectionsR2 F where
  hits := q.hits
  exact_hits := q.exact_hits
  on_main := q.on_main
  sign := fun k a p => ε k a p * q.sign k a p
  sign_unit := fun k a p hp => by
    rcases hε k a p with h1 | h1 <;> rcases q.sign_unit k a p hp with h2 | h2 <;> simp [h1, h2]

/-- REJECTED VARIANT, compiled: the review's sign-flip trick no longer keeps the
certificate valid. If one hit is re-signed by `-1`, the re-signed record does not agree
with the orientation data that the original record agrees with. -/
theorem resign_rejected (o : AugmentedOrientation F h)
    {q : Section10SkeletonR2.SignedIntersectionsR2 F} (hq : o.Agrees q)
    (ε : Fin Q.three → Section10SkeletonR2.AIndexR2 Q K i → S → ℤ)
    (hε : ∀ k a p, ε k a p = 1 ∨ ε k a p = -1)
    {k : Fin Q.three} {α : Section10SkeletonR2.AIndexR2 Q K i} {p : S} (hp : p ∈ q.hits k α)
    (hneg : ε k α p = -1) : ¬ o.Agrees (resign q ε hε) :=
  o.flip_rejected hq hp (by show ε k α p * q.sign k α p = _; rw [hneg]; ring)

end Signs

/-! ## R2/M5: the honest block, entrywise -/
section Honest
variable {Z : RelTriad U} {Q : Relative23 Z} {K : Section10SkeletonR2.KFamilyR2 U} {i : ℕ}
  {S : Set (W U)} {F : Section10SkeletonR2.XSystemR2 Q K i S}

theorem intersectionMap_apply (q : Section10SkeletonR2.SignedIntersectionsR2 F)
    (v : Fin Q.three → ℤ) (a : Section10SkeletonR2.AIndexR2 Q K i) :
    q.intersectionMap v a = ∑ k, q.entry k a * v k := by
  simp [Section10SkeletonR2.SignedIntersectionsR2.intersectionMap]

/-- The honest-block condition of the certificate is the entrywise statement: the
signed (under `G0middle`: ORIENTED) count of `D_k ∩ A_j` is the canonical incidence
coefficient of `X_i`. This is the one constraint on the orientation convention. -/
theorem honest_block_iff_entry (q : Section10SkeletonR2.SignedIntersectionsR2 F) :
    (∀ (v : Fin Q.three → ℤ) (j : Fin Q.two), q.intersectionMap v (Sum.inl j) = Q.boundary v j) ↔
    ∀ (k : Fin Q.three) (j : Fin Q.two), q.entry k (Sum.inl j) = Q.boundary (Pi.single k 1) j := by
  constructor
  · intro hb k j
    rw [← hb (Pi.single k 1) j, intersectionMap_apply]
    simp [Pi.single_apply]
  · intro he v j
    rw [intersectionMap_apply]
    have hv : Q.boundary v = ∑ k, v k • Q.boundary (Pi.single k 1) := by
      conv_lhs => rw [← Finset.univ_sum_single v]
      rw [map_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [← map_smul]
      congr 1
      funext l
      by_cases hkl : l = k <;> simp [hkl]
    rw [hv]
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    exact Finset.sum_congr rfl fun k _ => by rw [he k j, mul_comm]

end Honest

/-! ## Certificates -/
section Certificates
variable {R : OriginalRealization U} {E : Section10SkeletonR2.ImprovedEndsR2 R}
  {Bc : BlueprintCore E}

/-- R6. `M^{8/14}` lies between `M¹` and `M²`. -/
theorem m8_subset_m2 (T : RawMiddle Bc) (i : ℕ) : T.M8 i ⊆ T.M2 i := by
  have h0 : T.remaining i 0 ⊆ T.remaining i 1 := T.remaining_in i 0
  have h1 : T.remaining i 1 ⊆ T.remaining i 2 := T.remaining_in i 1
  have h2 : T.remaining i 2 ⊆ T.remaining i 3 := T.remaining_in i 2
  have h3 : T.remaining i 3 ⊆ T.remaining i 4 := T.remaining_in i 3
  have h4 : T.remaining i 4 ⊆ T.remaining i 5 := T.remaining_in i 4
  have h5 : T.remaining i 5 ⊆ T.remaining i 6 := T.remaining_in i 5
  rw [← T.remaining_first i, ← T.remaining_last i]
  exact h0.trans (h1.trans (h2.trans (h3.trans (h4.trans h5))))

/-- R6. `M^{8/14}_i` is located in the same union of chunk and slabs as `M²_i`. -/
theorem SlabLevelsR2.M8_in {T : RawMiddle Bc} (L : SlabLevelsR2 T) (i : ℕ) :
    T.M8 i ⊆ (Bc.raw.X i).carrier ∪ (Bc.raw.slabs i (L.slab 2)).carrier ∪
      (Bc.raw.slabs (i+1) (L.slab 3)).carrier ∪ (Bc.raw.slabs i (L.slab 4)).carrier ∪
      (Bc.raw.slabs (i+1) (L.slab 4)).carrier :=
  (m8_subset_m2 T i).trans (L.M2_in i)

/-- R6. The slabs of `N¹` are not slabs of `M¹`, `M²`. -/
theorem SlabLevelsR2.slab_ne {T : RawMiddle Bc} (L : SlabLevelsR2 T) {s t : Fin 5}
    (h : s ≠ t) : L.slab s ≠ L.slab t := fun e => h (L.slab_injective e)

/-- R3. REJECTED VARIANT (towers meeting sheets): a certified B system has no tower
point on a sheet. -/
theorem BSystemR2.tower_not_on_sheet {T : RawMiddle Bc} {L : SlabLevelsR2 T} {i : ℕ}
    (b : BSystemR2 T L i) :
    ¬ ∃ t x, (∃ k, ((T.Bconstructed i).tower t).e x ∈ range (b.d k)) ∨
        ∃ j, ((T.Bconstructed i).tower t).e x ∈ range (b.a j) :=
  fun ⟨t, x, h⟩ => b.towers_off_sheets t x h

theorem BSystemR2.tower_disjoint_sheets {T : RawMiddle Bc} {L : SlabLevelsR2 T} {i : ℕ}
    (b : BSystemR2 T L i) (t : Fin (T.Bconstructed i).count) :
    Disjoint (range ((T.Bconstructed i).tower t).e) (sheetUnion b.d b.a) :=
  Set.disjoint_left.mpr fun _ ⟨x, hx⟩ hy => b.towers_off_sheets t x (hx ▸ hy)

/-- The handle count of the exchanged chunk, revision 2. -/
theorem count_identityR2 {T : RawMiddle Bc} (a : H3aCertificateR2 T)
    (h : AugmentedNonsingular T) (i : ℕ) :
    (Bc.raw.Xhandles i).three =
      (Bc.raw.Xhandles i).two + ((Bc.raw.Bhandles i).two + (Bc.raw.Bhandles (i+1)).three) := by
  letI := T.K.finitePlus i
  letI := T.K.finiteMinus (i+1)
  have hc := card_of_bijective (T.unverifiedCoefficients i).intersectionMap (h i)
  have h1 := Fintype.card_congr (a.ksrc i).plusIndex
  have h2 := Fintype.card_congr (a.ksrc (i+1)).minusIndex
  simp only [Fintype.card_fin] at h1 h2
  rw [← hc, Fintype.card_sum, Fintype.card_sum, Fintype.card_fin, h1, h2]

/-- R7. An identified, acyclic exchanged chain gives nonsingularity of every phase of
the frozen provenance. -/
theorem nonsingular_of_exchangedChain {Γ : ExchangedChain Bc} (hI : Γ.Identified)
    (hE : Γ.Excision) {T : RawMiddle Bc} (a : H3aCertificateR2 T) (hG : G0middle T a) :
    AugmentedNonsingular T := fun i => by
  have hM : ((T.unverifiedCoefficients i).intersectionMap :
        (Fin (Bc.raw.Xhandles i).three → ℤ) → _) =
      (fun (w : ExchangedTwo Bc i → ℤ) (α : AIndex T i) => w (aIndexEquiv a i α)) ∘
        Γ.boundary i := by
    funext v α
    exact hI T a hG i v α
  unfold Section10SkeletonR2.SignedIntersectionsR2.Nonsingular
  rw [hM]
  exact (bijective_precomp (aIndexEquiv a i)).comp (hE i)

/-- R4/D2. The support statement proposed to H5 is implied by the port's `Bsupport`:
adopting it only weakens what H5 must prove. -/
theorem bsupportR2_of_port {T : RawMiddle Bc} {A : H3aCertificateR2 T}
    {N : PassNormalization T} {C : PostPassConfiguration N} {X : PostPassTowers N C}
    {J : RequestFamily N C X} (D : H3dCertificateR2 A X J) {H : ReturnedFamilyR3 J.toLegacy}
    {M : PrescribedMotionR3 H} (Hm : MinusReturned D)
    (I : WhitneyActionR3 (N.toLegacy X) H M) : BsupportR2 D H Hm I.Bmove :=
  ⟨(I.Bsupport 0).trans subset_union_left,
   fun i => (I.Bsupport (i+1)).trans (subset_union_left.trans subset_union_left)⟩

end Certificates

/-! ## Assembly and consumers -/
section Assembly
variable {R : OriginalRealization U} {O : H1.H1Output R} {B : BlueprintR21 O}

/-- ASSEMBLY REDUCTION, revision 2: the four sub-targets for the frozen provenance. -/
theorem h3_assemblyR2 (ha : H3aTargetR2 B) (hb : H3bTargetR2 B) (hc : H3cTargetR2 B)
    (hd : H3dTargetR2 B) : H3TargetAtR2 B := by
  obtain ⟨T, a, hG⟩ := ha
  have hn := hb T a hG
  obtain ⟨N, C, c, hp⟩ := hc T a hG hn
  obtain ⟨X, J, ⟨d⟩⟩ := hd T a N C c hG hp
  exact ⟨⟨T, a, hn, N, C, c, X, J, d, hG, hp⟩⟩

/-- The frozen H3 statement from the four sub-targets under the H2-side hypotheses. -/
theorem h3TargetR2_of_subtargets
    (h : ∀ (O : H1.H1Output R) (B : BlueprintR21 O), Hypotheses B →
      H3aTargetR2 B ∧ H3bTargetR2 B ∧ H3cTargetR2 B ∧ H3dTargetR2 B) : H3TargetR2 R :=
  fun O B hB => h3_assemblyR2 (h O B hB).1 (h O B hB).2.1 (h O B hB).2.2.1 (h O B hB).2.2.2

/-- R7. The chain-level supplier discharges H3b. -/
theorem h3b_of_exchangedChain (h : exchangedChainTarget B) : H3bTargetR2 B := by
  obtain ⟨Γ, hI, hE⟩ := h
  exact fun T a hG => nonsingular_of_exchangedChain hI hE a hG

/-- R1. A package satisfies H3a for the frozen provenance: the provenance is IN it. -/
theorem PackageR2.h3a (p : PackageR2 B) : H3aTargetR2 B := ⟨p.T, p.a, p.prov.1⟩

variable (p : PackageR2 B)

theorem PackageR2.towers_target : postPassTowerTarget p.N := ⟨p.C, ⟨p.X⟩⟩
theorem PackageR2.request_target : requestFamilyTarget p.X := ⟨p.J⟩
theorem PackageR2.bridge_target : requestBridgeTarget p.J := requestBridgeTarget_holds p.J

def PackageR2.legacyMiddle : RawMiddleR3 B.core := p.T.withPostPass p.X
def PackageR2.legacyPass : PassNormalizationR3 p.legacyMiddle := p.N.toLegacy p.X
def PackageR2.legacyRequests : RequestFamilyR3 p.legacyMiddle := p.J.toLegacy

theorem PackageR2.h3TargetR3 (D : RemainingGeometryR3 R)
    (hD : D.towers O.ends B.core p.legacyMiddle) : H3TargetR3 R D B.core :=
  ⟨p.legacyMiddle, p.nonsingular, hD⟩

theorem PackageR2.handlePassTargetR3 (D : RemainingGeometryR3 R)
    (hD : D.passes O.ends B.core p.legacyMiddle p.legacyPass) :
    HandlePassTargetR3 R D p.legacyMiddle := ⟨p.legacyPass, hD⟩

theorem PackageR2.first_level (i : ℕ) :
    p.T.N i 0 = (B.Bexport i).equivalence.middleLevel :=
  (p.T.Nfirst i).trans (B.Bexport i).middle_eq

/-- The Whitney actions H5 must produce for this package: the index type of H6. -/
abbrev PackageR2.Action (H : ReturnedFamilyR3 p.J.toLegacy) (M : PrescribedMotionR3 H) :=
  WhitneyActionR3 (p.N.toLegacy p.X) H M

/-- H6's exchange port, stated on an action of THIS package. -/
def PackageR2.exchangePort {H : ReturnedFamilyR3 p.J.toLegacy} {M : PrescribedMotionR3 H}
    (I : p.Action H M) (i : ℕ) : Prop := H2R5PortH6.oneChunkExchangeTarget I i

/-- R4. The `K⁻_{i+1}` columns of chunk `i` are moved by `Bmove (i+1)`; the package
supplies the requests whose tubes reach them. -/
theorem PackageR2.minus_request_levels (i : ℕ) (j : Fin (p.T.Bconstructed (i+1)).count) :
    (p.d.minusRequest i j).sourceFrame.framed.tower = p.a.minus.thread i j ∧
    (p.d.minusRequest i j).targetFrame.framed.tower = (p.T.Bconstructed (i+1)).tower j :=
  ⟨p.d.minus_source i j, p.d.minus_target i j⟩

/-- R2 on a package: its coefficient signs survive no flip. -/
theorem PackageR2.flip_rejected (i : ℕ)
    (ε : Fin (B.core.raw.Xhandles i).three → AIndex p.T i → p.T.M1 i → ℤ)
    (hε : ∀ k a x, ε k a x = 1 ∨ ε k a x = -1)
    {k : Fin (B.core.raw.Xhandles i).three} {α : AIndex p.T i} {x : p.T.M1 i}
    (hx : x ∈ (p.T.unverifiedCoefficients i).hits k α) (hneg : ε k α x = -1) :
    ¬ (p.a.xsys i).orient.Agrees (resign (p.T.unverifiedCoefficients i) ε hε) :=
  resign_rejected _ (p.prov.1.2.2.2.2 i) ε hε hx hneg

end Assembly
end Poincare4D.H3
