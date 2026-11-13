import H3Target

/-!
# §10 H3 — assembly reduction, algebraic leaves, consumers (LEAD-CL-H3-DESIGN)

Original theorem INCOMPLETE. Everything here is elementary: no geometric producer.
* `h3_assembly`, `h3TargetAt_iff`: H3a ∧ H3b ∧ H3c ∧ H3d ⇒ H3, and the split loses nothing.
* `passNormalForm_iff`: the algebraic fields of `PassNormalization` are H3b restated.
* `exchangedComplex_iff`: the free exchanged complex is nonsingularity restated.
* `count_identity`: the handle count of the exchanged chunk.
* `TowerCoverage.card_events`: a covered sheet system has an even number of intersections.
* `Package.*`: the package feeds the request bridge, the skeleton R3 targets and H6.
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

/-! ## Algebra -/
section Algebra

theorem card_of_bijective {n : ℕ} {α : Type} [Fintype α] (M : (Fin n → ℤ) →ₗ[ℤ] (α → ℤ))
    (h : Bijective M) : Fintype.card α = n := by
  have := (LinearEquiv.ofBijective M h).finrank_eq
  simpa [Module.finrank_fintype_fun_eq_card] using this.symm

theorem bijective_precomp {α β : Type} (e : α ≃ β) :
    Bijective (fun (w : β → ℤ) (x : α) => w (e x)) :=
  ⟨fun w w' h => by funext y; simpa using congrFun h (e.symm y),
   fun u => ⟨fun y => u (e.symm y), by funext x; simp⟩⟩

/-- The algebraic fields of a pass normalization exist exactly when the matrix is
bijective. So `basis`, `matching`, `delta` of `PassNormalization` carry no geometry. -/
theorem passNormalForm_iff {n : ℕ} {α : Type} [Fintype α] (M : (Fin n → ℤ) →ₗ[ℤ] (α → ℤ)) :
    PassNormalForm M ↔ Bijective M := by
  constructor
  · rintro ⟨basis, matching, h⟩
    have hM : (M : (Fin n → ℤ) → (α → ℤ)) =
        (fun (w : Fin n → ℤ) (x : α) => w (matching.symm x)) ∘ basis.symm := by
      funext v a
      have := h (basis.symm v) a
      simpa using this
    rw [hM]
    exact (bijective_precomp matching.symm).comp basis.symm.bijective
  · intro hb
    have hc := card_of_bijective M hb
    let matching : Fin n ≃ α := (Fintype.equivFinOfCardEq hc).symm
    let r : (Fin n → ℤ) ≃ₗ[ℤ] (α → ℤ) := LinearEquiv.funCongrLeft ℤ ℤ matching.symm
    refine ⟨r.trans (LinearEquiv.ofBijective M hb).symm, matching, fun v a => ?_⟩
    have h1 : M ((LinearEquiv.ofBijective M hb).symm (r v)) = r v :=
      (LinearEquiv.ofBijective M hb).apply_symm_apply (r v)
    show M ((LinearEquiv.ofBijective M hb).symm (r v)) a = v (matching.symm a)
    rw [h1]
    rfl

/-- Multiplication by two on `ℤ`. -/
def twiceMap : (Fin 1 → ℤ) →ₗ[ℤ] (Fin 1 → ℤ) := (2 : ℤ) • LinearMap.id

/-- FALSE VARIANT, rejected: a pass normal form without nonsingularity. -/
theorem not_passNormalForm_two : ¬ PassNormalForm twiceMap := by
  rw [passNormalForm_iff]
  rintro ⟨-, hs⟩
  obtain ⟨v, hv⟩ := hs (fun _ => 1)
  have := congrFun hv 0
  simp [twiceMap] at this
  omega

theorem not_forall_passNormalForm :
    ¬ ∀ (n : ℕ) (M : (Fin n → ℤ) →ₗ[ℤ] (Fin n → ℤ)), PassNormalForm M :=
  fun h => not_passNormalForm_two (h 1 twiceMap)

end Algebra

variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] {U : Opens P}

/-! ## The exchanged complex is nonsingularity restated -/
section Exchange
variable {Z : RelTriad U} {Q : Relative23 Z} {K : Section10SkeletonR2.KFamilyR2 U} {i : ℕ}
  {S : Set (W U)} {F : Section10SkeletonR2.XSystemR2 Q K i S}
  {q : Section10SkeletonR2.SignedIntersectionsR2 F}

theorem ExchangedComplex.nonsingular (X : ExchangedComplex q) : q.Nonsingular := by
  have hM : (q.intersectionMap : (Fin Q.three → ℤ) → _) =
      (fun (w : Fin X.two → ℤ) (j : Section10SkeletonR2.AIndexR2 Q K i) => w (X.a.symm j)) ∘
        X.boundary ∘ (fun (v : Fin Q.three → ℤ) (k : Fin X.three) => v (X.d k)) := by
    funext v j
    exact (X.identification v j).symm
  unfold Section10SkeletonR2.SignedIntersectionsR2.Nonsingular
  rw [hM]
  exact (bijective_precomp X.a.symm).comp (X.acyclic.comp (bijective_precomp X.d))

/-- The tautological complex of a nonsingular coefficient map. -/
def ExchangedComplex.ofNonsingular (q : Section10SkeletonR2.SignedIntersectionsR2 F)
    (h : q.Nonsingular) : ExchangedComplex q :=
  letI := F.finiteA
  let a : Fin (Fintype.card (Section10SkeletonR2.AIndexR2 Q K i)) ≃
      Section10SkeletonR2.AIndexR2 Q K i := (Fintype.equivFin _).symm
  { three := Q.three
    two := Fintype.card (Section10SkeletonR2.AIndexR2 Q K i)
    boundary := (LinearEquiv.funCongrLeft ℤ ℤ a).toLinearMap ∘ₗ q.intersectionMap
    acyclic := by
      rw [LinearMap.coe_comp]
      exact (LinearEquiv.funCongrLeft ℤ ℤ a).bijective.comp h
    d := Equiv.refl _
    a := a
    identification := fun v j => by
      show q.intersectionMap v (a (a.symm j)) = q.intersectionMap v j
      rw [Equiv.apply_symm_apply] }

/-- FINDING F5: with a free boundary field the exchanged complex is a conclusion in
disguise. Its existence is equivalent to nonsingularity. -/
theorem exchangedComplex_iff : Nonempty (ExchangedComplex q) ↔ q.Nonsingular :=
  ⟨fun ⟨X⟩ => X.nonsingular, fun h => ⟨ExchangedComplex.ofNonsingular q h⟩⟩

end Exchange

/-! ## Consequences of the certificates -/
section Certificates
variable {R : OriginalRealization U} {E : Section10SkeletonR2.ImprovedEndsR2 R}
  {Bc : BlueprintCore E}

theorem augmentedNonsingular_iff_exchanged (T : RawMiddle Bc) :
    AugmentedNonsingular T ↔ exchangedComplexTarget T :=
  forall_congr' fun _ => exchangedComplex_iff.symm

/-- A `PassNormalization` gives nonsingularity (as `nonsingular_of_normalizationR3`). -/
theorem augmentedNonsingular_of_pass {T : RawMiddle Bc} (N : PassNormalization T) :
    AugmentedNonsingular T := fun i => by
  letI := (T.Xsystem i).finiteA
  exact (passNormalForm_iff _).mp ⟨N.basis i, N.matching i, N.delta i⟩

/-- Nonsingularity gives the algebraic fields of a pass normalization, for free. -/
theorem passNormalForm_of_nonsingular {T : RawMiddle Bc} (h : AugmentedNonsingular T) (i : ℕ) :
    PassNormalForm (T.unverifiedCoefficients i).intersectionMap := by
  letI := (T.Xsystem i).finiteA
  exact (passNormalForm_iff _).mpr (h i)

/-- The handle count of the exchanged chunk `Z̄_i` (Freedman 3858–3861), forced by
nonsingularity and the K component bijections. -/
theorem count_identity {T : RawMiddle Bc} (h : AugmentedNonsingular T) (i : ℕ)
    (k₀ : KSystem T i) (k₁ : KSystem T (i+1)) :
    (Bc.raw.Xhandles i).three =
      (Bc.raw.Xhandles i).two + ((Bc.raw.Bhandles i).two + (Bc.raw.Bhandles (i+1)).three) := by
  letI := T.K.finitePlus i
  letI := T.K.finiteMinus (i+1)
  have hc := card_of_bijective (T.unverifiedCoefficients i).intersectionMap (h i)
  have h1 := Fintype.card_congr k₀.plusIndex
  have h2 := Fintype.card_congr k₁.minusIndex
  simp only [Fintype.card_fin] at h1 h2
  rw [← hc, Fintype.card_sum, Fintype.card_sum, Fintype.card_fin, h1, h2]

/-- A covered sheet system has exactly two intersections per tower. -/
theorem TowerCoverage.card_events {S : Set (W U)} {κ ι : Type} {d : κ → C(Sphere2,S)}
    {a : ι → C(Sphere2,S)} {σ : SignedSheets d a} {F : TowerFamily S}
    (c : TowerCoverage σ F) : Nat.card (SheetEvent d a) = 2 * F.count := by
  rw [← Nat.card_congr c.coverage, Nat.card_prod, Nat.card_fin]
  simp [mul_comm]

/-- FALSE VARIANT, rejected: a tower coverage of a single intersection. -/
theorem TowerCoverage.not_single {S : Set (W U)} {κ ι : Type} {d : κ → C(Sphere2,S)}
    {a : ι → C(Sphere2,S)} {σ : SignedSheets d a} {F : TowerFamily S}
    (h : Nat.card (SheetEvent d a) = 1) : IsEmpty (TowerCoverage σ F) :=
  ⟨fun c => by have := c.card_events; omega⟩

end Certificates

/-! ## Assembly -/
section Assembly
variable {R : OriginalRealization U} {O : H1.H1Output R} {B : BlueprintR21 O}

/-- ASSEMBLY REDUCTION: the four sub-targets, for ANY provenance slot, give H3. -/
theorem h3_assembly (G : Provenance B.core) (ha : H3aTarget B G) (hb : H3bTarget B G)
    (hc : H3cTarget B G) (hd : H3dTarget B G) : H3TargetAt B := by
  obtain ⟨T, a, hG⟩ := ha
  have hn := hb T a hG
  obtain ⟨N, C, hp, ⟨c⟩⟩ := hc T a hG hn
  obtain ⟨X, J, ⟨d⟩⟩ := hd T a N C hG hp ⟨c⟩
  exact ⟨⟨T, a, hn, N, C, c, X, J, d⟩⟩

/-- The provenance that singles out the data of one package. -/
def Package.provenance (p : Package B) : Provenance B.core where
  middle := fun T a => (⟨T, a⟩ : Σ T : RawMiddle B.core, H3aCertificate T) = ⟨p.T, p.a⟩
  pass := fun {T} _ N C =>
    (⟨T, N, C⟩ : Σ (T : RawMiddle B.core) (N : PassNormalization T), PostPassConfiguration N) =
      ⟨p.T, p.N, p.C⟩

/-- The split loses nothing: H3 holds iff the four sub-targets hold for SOME slot. -/
theorem h3TargetAt_iff : H3TargetAt B ↔
    ∃ G : Provenance B.core, H3aTarget B G ∧ H3bTarget B G ∧ H3cTarget B G ∧ H3dTarget B G := by
  constructor
  · rintro ⟨p⟩
    refine ⟨p.provenance, ⟨p.T, p.a, rfl⟩, ?_, ?_, ?_⟩
    · intro T a h
      obtain ⟨rfl, -⟩ := Sigma.mk.inj_iff.mp h
      exact p.nonsingular
    · intro T a h _
      obtain ⟨rfl, -⟩ := Sigma.mk.inj_iff.mp h
      exact ⟨p.N, p.C, rfl, ⟨p.c⟩⟩
    · intro T a N C h hp _
      obtain ⟨rfl, ha⟩ := Sigma.mk.inj_iff.mp h
      obtain rfl := eq_of_heq ha
      obtain ⟨-, hNC⟩ := Sigma.mk.inj_iff.mp hp
      obtain ⟨rfl, hC⟩ := Sigma.mk.inj_iff.mp (eq_of_heq hNC)
      obtain rfl := eq_of_heq hC
      exact ⟨p.X, p.J, ⟨p.d⟩⟩
  · rintro ⟨G, ha, hb, hc, hd⟩
    exact h3_assembly G ha hb hc hd

/-- The frozen H3 statement from the four sub-targets under the H2-side hypotheses. -/
theorem h3Target_of_subtargets
    (h : ∀ (O : H1.H1Output R) (B : BlueprintR21 O), Hypotheses B →
      ∃ G : Provenance B.core, H3aTarget B G ∧ H3bTarget B G ∧ H3cTarget B G ∧ H3dTarget B G) :
    H3Target R := fun O B hB => h3TargetAt_iff.mpr (h O B hB)

end Assembly

/-! ## Consumers of a package -/
section Consumers
variable {R : OriginalRealization U} {O : H1.H1Output R} {B : BlueprintR21 O} (p : Package B)

/-- The bridge's open H3c→H3d producer is discharged by the package. -/
theorem Package.towers_target : postPassTowerTarget p.N := ⟨p.C, ⟨p.X⟩⟩
/-- The bridge's open request producer is discharged by the package. -/
theorem Package.request_target : requestFamilyTarget p.X := ⟨p.J⟩
theorem Package.bridge_target : requestBridgeTarget p.J := requestBridgeTarget_holds p.J

/-- The skeleton R3 raw phase of the package (with its post-pass X towers). -/
def Package.legacyMiddle : RawMiddleR3 B.core := p.T.withPostPass p.X
/-- The skeleton R3 pass normalization of the package. -/
def Package.legacyPass : PassNormalizationR3 p.legacyMiddle := p.N.toLegacy p.X
/-- The skeleton R3 request family of the package: the input of H4. -/
def Package.legacyRequests : RequestFamilyR3 p.legacyMiddle := p.J.toLegacy

theorem Package.legacy_nonsingular : AugmentedNonsingularTargetR3 p.legacyMiddle := p.nonsingular

/-- Skeleton `H3TargetR3`, once the slot `D.towers` holds for the package's phase. -/
theorem Package.h3TargetR3 (D : RemainingGeometryR3 R)
    (hD : D.towers O.ends B.core p.legacyMiddle) : H3TargetR3 R D B.core :=
  ⟨p.legacyMiddle, p.legacy_nonsingular, hD⟩

/-- Skeleton `HandlePassTargetR3`, once the slot `D.passes` holds for the package's pass. -/
theorem Package.handlePassTargetR3 (D : RemainingGeometryR3 R)
    (hD : D.passes O.ends B.core p.legacyMiddle p.legacyPass) :
    HandlePassTargetR3 R D p.legacyMiddle := ⟨p.legacyPass, hD⟩

/-- The first level of the package is the R2.1 middle level of `B_i`. -/
theorem Package.first_level (i : ℕ) :
    p.T.N i 0 = (B.Bexport i).equivalence.middleLevel :=
  (p.T.Nfirst i).trans (B.Bexport i).middle_eq

/-- The Whitney actions H5 must produce for this package: the index type of H6. -/
abbrev Package.Action (H : ReturnedFamilyR3 p.J.toLegacy) (M : PrescribedMotionR3 H) :=
  WhitneyActionR3 (p.N.toLegacy p.X) H M

/-- H6's exchange port, stated on an action of THIS package. -/
def Package.exchangePort {H : ReturnedFamilyR3 p.J.toLegacy} {M : PrescribedMotionR3 H}
    (I : p.Action H M) (i : ℕ) : Prop := H2R5PortH6.oneChunkExchangeTarget I i

/-- The passed spheres H6 reads are the attaching spheres of the certified passed
handle structure of `X_i`. -/
theorem Package.passed_descending (i : ℕ) (k : Fin ((p.c.passed i).three)) (s : Sphere2) :
    ((p.c.passed i).descending k s).val =
      ((p.N.toLegacy p.X).descending i (Fin.cast (p.c.three_eq i) k) s).val :=
  p.c.descending_eq i k s

end Consumers
end Poincare4D.H3
