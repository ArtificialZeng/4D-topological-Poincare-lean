import R4DStatements
import R3v2Transfer

/-!
# LEAD-CL-ROW4-DESIGN, module 2: proved leaves and assembly reductions

Everything here is a theorem.  The reductions are CONDITIONAL: each hypothesis is one of the frozen, UNPROVED
statements of `R4DStatements` (or a frozen revision-2 target).  No target of revision 2 is proved outright.
-/

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false
open Set Metric Topology
open scoped ContinuousMap Manifold ContDiff
namespace Poincare4D.Row4Design
open FiniteBranchingPlumbingTower (LevelTree Vertex PortIndex childCount rootVertex)
open PlacementContractR3
open Poincare4D.Thm51Rows34 Poincare4D.Thm51Rows34.R2

/-! ## Leaf: functoriality of `FundamentalGroup.map` -/

theorem map_comp_apply {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    (f : C(X,Y)) (g : C(Y,Z)) (x : X) (p : FundamentalGroup X x) :
    FundamentalGroup.map (g.comp f) x p = FundamentalGroup.map g (f x) (FundamentalGroup.map f x p) := by
  obtain ⟨p⟩ := p
  apply CategoryTheory.End.ext
  exact Path.Homotopic.Quotient.map_comp (p := p) (f := f) (g := g)

theorem map_comp_bijective {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [TopologicalSpace Z] (f : C(X,Y)) (g : C(Y,Z)) (x : X)
    (hf : Function.Bijective (FundamentalGroup.map f x))
    (hg : Function.Bijective (FundamentalGroup.map g (f x))) :
    Function.Bijective (FundamentalGroup.map (g.comp f) x) := by
  have h : ⇑(FundamentalGroup.map (g.comp f) x) =
      ⇑(FundamentalGroup.map g (f x)) ∘ ⇑(FundamentalGroup.map f x) :=
    funext fun p => map_comp_apply f g x p
  rw [h]
  exact hg.comp hf

/-! ## Leaf A9b: Whitney-paired intersections give the group-ring pairing -/

/-- The algebra of Freedman's "Equivalently `x · f = 1`" (F:1070–1071), without a distinguished point. -/
theorem sum_single_paired_none {π : Type*} [Group π] {n : ℕ} (label : Fin n → π) (sign : Fin n → ℤ)
    (partner : Fin n → Fin n) (hinv : ∀ i, partner (partner i) = i) (hfix : ∀ i, partner i ≠ i)
    (hl : ∀ i, label (partner i) = label i) (hs : ∀ i, sign (partner i) = -sign i) :
    ∑ i : Fin n, MonoidAlgebra.single (label i) (sign i) = (0 : MonoidAlgebra ℤ π) := by
  refine Finset.sum_involution (fun i _ => partner i) ?_ ?_ ?_ ?_
  · intro i _
    rw [hl i, hs i, MonoidAlgebra.single_neg, add_neg_cancel]
  · intro i _ _
    exact hfix i
  · intro i _
    exact Finset.mem_univ _
  · intro i _
    exact hinv i

/-- The same with one unpaired point of label `1` and sign `+1`. -/
theorem sum_single_paired_some {π : Type*} [Group π] {n : ℕ} (label : Fin n → π) (sign : Fin n → ℤ)
    (partner : Fin n → Fin n) (p : Fin n) (hinv : ∀ i, partner (partner i) = i)
    (hfix : ∀ i, partner i = i ↔ i = p) (hpl : label p = 1) (hps : sign p = 1)
    (hl : ∀ i, label (partner i) = label i) (hs : ∀ i, i ≠ p → sign (partner i) = -sign i) :
    ∑ i : Fin n, MonoidAlgebra.single (label i) (sign i) = (1 : MonoidAlgebra ℤ π) := by
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ p), hpl, hps]
  have hzero : ∑ i ∈ Finset.univ.erase p, MonoidAlgebra.single (label i) (sign i) =
      (0 : MonoidAlgebra ℤ π) := by
    refine Finset.sum_involution (fun i _ => partner i) ?_ ?_ ?_ ?_
    · intro i hi
      rw [hl i, hs i (Finset.ne_of_mem_erase hi), MonoidAlgebra.single_neg, add_neg_cancel]
    · intro i hi _ h
      exact Finset.ne_of_mem_erase hi ((hfix i).mp h)
    · intro i hi
      refine Finset.mem_erase.mpr ⟨fun h => ?_,Finset.mem_univ _⟩
      have h1 : partner (partner i) = partner i := by rw [h]; exact (hfix p).mpr rfl
      rw [hinv i] at h1
      exact Finset.ne_of_mem_erase hi ((hfix i).mp h1.symm)
    · intro i _
      exact hinv i
  rw [hzero, add_zero]
  rfl

theorem pairing_of_whitneyPaired {X A B : Type*} [TopologicalSpace X] [TopologicalSpace A]
    [TopologicalSpace B] {M : IntersectionAmbient X} {f : C(A,X)} {g : C(B,X)}
    {F : ImmersedSurface M f} {G : ImmersedSurface M g} (P : FiniteIntersections F G)
    {base : X} (W : BasedSurface f base) (V : BasedSurface g base)
    (point : Option (Fin P.count)) (H : WhitneyPaired P W V point) :
    groupRingPairing P W V = if point.isSome then 1 else 0 := by
  unfold groupRingPairing
  cases point with
  | none =>
    simp only [Option.isSome_none, Bool.false_eq_true, ite_false]
    exact sum_single_paired_none _ _ H.partner H.involutive
      (fun i h => by simpa using (H.fixed i).mp h) H.label_eq (fun i => H.sign_neg i (by simp))
  | some p =>
    simp only [Option.isSome_some, ite_true]
    exact sum_single_paired_some _ _ H.partner p H.involutive
      (fun i => by rw [H.fixed i]; constructor
                   · intro h; exact (Option.some.inj h).symm
                   · intro h; rw [h])
      (H.point_label p rfl) (H.point_sign p rfl) H.label_eq
      (fun i hi => H.sign_neg i (fun h => hi (Option.some.inj h).symm))

/-- **A9b.** Freedman's paired form gives the frozen revision-2 algebraic-dual output. -/
def Row3WhitneyDual.toOutput {T : LevelTree}
    {R : Row3Output (SpinesR3Assembly.finiteSpines T 2)} {E : Row3Geometry T}
    (D : Row3WhitneyDual R E) : Row3AlgebraicDualOutput R E where
  sphere := D.sphere
  from_compression := D.from_compression
  immersion := D.immersion
  regular := D.regular
  based := D.based
  intersections := D.intersections
  pairing a b := by
    rw [pairing_of_whitneyPaired _ _ _ _ (D.paired a b)]
    by_cases h : a = b
    · rw [if_pos ((D.point_isSome a b).mpr h), if_pos h]
    · rw [if_neg (fun h' => h ((D.point_isSome a b).mp h')), if_neg h]

/-! ## Leaf: the consumer pin determines the spine record -/

theorem spines_ext {T : LevelTree} {m : ℕ} (D D' : Spines T m)
    (h : ∀ d v, D.block d v = D'.block d v) : D = D' := by
  obtain ⟨b,e,he⟩ := D
  obtain ⟨b',e',he'⟩ := D'
  have hb : b = b' := funext fun d => funext fun v => h d v
  have hee : e = e' := by
    funext d a
    ext z : 2
    rw [he d a z, he' d a z]
  subst hb
  subst hee
  rfl

theorem pinned_spines {T : LevelTree} {m : ℕ} (G : GeometricTower T m) (pin : BlockPin G) :
    G.spines = SpinesR3Assembly.finiteSpines T m :=
  spines_ext _ _ (fun d v => pin d v)

theorem lowNonterminal {T : LevelTree} {m : ℕ} (G : GeometricTower T m) : LowNonterminal T m :=
  fun d hd v => G.nonterminal ⟨d,by omega⟩ v

theorem RestrictedTower.pin {Q : LevelTree} {m : ℕ} {G : GeometricTower Q (m+1)}
    (G₀ : RestrictedTower G) (pin : BlockPin G) : BlockPin G₀.tower := by
  intro d v
  rw [G₀.spines_eq]
  exact pin ⟨d.val,by omega⟩ v

/-! ## Leaf: composition of internal towers (the chain of F:1344–1346) -/

theorem castTorus_trans {a b c : ℕ} (h : a = b) (h' : b = c) (x : FiniteKinkPorts.OuterTorus a) :
    castTorus h' (castTorus h x) = castTorus (h.trans h') x := by
  subst h
  subst h'
  rfl

theorem castTorus_symm {a b : ℕ} (h : a = b) (x : FiniteKinkPorts.OuterTorus b) :
    castTorus h (castTorus h.symm x) = x := by
  subst h
  rfl

/-- `U ⊂ T ⊂ Q` is an internal tower of `Q`. -/
def compInternal {Q T U : LevelTree} {m n k : ℕ} (I : InternalTower Q m T n)
    (J : InternalTower T n U k) : InternalTower Q m U k where
  into := I.into.comp J.into
  embedding := I.embedding.comp J.embedding
  rootKinks_eq := J.rootKinks_eq.trans I.rootKinks_eq
  root_eq a := by
    show I.into (J.into (rootMark U k a)) = _
    rw [J.root_eq, I.root_eq, castTorus_trans]
  boundary_meet := by
    apply Subset.antisymm
    · rintro x ⟨⟨u,rfl⟩,hx⟩
      rw [← I.boundary_meet]
      exact ⟨⟨J.into u,rfl⟩,hx⟩
    · rintro x ⟨a,rfl⟩
      have hx : rootMark Q m a ∈ range I.into ∩ physicalBoundary Q m := by
        rw [I.boundary_meet]; exact ⟨a,rfl⟩
      refine ⟨⟨rootMark U k (castTorus (J.rootKinks_eq.trans I.rootKinks_eq).symm a),?_⟩,hx.2⟩
      show I.into (J.into (rootMark U k _)) = _
      rw [J.root_eq, I.root_eq, castTorus_trans, castTorus_symm]

theorem compInternal_agreement {Q T U : LevelTree} {m n k : ℕ} (I : InternalTower Q m T n)
    (J : InternalTower T n U k) (D : Spines Q m) (D' : Spines T n) (D'' : Spines U k)
    (j : ℕ) (hm : j ≤ m) (hn : j ≤ n) (hk : j ≤ k)
    (hI : I.Agreement D D' j hm hn) (hJ : J.Agreement D' D'' j hn hk) :
    (compInternal I J).Agreement D D'' j hm hk := by
  unfold InternalTower.Agreement at *
  show (fun x => I.into (J.into x)) '' _ = _
  rw [← hI, ← hJ, image_image]

theorem compInternal_nullity {Q T U : LevelTree} {m n k : ℕ} (I : InternalTower Q m T n)
    (J : InternalTower T n U k) (hI : I.Nullity) : (compInternal I J).Nullity := by
  intro x γ
  exact hI (J.into x) (γ.map J.into.continuous)

/-! ## Strong forms imply the frozen revision-2 targets -/

theorem theorem41Target_of_strong (h : theorem41Strong) : R2.theorem41Target := by
  intro Q G pin
  obtain ⟨R,ha,hn⟩ := h Q G pin
  exact ⟨R.tree,R.tower,R.into,R.pin,R.smooth,ha 1 le_rfl,hn⟩

theorem theorem42Target_of_strong (h : theorem42Strong) : R2.theorem42Target := by
  intro Q G pin
  obtain ⟨R,ha,hn,hb⟩ := h Q G pin
  exact ⟨R.tree,R.tower,R.into,R.pin,R.smooth,ha 2 le_rfl,hn,hb⟩

theorem theorem43Target_of_strong (h : theorem43Strong) : R2.theorem43Target := by
  intro Q G pin
  obtain ⟨R,ha,hn,hz⟩ := h Q G pin
  exact ⟨R.tree,R.tower,R.into,R.pin,R.smooth,ha 2 le_rfl,hn,hz⟩

theorem theorem44Target_of_strong (h : theorem44Strong) : R2.theorem44Target := by
  intro Q G pin
  obtain ⟨R,ha,hn⟩ := h Q G pin
  exact ⟨R.tree,R.tower,R.into,R.pin,R.smooth,ha 2 le_rfl,hn⟩

theorem cleanCollarTarget_of_strong (h : cleanCollarStrong) : R2.cleanCollarTarget := by
  intro Q G pin
  obtain ⟨R,ha,hn,hb,hc⟩ := h Q G pin
  exact ⟨R.tree,R.tower,R.into,R.pin,R.smooth,ha 2 le_rfl,hn,hb,hc⟩

theorem embeddedShadowTarget_of_strong (h : embeddedShadowStrong) : R2.embeddedShadowTarget := by
  intro Q G pin
  obtain ⟨R,ha,hn,hb,hc⟩ := h Q G pin
  exact ⟨R.tree,R.tower,R.into,R.pin,R.smooth,ha 2 le_rfl,hn,hb,hc⟩

/-! ## B4: Lemma 3.1 from its two halves -/

theorem lemma31_of_parts (h1 : lemma31MovesTarget) (h2 : geometricDualNegligibleTarget) :
    lemma31Target := by
  intro Q hQ R E hN A
  obtain ⟨M⟩ := h1 Q hQ R E hN A
  exact ⟨M,h2 Q hQ E M⟩

/-! ## B6: Theorem 4.1 (F:1321–1327) -/

/-- The three isomorphisms of the proof of Theorem 4.1, composed. -/
theorem negligible_of_three {Q T : LevelTree} (I : InternalTower Q 2 T 2) (D : Spines Q 2)
    (K : Set (Stage Q 2)) (hK : lowerSpine D 1 ⊆ K) (hsub : K ⊆ range I.into)
    (hpc : PathConnectedSpace I.Outside)
    (h1 : ∀ x : I.Outside, Function.Bijective (FundamentalGroup.map (complInclusion hsub) x))
    (h2 : ∀ y : ↥Kᶜ, Function.Bijective (FundamentalGroup.map (complInclusion hK) y))
    (h3 : ∀ y : SpineComplement D 1, Function.Bijective (FundamentalGroup.map
      (spineInclusion D (j := 0) (k := 1) (by decide)) y)) : I.Negligible D := by
  have h0 : lowerSpine D 0 ⊆ range I.into :=
    ((lowerSpine_mono D (j := 0) (k := 1) (by decide)).trans hK).trans hsub
  refine ⟨h0,hpc,fun x => ?_⟩
  have he : I.outsideInclusion D h0 =
      (spineInclusion D (j := 0) (k := 1) (by decide)).comp
        ((complInclusion hK).comp (complInclusion hsub)) := rfl
  rw [he]
  exact map_comp_bijective _ _ x (map_comp_bijective _ _ x (h1 x) (h2 _)) (h3 _)

/-- **B6.** A9 ∧ B4 ∧ B5 ⇒ strong Theorem 4.1, using the proved Lemma 4.1 of row 3 revision 2. -/
theorem theorem41Strong_of (hA9 : a9Target) (hB4 : lemma31Target) (hB5 : towerNeighbourhoodTarget) :
    theorem41Strong := by
  intro Q G pin
  have hQ : LowNonterminal Q 2 := lowNonterminal G
  have hS : G.spines = SpinesR3Assembly.finiteSpines Q 2 := pinned_spines G pin
  obtain ⟨R,E,hcompat,hN,⟨W⟩⟩ := hA9 Q G pin
  obtain ⟨M,_,hM⟩ := hB4 Q hQ R E hN W.toOutput
  obtain ⟨Re,hagree,_,hpc,hsub,hbij⟩ := hB5 Q G pin E hcompat M
  refine ⟨Re,hagree,?_⟩
  rw [hS]
  exact negligible_of_three Re.into _ M.spine M.spine_sub hsub hpc hbij hM
    (r2_lowSpinePi1Target_holds Q hQ).2

theorem theorem41Target_of (hA9 : a9Target) (hB4 : lemma31Target) (hB5 : towerNeighbourhoodTarget) :
    R2.theorem41Target :=
  theorem41Target_of_strong (theorem41Strong_of hA9 hB4 hB5)

/-! ## B7: Theorem 4.2 (F:1328–1337) -/

theorem theorem42Strong_of (h41 : theorem41Strong) (hsub : subTowerTarget) (hgraft : graftTarget)
    (hpi : graftPi1Target) : theorem42Strong := by
  intro Q G pin
  let P : ∀ a : PortIndex Q 0, SubTower (m := 2) G a := fun a => (hsub Q 2 G pin a).some
  have hJ : ∀ a, ∃ R : Reembedding (P a).tower 2,
      R.AgreesUpTo 1 (by norm_num) (by norm_num) ∧ R.into.Negligible (P a).tower.spines :=
    fun a => h41 _ (P a).tower (P a).pin
  choose J hJa hJn using hJ
  obtain ⟨W,hW⟩ := hgraft Q 2 G pin P J 1 (by norm_num) hJa
  obtain ⟨hn,hb⟩ := hpi Q G pin P J hJa hJn W hW
  exact ⟨W.whole,hW,hn,hb⟩

theorem theorem42Target_of (h41 : theorem41Strong) (hsub : subTowerTarget) (hgraft : graftTarget)
    (hpi : graftPi1Target) : R2.theorem42Target :=
  theorem42Target_of_strong (theorem42Strong_of h41 hsub hgraft hpi)

/-! ## B8: the collar -/

/-- One collar: shadows (frozen revision-2 target) and their correction. -/
theorem cleanCollarTarget_of (hs : R2.embeddedShadowTarget) (hc : collarCorrectionTarget) :
    R2.cleanCollarTarget := by
  intro Q G pin
  obtain ⟨T,G',I,pin',hsm,hag,hneg,hb,⟨S⟩⟩ := hs Q G pin
  obtain ⟨C,_⟩ := hc Q G pin T G' I pin' hsm hag hneg hb S
  exact ⟨T,G',I,pin',hsm,hag,hneg,hb,⟨C⟩⟩

theorem cleanCollarStrong_of (hs : embeddedShadowStrong) (hc : collarCorrectionTarget) :
    cleanCollarStrong := by
  intro Q G pin
  obtain ⟨R,hag,hneg,hb,⟨S⟩⟩ := hs Q G pin
  obtain ⟨C,_⟩ := hc Q G pin R.tree R.tower R.into R.pin R.smooth (hag 2 le_rfl) hneg hb S
  exact ⟨R,hag,hneg,hb,⟨C⟩⟩

/-- A chain with one collar is exactly the strong clean collar. -/
theorem collarChain_zero (h : cleanCollarStrong) (Q : LevelTree) (G : GeometricTower Q 3)
    (pin : BlockPin G) : Nonempty (CollarChain G 0) := by
  obtain ⟨R,hag,hneg,hb,⟨C⟩⟩ := h Q G pin
  exact ⟨{ stage := fun _ => R
           first_agrees := hag
           first_negligible := hneg
           first_based := hb
           first_collar := C
           step := fun j => j.elim0
           step_comp := fun j => j.elim0
           step_smooth := fun j => j.elim0
           step_agrees := fun j => j.elim0
           step_negligible := fun j => j.elim0
           step_based := fun j => j.elim0
           port := fun j => j.elim0
           port_injective := fun j => j.elim0
           later := fun j => j.elim0
           annulus := fun _ a => (C.annuli a).annulus
           annulus_zero := fun _ => rfl
           annulus_succ := fun j => j.elim0
           matched := fun j => j.elim0 }⟩

/-- **B8.** The chain by induction on the number of further applications of Theorem 4.2. -/
theorem collarChainTarget_of (h0 : cleanCollarStrong) (hstep : collarChainStepTarget) :
    collarChainTarget := by
  intro Q G pin w
  induction w with
  | zero => exact collarChain_zero h0 Q G pin
  | succ w ih => exact hstep Q G pin w ih

/-! ## B11: Theorem 4.3 (F:1338–1471) -/

/-- **B11.** Nullity is derived from the triangular stage; it is not an output of B10. -/
theorem theorem43Strong_of (hres : restrictTowerTarget) (hchain : collarChainTarget)
    (hV : triangularStageTarget) (hadd : addendumFiveTarget) : theorem43Strong := by
  intro Q G pin
  obtain ⟨G₃⟩ := hres Q 3 G pin
  obtain ⟨C⟩ := hchain Q G₃.tower (G₃.pin pin) (collarCount Q)
  obtain ⟨V,_⟩ := hV Q G pin G₃ C
  obtain ⟨R,hag,hneg,hin⟩ := hadd Q G pin G₃ V
  refine ⟨R,hag,hneg,?_⟩
  intro x γ
  apply V.null
  rintro _ ⟨t,rfl⟩
  exact hin ⟨γ t,rfl⟩

theorem theorem43Target_of (hres : restrictTowerTarget) (hchain : collarChainTarget)
    (hV : triangularStageTarget) (hadd : addendumFiveTarget) : R2.theorem43Target :=
  theorem43Target_of_strong (theorem43Strong_of hres hchain hV hadd)

/-! ## B12: Theorem 4.4 (F:1472–1482) -/

theorem theorem44Strong_of (h43 : theorem43Strong) (hsub : subTowerTarget) (hgraft : graftTarget)
    (hadd : addendumSevenTarget) : theorem44Strong := by
  intro Q G pin
  let P : ∀ a : PortIndex Q 0, SubTower (m := 4) G a := fun a => (hsub Q 4 G pin a).some
  have hJ : ∀ a, ∃ R : Reembedding (P a).tower 4,
      R.AgreesUpTo 2 (by norm_num) (by norm_num) ∧ R.into.Negligible (P a).tower.spines ∧
        R.into.Nullity :=
    fun a => h43 _ (P a).tower (P a).pin
  choose J hJa hJn hJz using hJ
  obtain ⟨W,hW⟩ := hgraft Q 4 G pin P J 2 (by norm_num) hJa
  exact hadd Q G pin P J hJa hJn hJz W hW

theorem theorem44Target_of (h43 : theorem43Strong) (hsub : subTowerTarget) (hgraft : graftTarget)
    (hadd : addendumSevenTarget) : R2.theorem44Target :=
  theorem44Target_of_strong (theorem44Strong_of h43 hsub hgraft hadd)

/-! ## The whole of row 4 from the leaves -/

/-- Every frozen revision-2 target of row 4 from the frozen leaves of this scope.  CONDITIONAL. -/
theorem row4_of_leaves
    (hA9 : a9Target) (hB4a : lemma31MovesTarget) (hB4b : geometricDualNegligibleTarget)
    (hB5 : towerNeighbourhoodTarget) (hB7a : subTowerTarget) (hB7b : graftTarget)
    (hB7c : graftPi1Target) (hB8a : restrictTowerTarget) (hB8s : embeddedShadowStrong)
    (hB8c : collarCorrectionTarget) (hB8 : collarChainStepTarget) (hB9 : triangularStageTarget)
    (hB10 : addendumFiveTarget) (hB10' : addendumSevenTarget) :
    R2.theorem41Target ∧ R2.theorem42Target ∧ R2.theorem43Target ∧ R2.theorem44Target ∧
      R2.embeddedShadowTarget ∧ R2.cleanCollarTarget := by
  have h41 := theorem41Strong_of hA9 (lemma31_of_parts hB4a hB4b) hB5
  have hcc := cleanCollarStrong_of hB8s hB8c
  have h43 := theorem43Strong_of hB8a (collarChainTarget_of hcc hB8) hB9 hB10
  exact ⟨theorem41Target_of_strong h41,theorem42Target_of h41 hB7a hB7b hB7c,
    theorem43Target_of_strong h43,theorem44Target_of h43 hB7a hB7b hB10',
    embeddedShadowTarget_of_strong hB8s,cleanCollarTarget_of_strong hcc⟩

end Poincare4D.Row4Design
