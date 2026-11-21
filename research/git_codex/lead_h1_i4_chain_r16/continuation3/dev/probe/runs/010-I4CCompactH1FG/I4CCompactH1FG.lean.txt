import I4CPathCoverFG
import I4CAssembly
import H1I2LocalNeat
import Mathlib.Analysis.Convex.Contractible

/-!
# Unconditional proof of master-frame leaf `I4CompactH1FG` and all of I4a `I4FiniteGenH2` (`I4CCompactH1FG`)

Proves with ZERO open hypotheses:
- `module_finite_h1_of_compact_lpc_slsc`: any compact, T2, locally path-connected, semilocally
  simply connected space has `Module.Finite ℤ (integralSingularHomology 1 A)`.
- `i4CompactH1FG_holds : I4CompactH1FG U`: discharges master-frame open leaf `I4CompactH1FG`
  using `H1I2.neat_hasLocalRetraction`, `H1I2.neat_locallyPathConnected`, and convex boundary
  chart balls in `W U`.
- `i4FiniteGenH2_holds : ∀ R, I4FiniteGenH2 R`: closes all of I4a unconditionally.
-/
noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
open Set Function Topology TopologicalSpace Metric
open scoped Manifold ContDiff ContinuousMap
namespace Poincare4D.H1.Handle.I4C
open Poincare4D.H1 Poincare4D.H1.Handle
open Section10Skeleton OriginalCountableMorseDecomposition ProperCobordism
open DifferentialGeometry.Topology NativeComparisonTransport

/-- A homotopy in `A` whose endpoints lie in a clopen subset `C` stays inside `C`. -/
lemma pathsHomotopicIn_clopen {A : Type} [TopologicalSpace A] {C V : Set A}
    (hC : IsClopen C) (hV : PathsHomotopicIn A V) :
    PathsHomotopicIn C (Subtype.val ⁻¹' V) := by
  intro x y p q hp hq
  let f : C(C, A) := ⟨Subtype.val, continuous_subtype_val⟩
  have hp' : range (p.map f.continuous) ⊆ V := by
    rintro _ ⟨t, rfl⟩; exact hp ⟨t, rfl⟩
  have hq' : range (q.map f.continuous) ⊆ V := by
    rintro _ ⟨t, rfl⟩; exact hq ⟨t, rfl⟩
  obtain ⟨H⟩ := hV (p.map f.continuous) (q.map f.continuous) hp' hq'
  have hmem : ∀ z : unitInterval × unitInterval, H z ∈ C := by
    intro z
    have hconn : IsConnected (H '' univ) :=
      (isConnected_univ (α := unitInterval × unitInterval)).image H H.continuous.continuousOn
    have hxC : H (0, 0) ∈ C := by
      have : H (0, 0) = p 0 := H.apply_zero 0
      rw [this]; exact (p 0).property
    by_contra hnc
    obtain ⟨u, -, hu1, hu2⟩ := hconn.isPreconnected C Cᶜ hC.isOpen hC.isClosed.isOpen_compl
      (fun u _ => by by_cases hu : u ∈ C <;> [exact Or.inl hu; exact Or.inr hu])
      ⟨H (0, 0), ⟨(0, 0), mem_univ _, rfl⟩, hxC⟩ ⟨H z, ⟨z, mem_univ _, rfl⟩, hnc⟩
    exact hu2 hu1
  refine ⟨{
    toFun := fun z => ⟨H z, hmem z⟩
    continuous_toFun := H.continuous.subtype_mk hmem
    map_zero_left := fun t => Subtype.ext (H.apply_zero t)
    map_one_left := fun t => Subtype.ext (H.apply_one t)
    prop' := fun t u hu => Subtype.ext (H.eq_fst t hu) }⟩

/-- Any compact, T2, locally path-connected, semilocally simply connected space has finitely generated `H₁(-; ℤ)`. -/
theorem module_finite_h1_of_compact_lpc_slsc {A : Type} [TopologicalSpace A] [T2Space A]
    [CompactSpace A] [LocallyPathConnectedSpace A]
    (hSLSC : ∀ x : A, ∃ U : Set A, IsOpen U ∧ x ∈ U ∧ PathsHomotopicIn A U) :
    Module.Finite ℤ (integralSingularHomology 1 A) := by
  classical
  have hcomp_fg : ∀ (a : A), Module.Finite ℤ (integralSingularHomology 1 (connectedComponent a)) := by
    intro a
    let C : Set A := connectedComponent a
    have hC_clopen : IsClopen C := ⟨isClosed_connectedComponent, isOpen_connectedComponent⟩
    let : CompactSpace C := isCompact_iff_compactSpace.mp isClosed_connectedComponent.isCompact
    let : LocallyPathConnectedSpace C := isOpen_connectedComponent.locallyPathConnectedSpace
    let : ConnectedSpace C := isConnected_iff_connectedSpace.mp isConnected_connectedComponent
    let : PathConnectedSpace C := PathConnectedSpace.of_locallyPathConnectedSpace
    have hSLSC_C : ∀ x : C, ∃ U : Set C, IsOpen U ∧ x ∈ U ∧ PathsHomotopicIn C U := fun x => by
      obtain ⟨U, hU, hxU, hnull⟩ := hSLSC x.val
      exact ⟨Subtype.val ⁻¹' U, hU.preimage continuous_subtype_val, hxU,
        pathsHomotopicIn_clopen hC_clopen hnull⟩
    obtain ⟨D⟩ := nonempty_finiteNullCover_of_compact hSLSC_C
    exact module_finite_h1_of_pi1_fg ⟨a, mem_connectedComponent⟩
      (fundamentalGroup_fg_of_finiteNullCover D ⟨a, mem_connectedComponent⟩)
  have hclopen_fg : ∀ (n : ℕ) (s : Finset A) (K : Set A), s.card = n → IsClopen K →
      K ⊆ ⋃ a ∈ s, connectedComponent a → Module.Finite ℤ (integralSingularHomology 1 K) := by
    intro n
    induction n with
    | zero =>
      intro s K hcard _ hsub
      have hse : s = ∅ := Finset.card_eq_zero.mp hcard
      have hKe : IsEmpty K := ⟨fun ⟨x, hx⟩ => by
        have := hsub hx; simp [hse] at this⟩
      have hsub1 : Subsingleton (integralSingularHomology 1 K) :=
        integralSingularHomology_subsingleton_of_totallyDisconnected 1 (by decide) K
      exact Module.Finite.of_finite
    | succ n ih =>
      intro s K hcard hK hsub
      have hne : s.Nonempty := Finset.card_pos.mp (by omega)
      obtain ⟨a, ha⟩ := hne
      let CK : Set K := {x : K | x.val ∈ connectedComponent a}
      have hCK_clopen : IsClopen CK :=
        ⟨isClosed_connectedComponent.preimage continuous_subtype_val,
          isOpen_connectedComponent.preimage continuous_subtype_val⟩
      have h1 : Module.Finite ℤ (integralSingularHomology 1 CK) := by
        by_cases hCKne : CK.Nonempty
        · obtain ⟨x0, hx0⟩ := hCKne
          have hC_sub_K : connectedComponent a ⊆ K := by
            have hconn := isConnected_connectedComponent (x := a)
            intro y hy; by_contra hny
            obtain ⟨u, -, hu1, hu2⟩ := hconn.isPreconnected K Kᶜ hK.isOpen hK.isClosed.isOpen_compl
              (fun u _ => by by_cases hu : u ∈ K <;> [exact Or.inl hu; exact Or.inr hu])
              ⟨x0.val, hx0, x0.property⟩ ⟨y, hy, hny⟩
            exact hu2 hu1
          let e : connectedComponent a ≃ₜ CK :=
            { toFun := fun z => ⟨⟨z.val, hC_sub_K z.property⟩, z.property⟩
              invFun := fun z => ⟨z.val.val, z.property⟩
              left_inv := fun _ => rfl
              right_inv := fun _ => rfl
              continuous_toFun := (continuous_subtype_val.subtype_mk _).subtype_mk _
              continuous_invFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _ }
          let eqv := integralSingularHomologyHomotopyEquiv 1 e.toHomotopyEquiv
          have := hcomp_fg a
          exact Module.Finite.equiv eqv
        · have hEmpty : IsEmpty CK := ⟨fun x => hCKne ⟨x.val, x.property⟩⟩
          have : Subsingleton (integralSingularHomology 1 CK) :=
            integralSingularHomology_subsingleton_of_totallyDisconnected 1 (by decide) CK
          exact Module.Finite.of_finite
      have h2 : Module.Finite ℤ (integralSingularHomology 1 (CKᶜ : Set K)) := by
        let K' : Set A := K \ connectedComponent a
        have hK'_clopen : IsClopen K' :=
          ⟨hK.isClosed.inter isOpen_connectedComponent.isClosed_compl,
            hK.isOpen.inter isClosed_connectedComponent.isOpen_compl⟩
        have hK'_sub : K' ⊆ ⋃ b ∈ s.erase a, connectedComponent b := by
          intro x ⟨hxK, hxna⟩
          obtain ⟨b, hbs, hxb⟩ := mem_iUnion₂.mp (hsub hxK)
          have hba : b ≠ a := fun h => hxna (h ▸ hxb)
          exact mem_iUnion₂.mpr ⟨b, Finset.mem_erase.mpr ⟨hba, hbs⟩, hxb⟩
        have hfg' := ih (s.erase a) K' (by rw [Finset.card_erase_of_mem ha, hcard]; omega) hK'_clopen hK'_sub
        let e : K' ≃ₜ (CKᶜ : Set K) :=
          { toFun := fun z => ⟨⟨z.val, z.property.1⟩, z.property.2⟩
            invFun := fun z => ⟨z.val.val, z.val.property, z.property⟩
            left_inv := fun _ => rfl
            right_inv := fun _ => rfl
            continuous_toFun := (continuous_subtype_val.subtype_mk _).subtype_mk _
            continuous_invFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _ }
        let eqv := integralSingularHomologyHomotopyEquiv 1 e.toHomotopyEquiv
        have := hfg'
        exact Module.Finite.equiv eqv
      exact module_finite_h1_of_clopen_split hCK_clopen h1 h2
  obtain ⟨s, hs⟩ := isCompact_univ.elim_finite_subcover (fun a : A => connectedComponent a)
    (fun _ => isOpen_connectedComponent) (fun x _ => mem_iUnion.mpr ⟨x, mem_connectedComponent⟩)
  have hfgU := hclopen_fg s.card s univ rfl isClopen_univ hs
  let e : (univ : Set A) ≃ₜ A := Homeomorph.Set.univ A
  let eqv := integralSingularHomologyHomotopyEquiv 1 e.toHomotopyEquiv
  have := hfgU
  exact Module.Finite.equiv eqv

variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] {U : Opens P}
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

/-- Every point in an open set `O ⊆ W U` lies in a simply connected open neighborhood `B ⊆ O`. -/
lemma exists_simplyConnected_open_sub_W {O : Set (W U)} (hO : IsOpen O) {w : W U} (hw : w ∈ O) :
    ∃ B : Set (W U), IsOpen B ∧ w ∈ B ∧ B ⊆ O ∧ SimplyConnectedSpace B := by
  let H := ModelProd Euclidean4 (EuclideanHalfSpace 1)
  let φ := chartAt H w
  have hwS : w ∈ φ.source := mem_chart_source H w
  have hImgOpen : IsOpen (φ.target ∩ φ.symm ⁻¹' O) :=
    φ.continuousOn_symm.isOpen_inter_preimage φ.open_target hO
  have hφw : φ w ∈ φ.target ∩ φ.symm ⁻¹' O :=
    ⟨φ.map_source hwS, by change φ.symm (φ w) ∈ O; rw [φ.left_inv hwS]; exact hw⟩
  obtain ⟨U1, U2, hU1, hU2, h1, h2, hprod⟩ := isOpen_prod_iff.mp hImgOpen (φ w).1 (φ w).2 hφw
  obtain ⟨ε1, hε1, hb1⟩ := Metric.isOpen_iff.mp hU1 (φ w).1 h1
  obtain ⟨G, hG, hg⟩ := (isOpen_induced_iff (f := (Subtype.val : EuclideanHalfSpace 1 → EuclideanSpace ℝ (Fin 1)))).mp hU2
  have h2G : (φ w).2.val ∈ G := by change (φ w).2 ∈ Subtype.val ⁻¹' G; rw [hg]; exact h2
  obtain ⟨ε2, hε2, hb2⟩ := Metric.isOpen_iff.mp hG (φ w).2.val h2G
  let V1 : Set Euclidean4 := ball (φ w).1 ε1
  let V2 : Set (EuclideanHalfSpace 1) := Subtype.val ⁻¹' ball (φ w).2.val ε2
  let V : Set H := V1 ×ˢ V2
  have hV_open : IsOpen V := isOpen_ball.prod (isOpen_ball.preimage continuous_subtype_val)
  have hV_sub : V ⊆ φ.target ∩ φ.symm ⁻¹' O := fun q ⟨hq1, hq2⟩ =>
    hprod ⟨hb1 hq1, by rw [← hg]; exact hb2 hq2⟩
  let B : Set (W U) := φ.source ∩ φ ⁻¹' V
  have hB_open : IsOpen B := φ.isOpen_inter_preimage hV_open
  have hwB : w ∈ B := ⟨hwS, mem_ball_self hε1, mem_ball_self hε2⟩
  have hBO : B ⊆ O := fun y ⟨hyS, hyV⟩ => by
    have hmem := (hV_sub hyV).2
    change φ.symm (φ y) ∈ O at hmem; rwa [φ.left_inv hyS] at hmem
  let e1 : B ≃ₜ V :=
    { toFun := fun y => ⟨φ y.val, y.property.2⟩
      invFun := fun y => ⟨φ.symm y.val, φ.map_target (hV_sub y.property).1, by
        change φ (φ.symm y.val) ∈ V; rw [φ.right_inv (hV_sub y.property).1]; exact y.property⟩
      left_inv := fun y => Subtype.ext (φ.left_inv y.property.1)
      right_inv := fun y => Subtype.ext (φ.right_inv (hV_sub y.property).1)
      continuous_toFun := (φ.continuousOn.comp_continuous continuous_subtype_val (fun y => y.property.1)).subtype_mk _
      continuous_invFun := (φ.symm.continuousOn.comp_continuous continuous_subtype_val
        (fun y => (hV_sub y.property).1)).subtype_mk _ }
  let hs : Set (EuclideanSpace ℝ (Fin 1)) := {z | 0 ≤ z 0}
  let e2 : V ≃ₜ (V1 ×ˢ (hs ∩ ball (φ w).2.val ε2) : Set (Euclidean4 × EuclideanSpace ℝ (Fin 1))) :=
    { toFun := fun y => ⟨(y.val.1, y.val.2.val), y.property.1, y.val.2.property, y.property.2⟩
      invFun := fun y => ⟨(y.val.1, ⟨y.val.2, y.property.2.1⟩), y.property.1, y.property.2.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      continuous_toFun := ((continuous_fst.comp continuous_subtype_val).prodMk
        (continuous_subtype_val.comp (continuous_snd.comp continuous_subtype_val))).subtype_mk _
      continuous_invFun := ((continuous_fst.comp continuous_subtype_val).prodMk
        ((continuous_snd.comp continuous_subtype_val).subtype_mk _)).subtype_mk _ }
  have hcv : Convex ℝ (V1 ×ˢ (hs ∩ ball (φ w).2.val ε2)) :=
    (convex_ball _ _).prod (EuclideanHalfSpace.convex.inter (convex_ball _ _))
  let : ContractibleSpace (V1 ×ˢ (hs ∩ ball (φ w).2.val ε2) : Set (Euclidean4 × EuclideanSpace ℝ (Fin 1))) :=
    hcv.contractibleSpace ⟨((φ w).1, (φ w).2.val), mem_ball_self hε1, (φ w).2.property, mem_ball_self hε2⟩
  let : ContractibleSpace B := (e1.trans e2).contractibleSpace
  exact ⟨B, hB_open, hwB, hBO, inferInstance⟩

/-- MASTER-FRAME LEAF `I4CompactH1FG U` PROVED UNCONDITIONALLY (zero open hypotheses). -/
theorem i4CompactH1FG_holds : I4CompactH1FG U := by
  intro X N hK
  have hEq : compactCompl X = {x | N.ρ x ≤ N.c} := neat_closure_compl_eq N
  have hNneg : NeatFrontier U (compactCompl X) := hEq ▸ negNeat N
  let : CompactSpace (compactCompl X) := isCompact_iff_compactSpace.mp hK
  let : LocallyPathConnectedSpace (compactCompl X) := H1I2.neat_locallyPathConnected hNneg
  apply module_finite_h1_of_compact_lpc_slsc
  intro a
  obtain ⟨O, hO, haO, r, hr_cont, hr_fix⟩ := H1I2.neat_hasLocalRetraction hNneg a
  obtain ⟨B, hB_open, haB, hBO, hB_sc⟩ := exists_simplyConnected_open_sub_W hO haO
  refine ⟨Subtype.val ⁻¹' B, hB_open.preimage continuous_subtype_val, haB, ?_⟩
  intro x y p q hp hq
  have hxB : x.val ∈ B := hp ⟨0, p.source⟩
  have hyB : y.val ∈ B := hp ⟨1, p.target⟩
  let pB : Path (⟨x.val, hxB⟩ : B) ⟨y.val, hyB⟩ :=
    ⟨⟨fun t => ⟨(p t).val, hp (mem_range_self t)⟩,
      (continuous_subtype_val.comp p.continuous).subtype_mk _⟩,
      Subtype.ext (congrArg (fun z : compactCompl X => z.val) p.source),
      Subtype.ext (congrArg (fun z : compactCompl X => z.val) p.target)⟩
  let qB : Path (⟨x.val, hxB⟩ : B) ⟨y.val, hyB⟩ :=
    ⟨⟨fun t => ⟨(q t).val, hq (mem_range_self t)⟩,
      (continuous_subtype_val.comp q.continuous).subtype_mk _⟩,
      Subtype.ext (congrArg (fun z : compactCompl X => z.val) q.source),
      Subtype.ext (congrArg (fun z : compactCompl X => z.val) q.target)⟩
  let f : C(B, compactCompl X) := ⟨fun b => r ⟨b.val, hBO b.property⟩,
    hr_cont.comp (continuous_subtype_val.subtype_mk _)⟩
  have hfx : f ⟨x.val, hxB⟩ = x := Subtype.ext (hr_fix ⟨x.val, hBO hxB⟩ x.property)
  have hfy : f ⟨y.val, hyB⟩ = y := Subtype.ext (hr_fix ⟨y.val, hBO hyB⟩ y.property)
  have hH := ((SimplyConnectedSpace.paths_homotopic pB qB).map f).pathCast hfx.symm hfy.symm
  have hfp : (pB.map f.continuous).cast hfx.symm hfy.symm = p :=
    Path.ext (funext fun t => Subtype.ext (hr_fix ⟨(p t).val, hBO (hp (mem_range_self t))⟩ (p t).property))
  have hfq : (qB.map f.continuous).cast hfx.symm hfy.symm = q :=
    Path.ext (funext fun t => Subtype.ext (hr_fix ⟨(q t).val, hBO (hq (mem_range_self t))⟩ (q t).property))
  exact hfp ▸ hfq ▸ hH

/-- ALL OF I4a (`H₂(X, ∂⁻_n X; ℤ)` finitely generated over `ℤ`) PROVED UNCONDITIONALLY. -/
theorem i4FiniteGenH2_holds (R : OriginalRealization U) : I4FiniteGenH2 R :=
  i4FiniteGenH2_of_compactH1FG R i4CompactH1FG_holds

end Poincare4D.H1.Handle.I4C
