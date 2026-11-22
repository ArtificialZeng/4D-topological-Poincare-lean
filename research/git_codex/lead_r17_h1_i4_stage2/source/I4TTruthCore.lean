import I4TConnecting
import I4CTraceH1Single
import I3CMixedObstruction
import I4CSubExcision

/-!
# LEAD-R17-H1-I4S2 (Continuation 2): Core truth audit facts (`I4TTruthCore`)
1. `no_mixed_handleSiteR2`, `handleSiteR2_placement_cases`: NO `.mixed` `HandleSiteR2` exists.
2. `interiorKillable_connecting_eq_zero`, `controlled_step_forces_connecting_zero_uncond`:
   proves Session 1's uncompiled `hKill` unconditionally.
3. `h1_corner_surj_side`: `H₁(frontier X ∩ V_s) → H₁(X ∩ V_s)` is surjective on every compact neat tail.
-/
noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
open Set Function Topology TopologicalSpace Metric ContinuousMap CategoryTheory
open scoped Manifold ContDiff Classical unitInterval
namespace Poincare4D.H1.Handle.I4T
open Poincare4D.H1 Poincare4D.H1.Handle I4C I4S I3C
open Section10Skeleton OriginalCountableMorseDecomposition ProperCobordism
open DifferentialGeometry.Topology NativeComparisonTransport
variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ, Euclidean4) ∞ P] {U : Opens P}
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

/-- Congruence for `integralRelativeHomologyMap` avoiding definitional unfolding. -/
theorem integralRelativeHomologyMap_congr {A B : Type} [TopologicalSpace A] [TopologicalSpace B]
    {S : Set A} {T : Set B} (k : ℕ) {f g : C(A, B)} (hf : MapsTo f S T) (hg : MapsTo g S T)
    (h : f = g) : integralRelativeHomologyMap k f hf = integralRelativeHomologyMap k g hg := by
  subst h; rfl

/-! ## 1. `.mixed` sites in `HandleSiteR2` are uninhabited (Route B via `.mixed` is closed) -/

theorem no_mixed_handleSiteR2 {X : Set (W U)} {N : NeatFrontier U X} {mode : Mode}
    (S : HandleSiteR2 X N mode) (s : Side) : S.placement ≠ .mixed s :=
  mixed_handleSiteR2_impossible S s

theorem handleSiteR2_placement_cases {X : Set (W U)} {N : NeatFrontier U X} {mode : Mode}
    (S : HandleSiteR2 X N mode) :
    S.placement = .interior ∨ ∃ s : Side, S.placement = .half s := by
  cases hp : S.placement with
  | interior => exact Or.inl rfl
  | half s => exact Or.inr ⟨s, rfl⟩
  | mixed s => exact False.elim (mixed_handleSiteR2_impossible S s hp)

/-! ## 2. Unconditional proof of Session 1's uncompiled premise `hKill` -/

/-- Any class killed by a single interior site with `closure O ⊆ interiorStratum U` lies in
`range (H₂(X, Fr X) → H₂(X, ∂⁻X)) = ker (minusConnecting n X)`. -/
theorem interior_kill_mem_range_frontier (n : ℕ) {X : Set (W U)} (N : NeatFrontier U X)
    {S : Fin 1 → HandleSiteR2 X N .subtract} (hp : (S 0).placement = .interior)
    {O : Set (W U)} (hO_cl : closure O ⊆ interiorStratum U)
    (Res : HandleResultR2 X N .subtract S O)
    {g : integralRelativeHomology 2 (minusBoundary n X)}
    (hkill : integralRelativeHomologyMap 2 (ContinuousMap.id X)
      (subset_minusBoundary_traceMinus n Res.nested) g = 0) :
    minusConnecting n X g = 0 := by
  have hX : IsClosed X := neat_isClosed N
  let s := minusSide n
  let T : Set (W U) := trace .subtract X Res.tail
  let B : Set (W U) := X ∩ sideSet U s
  let D : Set (W U) := (S 0).disk
  let F : Set (W U) := frontier X
  let M : Set (W U) := F ∪ B
  let K : Set (W U) := (F ∪ D) ∪ B
  have hT_cl : IsClosed T := hX.inter isOpen_interior.isClosed_compl
  have hB_cl : IsClosed B := hX.inter (isClosed_sideSet_uncond s)
  have hD_cl : IsClosed D := by
    have hdom : coreDom (S 0).placement (S 0).k = closedBall (0 : Disk (S 0).k) 1 := by rw [hp]; rfl
    change IsClosed ((S 0).core '' coreDom (S 0).placement (S 0).k); rw [hdom]
    exact ((isCompact_closedBall (0 : Disk (S 0).k) 1).image (S 0).smooth.continuous).isClosed
  have hD_int : D ⊆ interiorStratum U := by
    have hst := (S 0).in_stratum
    change (S 0).core '' coreDom (S 0).placement (S 0).k ⊆ _
    rw [hp] at hst ⊢; exact hst
  have hDB : Disjoint D B := disjoint_left.mpr fun _ hD hB =>
    (sideSet_disjoint_interiorStratum s).le_bot ⟨hB.2, hD_int hD⟩
  have hTB_F : T ∩ B ⊆ F := fun x ⟨hxT, hxX, hxs⟩ => by
    change x ∈ frontier X; rw [hX.frontier_eq]; refine ⟨hxX, fun hxInt => hxT.2 ?_⟩
    have hxO : x ∈ (closure O)ᶜ := fun hcl =>
      (sideSet_disjoint_interiorStratum s).le_bot ⟨hxs, hO_cl hcl⟩
    refine mem_interior.mpr ⟨interior X ∩ (closure O)ᶜ, fun y ⟨hyi, hyc⟩ => ?_,
      isOpen_interior.inter isClosed_closure.isOpen_compl, ⟨hxInt, hxO⟩⟩
    have hy : y ∈ X \ O := ⟨interior_subset hyi, fun ho => hyc (subset_closure ho)⟩
    rw [← Res.outside] at hy; exact hy.1
  have hRet_T : SetRetract T (F ∪ D) := by
    obtain ⟨hsub, H, h0, hT, h1, hfix, -, -⟩ := Res.retract_core
    have hu : (⋃ i : Fin 1, (S i).disk) = D := by
      ext w; simp only [mem_iUnion]
      exact ⟨fun ⟨i, hi⟩ => by rw [Subsingleton.elim i 0] at hi; exact hi, fun h => ⟨0, h⟩⟩
    rw [hu] at hsub h1 hfix
    exact ⟨hsub, ⟨fun p => ⟨H p, hT p.1 p.2⟩, H.continuous.subtype_mk _⟩,
      fun x => Subtype.ext (h0 x), fun x => h1 x, fun t x hx => Subtype.ext (hfix t x hx)⟩
  have hRet_U : SetRetract (T ∪ B) K :=
    setRetract_union_closed hT_cl hB_cl (hTB_F.trans subset_union_left) hRet_T
  have hex_mid : Function.Exact
      (integralRelativeHomologyMap 2 (singularSubspaceInclusion (traceMinus n X Res.tail))
        (mapsTo_subOfSubset (minusBoundary n X) (traceMinus n X Res.tail)))
      (integralRelativeHomologyMap 2 (ContinuousMap.id X)
        (subset_minusBoundary_traceMinus n Res.nested)) :=
    (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).mp
      ((integralTripleShortComplex_shortExact (minusBoundary n X) (traceMinus n X Res.tail)
        (subset_minusBoundary_traceMinus n Res.nested)).homology_exact₂ 2)
  obtain ⟨u, hu⟩ := (hex_mid g).mp hkill
  obtain ⟨hKT, Hret, h0, h1, hfix⟩ := hRet_U
  let iKM : C(K, (T ∪ B : Set (W U))) := ⟨fun z => ⟨z.val, hKT z.property⟩, continuous_subtype_val.subtype_mk _⟩
  let rKM : C((T ∪ B : Set (W U)), K) := ⟨fun t => ⟨(Hret (1, t)).val, h1 t⟩,
    (continuous_subtype_val.comp (Hret.continuous.comp (continuous_const.prodMk continuous_id))).subtype_mk _⟩
  have hrKM : rKM.comp iKM = ContinuousMap.id K := ContinuousMap.ext fun x =>
    Subtype.ext (congrArg (fun z : (T ∪ B : Set (W U)) => z.val) (hfix 1 (iKM x) x.property))
  let hHomKM : ContinuousMap.Homotopy (ContinuousMap.id (T ∪ B : Set (W U))) (iKM.comp rKM) :=
    { toFun := Hret, continuous_toFun := Hret.continuous, map_zero_left := h0, map_one_left := fun _ => rfl }
  let eKM : K ≃ₕ (T ∪ B : Set (W U)) := ⟨iKM, rKM, by rw [hrKM], ⟨hHomKM.symm⟩⟩
  let eTU : (T ∪ B : Set (W U)) ≃ₜ (traceMinus n X Res.tail : Set X) :=
    { toFun := fun w => ⟨⟨w.val, w.property.elim (fun ht => ht.1) (fun hb => hb.1)⟩, w.property⟩
      invFun := fun z => ⟨z.val.val, z.property⟩
      left_inv := fun _ => rfl, right_inv := fun _ => rfl
      continuous_toFun := (continuous_subtype_val.subtype_mk _).subtype_mk _
      continuous_invFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _ }
  let eTUc : C((T ∪ B : Set (W U)), traceMinus n X Res.tail) := ⟨eTU, eTU.continuous⟩
  let fKTr : C(K, traceMinus n X Res.tail) := eTUc.comp iKM
  let MK : Set K := {z : K | z.val ∈ M}
  have hmKTr : MapsTo fKTr MK (subOfSubset (minusBoundary n X) (traceMinus n X Res.tail)) :=
    fun _ hz => hz
  let eMK : MK ≃ₜ subOfSubset (minusBoundary n X) (traceMinus n X Res.tail) :=
    { toFun := fun z => ⟨fKTr z.val, hmKTr z.property⟩
      invFun := fun z => ⟨⟨z.val.val.val, z.property.elim (fun hf => Or.inl (Or.inl hf)) Or.inr⟩, z.property⟩
      left_inv := fun _ => rfl, right_inv := fun _ => rfl
      continuous_toFun := (fKTr.continuous.comp continuous_subtype_val).subtype_mk _
      continuous_invFun := ((continuous_subtype_val.comp (continuous_subtype_val.comp continuous_subtype_val)).subtype_mk _).subtype_mk _ }
  have hbijKTr : Bijective (integralRelativeHomologyMap 2 fKTr hmKTr) :=
    integralRelativeHomologyMap_bijective_of_homotopyEquiv fKTr hmKTr
      ⟨eKM.trans eTU.toHomotopyEquiv, ContinuousMap.ext fun _ => rfl⟩
      ⟨eMK.toHomotopyEquiv, ContinuousMap.ext fun _ => rfl⟩ 2
  let FD_K : Set K := {z : K | z.val ∈ F ∪ D}
  have hcov : interior FD_K ∪ interior MK = univ := by
    apply eq_univ_of_forall; intro z
    by_cases hzB : z.val ∈ B
    · right
      have hsub : {w : K | w.val ∉ D} ⊆ MK := fun w hw => by
        rcases w.property with (hf | hd) | hb
        · exact Or.inl hf
        · exact False.elim (hw hd)
        · exact Or.inr hb
      exact interior_maximal hsub (hD_cl.isOpen_compl.preimage continuous_subtype_val)
        (fun hd => hDB.le_bot ⟨hd, hzB⟩)
    · left
      have hsub : {w : K | w.val ∉ B} ⊆ FD_K := fun w hw => w.property.resolve_right hw
      exact interior_maximal hsub (hB_cl.isOpen_compl.preimage continuous_subtype_val) hzB
  let hmExc : MapsTo (singularSubspaceInclusion FD_K) {z : FD_K | z.val ∈ MK} MK := fun _ hz => hz
  have hbijExc : Bijective (integralRelativeHomologyMap 2 (singularSubspaceInclusion FD_K) hmExc) :=
    integralRelativeHomologyMap_bijective_of_interior_cover FD_K MK hcov 2
  obtain ⟨vK, hvK⟩ := hbijKTr.2 u
  obtain ⟨vFD, hvFD⟩ := hbijExc.2 vK
  have hFD_X : ∀ z : FD_K, z.val.val ∈ X := fun z =>
    z.property.elim (fun hf => hX.frontier_subset hf) (fun hd => (Res.retract_core.1 (Or.inr (mem_iUnion.mpr ⟨0, hd⟩))).1)
  let jFDX : C(FD_K, X) := ⟨fun z => ⟨z.val.val, hFD_X z⟩, (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _⟩
  have hmFD : MapsTo jFDX {z : FD_K | z.val ∈ MK} (frontierIn X) := by
    rintro z (hf | hb)
    · exact hf
    · exact z.property.elim (fun hf => hf) (fun hd => False.elim (hDB.le_bot ⟨hd, hb⟩))
  let b := integralRelativeHomologyMap 2 jFDX hmFD vFD
  have hFM : MapsTo (ContinuousMap.id X) (frontierIn X) (minusBoundary n X) :=
    frontierIn_subset_minusBoundary n X
  have hgb : integralRelativeHomologyMap 2 (ContinuousMap.id X) hFM b = g := by
    have hcomp : (integralRelativeHomologyMap 2 (ContinuousMap.id X) hFM).comp
        (integralRelativeHomologyMap 2 jFDX hmFD) =
      (integralRelativeHomologyMap 2 (singularSubspaceInclusion (traceMinus n X Res.tail))
        (mapsTo_subOfSubset (minusBoundary n X) (traceMinus n X Res.tail))).comp
        ((integralRelativeHomologyMap 2 fKTr hmKTr).comp
          (integralRelativeHomologyMap 2 (singularSubspaceInclusion FD_K) hmExc)) := by
      rw [← integralRelativeHomologyMap_comp, ← integralRelativeHomologyMap_comp, ← integralRelativeHomologyMap_comp]
      exact integralRelativeHomologyMap_congr 2 _ _ (ContinuousMap.ext fun _ => rfl)
    have h := LinearMap.congr_fun hcomp vFD
    change integralRelativeHomologyMap 2 (ContinuousMap.id X) hFM b =
      integralRelativeHomologyMap 2 (singularSubspaceInclusion (traceMinus n X Res.tail))
        (mapsTo_subOfSubset (minusBoundary n X) (traceMinus n X Res.tail))
        (integralRelativeHomologyMap 2 fKTr hmKTr
          (integralRelativeHomologyMap 2 (singularSubspaceInclusion FD_K) hmExc vFD)) at h
    rw [h, hvFD, hvK]; exact hu
  have hmem : g ∈ LinearMap.ker (minusConnecting n X) := by
    rw [← range_frontier_eq_ker n X]
    exact ⟨b, hgb⟩
  exact hmem

/-- Unconditional version of `hKill`: every `InteriorKillable` class lies in `ker (minusConnecting n X)`. -/
theorem interiorKillable_connecting_eq_zero (R : OriginalRealization U) {m n b₂ : ℕ}
    {X : Set (W U)} (N : NeatFrontier U X) {g : integralRelativeHomology 2 (minusBoundary n X)}
    (hK : InteriorKillable R m n b₂ X N g) : minusConnecting n X g = 0 := by
  obtain ⟨S, -, hp, O, hO, hSO, hCl, hRes⟩ := hK
  have hdisj : Pairwise (fun i i' : Fin 1 => Disjoint (S i).disk (S i').disk) :=
    fun i j h => False.elim (h (Subsingleton.elim i j))
  obtain ⟨Res⟩ := handleNeatTargetR2_holds .subtract X N 1 S hdisj O hO
    (fun i => Subsingleton.elim i 0 ▸ hSO)
  exact interior_kill_mem_range_frontier n N hp (hCl.trans inter_subset_right) Res (hRes Res).1

/-- Removes Session 1's uncompiled `hKill` hypothesis from `I4TConnecting.controlled_step_forces_connecting_zero`. -/
theorem controlled_step_forces_connecting_zero_uncond (R : OriginalRealization U)
    (hStep : I4Stage2ControlledGeneratorStep R) {m n b₂ : ℕ} (hn : 0 < n)
    {X : Set (W U)} (N : NeatFrontier U X) (hX : IsClosed X)
    (hAbove : X ⊆ {x | R.inputs.level m < R.function x}) (hInv : InvUpTo 3 n X)
    (hMeet : ComponentsMeetFrontier U (minusSide n) X)
    (hFront : FrontierComponentsMeetSide U (minusSide n) X)
    (hState : Stage2BandState R m n b₂ X)
    (hNZ : ¬ Subsingleton (integralRelativeHomology 2 (minusBoundary n X)))
    {r : ℕ} (hGen : H2GenBound n r X) :
    minusConnecting n X = 0 :=
  controlled_step_forces_connecting_zero R hStep hn N hX hAbove hInv hMeet hFront hState hNZ hGen
    (fun _ => interiorKillable_connecting_eq_zero R N)

/-! ## 3. Contractibility of `sideSet U s` forces `H₁(Fr X ∩ V_s) ↠ H₁(X ∩ V_s)` -/

/-- For EVERY `OriginalRealization U` and compact neat tail `X`, `H₁(Fr X ∩ V_s) → H₁(X ∩ V_s)`
is surjective (because `V_s` is contractible, so `H₁(V_s) = 0`). -/
theorem h1_corner_surj_side (R : OriginalRealization U) (n : ℕ)
    {X : Set (W U)} (N : NeatFrontier U X) (hfr : IsCompact (frontier X)) :
    let s := minusSide n
    let XV : Set (sideSet U s : Set (W U)) := {v | v.val ∈ X}
    let CV : Set XV := {v | v.val.val ∈ frontier X}
    Surjective (integralSingularHomologyMap 1 (singularSubspaceInclusion CV)) := by
  intro s XV CV
  let V := (sideSet U s : Set (W U))
  let KV : Set V := {v | v.val ∈ closure Xᶜ}
  have hm : MapsTo (singularSubspaceInclusion XV) CV KV := fun v hv =>
    (frontier_eq_closure_inter_closure.subset hv).2
  -- Collar excision `(XV, CV) ↪ (V, KV)` on `H₁`
  obtain ⟨B⟩ := exists_frontierCollarBuffer X N hfr
  let Vbuf : Set V := {v | v.val ∈ B.U_buf}
  let A₁ : Set XV := {x | x.val.val ∈ B.U_buf}
  have hm₁ : MapsTo (ContinuousMap.id XV) CV A₁ := fun x hx =>
    B.compl_subset_buf (frontier_eq_closure_inter_closure.subset hx).2
  have hm₂ : MapsTo (singularSubspaceInclusion XV) A₁ Vbuf := fun _ hx => hx
  have hm₃ : MapsTo (ContinuousMap.id V) KV Vbuf := fun _ hx => B.compl_subset_buf hx
  have hsq : integralRelativeHomologyMap 1 (ContinuousMap.id V) hm₃ ∘
      integralRelativeHomologyMap 1 (singularSubspaceInclusion XV) hm =
      integralRelativeHomologyMap 1 (singularSubspaceInclusion XV) hm₂ ∘
      integralRelativeHomologyMap 1 (ContinuousMap.id XV) hm₁ := by
    ext a
    change (integralRelativeHomologyMap 1 (ContinuousMap.id V) hm₃).comp
        (integralRelativeHomologyMap 1 (singularSubspaceInclusion XV) hm) a =
      (integralRelativeHomologyMap 1 (singularSubspaceInclusion XV) hm₂).comp
        (integralRelativeHomologyMap 1 (ContinuousMap.id XV) hm₁) a
    rw [← integralRelativeHomologyMap_comp, ← integralRelativeHomologyMap_comp]
    exact LinearMap.congr_fun (integralRelativeHomologyMap_congr 1 _ _ (ContinuousMap.ext fun _ => rfl)) a
  let HV : C(unitInterval × V, V) :=
    ⟨fun q => ⟨B.H (q.1, q.2.val), (B.H_strata q.1 q.2.val s).mpr q.2.property⟩,
      (B.H.continuous.comp (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))).subtype_mk _⟩
  let HXV : C(unitInterval × XV, XV) :=
    ⟨fun q => ⟨HV (q.1, q.2.val), B.H_preserves_tail q.1 q.2.val.val q.2.property⟩,
      (HV.continuous.comp (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))).subtype_mk _⟩
  have h1 : Bijective (integralRelativeHomologyMap 1 (ContinuousMap.id XV) hm₁) := by
    apply integralRelativeHomologyMap_bijective_of_homotopyEquiv (ContinuousMap.id XV) hm₁
      (homotopyEquiv_id_witness XV)
    exact homotopyEquiv_of_global_homotopy hm₁ HXV (fun x => Subtype.ext (Subtype.ext (B.H_zero _)))
      (fun t x hx => by
        change B.H (t, x.val.val) ∈ frontier X
        rw [B.H_fix_compl t _ (frontier_eq_closure_inter_closure.subset hx).2]; exact hx)
      (fun t x hx => B.H_preserves_buf t _ hx)
      (fun x hx => B.H_one_tail_buf _ ⟨x.property, hx⟩)
  have h2 : Bijective (integralRelativeHomologyMap 1 (singularSubspaceInclusion XV) hm₂) := by
    apply integralRelativeHomologyMap_bijective_of_interior_cover XV Vbuf _ 1
    ext v; simp only [mem_union, mem_univ, iff_true]
    by_cases hv : v.val ∈ interior X
    · have hsub : {w : V | w.val ∈ interior X} ⊆ XV := fun w hw => interior_subset (s := X) hw
      exact Or.inl (interior_maximal hsub (isOpen_interior.preimage continuous_subtype_val) hv)
    · exact Or.inr (interior_maximal Subset.rfl (B.isOpen_buf.preimage continuous_subtype_val)
        (B.compl_subset_buf (by rw [closure_compl]; exact hv)))
  have h3 : Bijective (integralRelativeHomologyMap 1 (ContinuousMap.id V) hm₃) := by
    apply integralRelativeHomologyMap_bijective_of_homotopyEquiv (ContinuousMap.id V) hm₃
      (homotopyEquiv_id_witness V)
    exact homotopyEquiv_of_global_homotopy hm₃ HV (fun v => Subtype.ext (B.H_zero _))
      (fun t v hv => by change B.H (t, v.val) ∈ closure Xᶜ; rw [B.H_fix_compl t _ hv]; exact hv)
      (fun t v hv => B.H_preserves_buf t _ hv)
      (fun v hv => B.H_one_buf _ hv)
  have hExc : Bijective (integralRelativeHomologyMap 1 (singularSubspaceInclusion XV) hm) :=
    bijective_of_comp_eq_comp hsq h1 h2 h3
  obtain ⟨eV, -⟩ := sideSet_homotopyEquiv R s
  let : ContractibleSpace (W U) := R.contractible
  have hH1W : Subsingleton (integralSingularHomology 1 (W U)) :=
    integralSingularHomology_subsingleton_of_contractible 1 (by decide) (W U)
  have hH1V : Subsingleton (integralSingularHomology 1 V) :=
    (integralSingularHomologyHomotopyEquiv 1 eV).injective.subsingleton
  have hdV_inj : Injective (integralRelativeConnecting 0 KV) :=
    (injective_iff_map_eq_zero _).mpr fun y hy => by
      obtain ⟨z, hz⟩ := (integralRelative_exact_relative 0 KV y).mp hy
      rw [hH1V.allEq z 0, map_zero] at hz; exact hz.symm
  have hdXV_inj : Injective (integralRelativeConnecting 0 CV) :=
    (injective_iff_map_eq_zero _).mpr fun y hy => by
      apply hExc.1; rw [map_zero]; apply hdV_inj; rw [map_zero]
      have hnat := LinearMap.congr_fun (integralRelativeConnecting_natural 0 (singularSubspaceInclusion XV) hm) y
      simp only [LinearMap.comp_apply] at hnat
      rw [← hnat, hy, map_zero]
  intro a
  have h0 : integralAbsoluteToRelative 1 CV a = 0 := by
    apply hdXV_inj; rw [map_zero]
    exact (integralRelative_exact_relative 0 CV _).mpr ⟨a, rfl⟩
  exact (integralRelative_exact_absolute 1 CV a).mp h0

end Poincare4D.H1.Handle.I4T
