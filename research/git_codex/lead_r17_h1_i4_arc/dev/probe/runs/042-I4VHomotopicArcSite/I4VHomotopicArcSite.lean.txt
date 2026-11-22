import I4VEndConnHomotopy
import ARCAssembly

/-!
# Strengthened Homotopy-Retaining Arc-Site Supplier (`I4VHomotopicArcSite`)

Rule 3.4 strengthened supplier replacing opaque `H1I2.arcSiteLeaf_holds` when homotopy class must be
preserved. Proves UNCONDITIONALLY (zero recursive defs, standard axioms only):
1. `handleSite_of_connector_homotopic`: assembles `K : Connector D` via `Assembly.joined K` into
   `HandleSiteR2 X N .attach` with `k = 1` and proves its core path is path-homotopic in `Dom N A`
   to `(seedPathDom N A D.seed).trans (connectorPathDom N A K)`.
2. `homotopic_arcSite_holds`: for EVERY `X`, `N : NeatFrontier U X`, and `A : ArcRequest X`, produces
   a smooth embedded transverse `S : HandleSiteR2 X N .attach` (`S.k = 1`, `S.placement = A.placement`,
   `S.disk ⊆ A.support`, `S.core left = A.source`, `S.core right = A.target`) whose core curve is
   path-homotopic rel endpoints in `Dom N A` to `liftedRequestPathDom N A`.
3. `singleHalfOneSite_homotopic_of_arcRequest`: complement dual giving `S : HandleSiteR2 X N .subtract`
   (`S.placement = .half s`, `S.k = 1`, `S.disk ⊆ A.support`) together with a path in `S.disk` from
   `A.source` to `A.target` path-homotopic rel endpoints to `A.path` inside `X ∩ sideSet U s ∩ A.support`.
-/
noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
open Set Function Topology TopologicalSpace Metric ContinuousMap
open scoped Manifold ContDiff Classical unitInterval

namespace Poincare4D.H1.Handle.I4V
open Poincare4D Poincare4D.H1 Poincare4D.H1.Handle Poincare4D.H1.Handle.I4C
open Poincare4D.H1.Handle.I4U Poincare4D.H1.Handle.H1I2 Poincare4D.H1.Handle.H1I2.ARCTransport
open Poincare4D.H1.Handle.H1I2.ARCTransport.Assembly
open Section10Skeleton OriginalCountableMorseDecomposition ProperCobordism
open DifferentialGeometry.Topology NativeComparisonTransport

variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ, Euclidean4) ∞ P] {U : Opens P}
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

private theorem left_param {a : ℝ} (ha : 0 < a) (x : Disk 1) :
    line (stretch 0 a (unitTime x)) = left + a⁻¹ • (x - left) := by
  apply coord_injective
  simp only [coord_line, map_add, map_sub, map_smul, coord_left, smul_eq_mul]
  rw [unitTime_eq]; unfold stretch; field_simp [ha.ne']; ring

private theorem right_param {a : ℝ} (ha : a < 1) (x : Disk 1) :
    line (stretch a 1 (unitTime x)) = right + (1 - a)⁻¹ • (x - right) := by
  apply coord_injective
  simp only [coord_line, map_add, map_sub, map_smul, coord_right, smul_eq_mul]
  rw [unitTime_eq]; unfold stretch; field_simp [(sub_pos.mpr ha).ne']; ring

private theorem trans_dilation {x : Disk 1} {f g : Disk 1 → ℝ} {s : ℝ}
    (hs : 0 < s) (hf : DifferentiableAt ℝ f x)
    (heq : g =ᶠ[𝓝 x] f ∘ (fun y => x + s • (y - x)))
    (htrans : Transverse .attach f x) : Transverse .attach g x := by
  let p : Disk 1 → Disk 1 := fun y => x + s • (y - x)
  have hp : HasFDerivAt p (s • ContinuousLinearMap.id ℝ (Disk 1)) x :=
    (((hasFDerivAt_id x).sub_const x).const_smul s).const_add x
  have hfd : HasFDerivAt f (fderiv ℝ f x) (p x) := (by simp [p] : p x = x).symm ▸ hf.hasFDerivAt
  change 0 < fderiv ℝ g x x; change 0 < fderiv ℝ f x x at htrans
  rw [heq.fderiv_eq, (hfd.comp x hp).fderiv]; simpa using mul_pos hs htrans

theorem handleSite_of_connector_homotopic {X : Set (W U)} (N : NeatFrontier U X) (A : ArcRequest X)
    (C : TargetCollar N A) (D : Prepared N A C) (K : Connector D) :
    ∃ (S : HandleSiteR2 X N .attach),
      S.k = 1 ∧ S.placement = A.placement ∧ S.disk ⊆ A.support ∧
      ∃ (c : Path (requestSourceDom N A) (requestTargetDom N A)),
        (∀ t, (c t).val.val ∈ S.disk) ∧
        Path.Homotopic c ((seedPathDom N A D.seed).trans (connectorPathDom N A K)) := by
  let f : Disk 1 → W U := realAmbient (joined K) ∘ unitTime
  let a := joinTime K
  have ha : 0 < a := joinTime_pos K
  have ha' : a < 1 := joinTime_lt_one K
  have hs : ContMDiff 𝓘(ℝ, Disk 1) 𝓘(ℝ) ∞ unitTime := affine_smooth _ _
  obtain ⟨hsmooth, himm⟩ := joined_regular K
  have hL_germ : f =ᶠ[𝓝 left] ambient D.seed.core ∘ (fun x => left + a⁻¹ • (x - left)) := by
    filter_upwards [hs.continuous.continuousAt.preimage_mem_nhds (by rw [unitTime_left]; exact Iio_mem_nhds ha)] with x hx
    change (joined K (unitTime x)).val = (D.seed.core (left + a⁻¹ • (x - left))).val
    rw [joined_left K (le_of_lt hx)]; change (D.seed.core (line (stretch 0 a (unitTime x)))).val = _; rw [left_param ha]
  have hR_germ : f =ᶠ[𝓝 right] ambient K.core ∘ (fun x => right + (1 - a)⁻¹ • (x - right)) := by
    filter_upwards [hs.continuous.continuousAt.preimage_mem_nhds (by rw [unitTime_right]; exact Ioi_mem_nhds ha')] with x hx
    change (joined K (unitTime x)).val = (K.core (right + (1 - a)⁻¹ • (x - right))).val
    rw [joined_right K hx]; change (K.core (line (stretch a 1 (unitTime x)))).val = _; rw [right_param ha']
  have hleft : f left = A.source := by
    simpa [f, ambient, Function.comp_def] using hL_germ.self_of_nhds.trans (by simpa using D.seed.start)
  have hright : f right = A.target := by
    simpa [f, ambient, Function.comp_def] using hR_germ.self_of_nhds.trans (by simpa using K.finish)
  have hstr : CoreStratum A.placement f := by
    have h0 : f '' coreDom A.placement 1 ⊆ arcStratum U A.placement := by rintro _ ⟨x, _, rfl⟩; exact (joined K (unitTime x)).property
    cases hp : A.placement with
    | interior => simpa only [hp, CoreStratum, arcStratum] using h0
    | half s => simpa only [hp, CoreStratum, arcStratum] using h0
    | mixed s => exact (A.not_mixed s hp).elim
  have hatt_eq : f '' attachArc A.placement 1 = {A.source, A.target} := by
    rw [attachArc_eq, image_insert_eq, image_singleton, hleft, hright]
  have hside : f '' (coreDom A.placement 1 \ attachArc A.placement 1) ⊆ Xᶜ := by
    rintro _ ⟨x, ⟨hx, hxnot⟩, rfl⟩
    have hu := unitTime_mem A hx; change ¬ f x ∈ X
    by_cases hxa : unitTime x ≤ a
    · let t := line (stretch 0 a (unitTime x))
      have hne : t ≠ left := fun h => hxnot (by
        have hxleft : x = left := unitTime_injective (((stretch_injective ha) (line_injective (by simpa [t] using h))).trans unitTime_left.symm)
        rw [attachArc_eq, hxleft]; exact mem_insert _ _)
      change ¬ (joined K (unitTime x)).val ∈ X; rw [joined_left K hxa]
      exact D.seed.outside t ((line_stretch_bijOn A ha).mapsTo ⟨hu.1, hxa⟩) hne
    · have hax : a < unitTime x := lt_of_not_ge hxa
      let t := line (stretch a 1 (unitTime x))
      have hne : t ≠ right := fun h => hxnot (by
        have hxright : x = right := unitTime_injective (((stretch_injective ha') (line_injective (by simpa [t, stretch_right ha', line_right] using h))).trans unitTime_right.symm)
        rw [attachArc_eq, hxright]; exact mem_insert_of_mem _ (mem_singleton _))
      change ¬ (joined K (unitTime x)).val ∈ X; rw [joined_right K hax]
      exact K.outside t ((line_stretch_bijOn A ha').mapsTo ⟨hax.le, hu.2⟩) hne
  have hsupp : f '' coreDom A.placement 1 ⊆ A.support := by
    rintro _ ⟨x, hx, rfl⟩; have hu := unitTime_mem A hx; change (joined K (unitTime x)).val ∈ A.support
    by_cases hxa : unitTime x ≤ a
    · rw [joined_left K hxa]; exact D.seed.support ⟨_, (line_stretch_bijOn A ha).mapsTo ⟨hu.1, hxa⟩, rfl⟩
    · rw [joined_right K (lt_of_not_ge hxa)]; exact K.support ⟨_, (line_stretch_bijOn A ha').mapsTo ⟨(lt_of_not_ge hxa).le, hu.2⟩, rfl⟩
  have hface : FaceTransverse A.placement f := by
    cases hp : A.placement with | interior => trivial | half _ => trivial | mixed s => exact (A.not_mixed s hp).elim
  let S : HandleSiteR2 X N .attach := {
    k := 1, one_le := le_rfl, le_two := by omega, placement := A.placement, core := f, smooth := hsmooth.comp hs
    injOn := fun x hx y hy heq => unitTime_injective (joined_injective K (unitTime_mem A hx) (unitTime_mem A hy) (Subtype.val_injective heq))
    immersion := fun x hx => by
      change Injective (mfderiv 𝓘(ℝ, Disk 1) nativeModel (realAmbient (joined K) ∘ unitTime) x)
      rw [mfderiv_comp x (hsmooth.mdifferentiableAt (by simp)) (hs.mdifferentiableAt (by simp))]
      exact (himm _ (unitTime_mem A hx)).comp (unitTime_immersion x)
    in_stratum := hstr
    attaching := by
      rw [hatt_eq]; rintro w (rfl | h); exact A.source_frontier
      exact (mem_singleton_iff.mp h).symm ▸ A.target_frontier
    side := hside
    transverse := fun x hx => by
      rw [attachArc_eq] at hx; rcases hx with rfl | h
      · exact trans_dilation (inv_pos.mpr ha) ((N.smooth.comp D.seed.smooth).contDiff.differentiable (by simp) left)
          (hL_germ.mono fun _ hy => congrArg N.ρ hy) D.seed.transverse
      · rw [mem_singleton_iff.mp h]
        exact trans_dilation (inv_pos.mpr (sub_pos.mpr ha')) ((N.smooth.comp K.smooth).contDiff.differentiable (by simp) right)
          (hR_germ.mono fun _ hy => congrArg N.ρ hy) K.transverse
    face_transverse := hface }
  -- Build `joinedDom : C(unitInterval, Dom N A)` and reparametrize `[0, 1]` piecewise-linearly at `1/2 ↦ a`
  have hjoined_dom (t : unitInterval) : joined K (t : ℝ) ∈ Dom N A := by
    by_cases hta : (t : ℝ) ≤ a
    · rw [joined_left K hta]; change D.seed.core (line (stretch 0 a (t : ℝ))) ∈ Dom N A
      rw [line_eq]; exact seedTrace_mem_dom N D.seed ((stretch_bijOn ha).mapsTo ⟨t.property.1, hta⟩)
    · rw [joined_right K (lt_of_not_ge hta)]; change K.core (line (stretch a 1 (t : ℝ))) ∈ Dom N A
      rw [line_eq]; exact connector_mem_dom N K ((stretch_bijOn ha').mapsTo ⟨(lt_of_not_ge hta).le, t.property.2⟩)
  have hjoined_cont : Continuous (fun t : unitInterval => (⟨joined K (t : ℝ), hjoined_dom t⟩ : Dom N A)) :=
    (Topology.IsInducing.subtypeVal.continuous_iff.mpr (hsmooth.continuous.comp continuous_subtype_val)).subtype_mk _
  let jPath : Path (requestSourceDom N A) (requestTargetDom N A) :=
    ⟨⟨fun t => ⟨joined K (t : ℝ), hjoined_dom t⟩, hjoined_cont⟩,
      Subtype.ext (Subtype.ext (by change (joined K 0).val = A.source; rw [← unitTime_left]; exact hleft)),
      Subtype.ext (Subtype.ext (by change (joined K 1).val = A.target; rw [← unitTime_right]; exact hright))⟩
  have hj_disk (t : unitInterval) : (jPath t).val.val ∈ S.disk := by
    refine ⟨EuclideanSpace.single 0 (-1 + 2 * (t : ℝ)),
      single_mem_coreDom A ⟨by nlinarith [t.property.1], by nlinarith [t.property.2]⟩, ?_⟩
    change (joined K (unitTime (EuclideanSpace.single 0 (-1 + 2 * (t : ℝ))))).val = (joined K (t : ℝ)).val
    congr 2; rw [← line_eq, unitTime_eq, coord_line]; ring
  -- Piecewise-linear reparametrization `φ : Path (0 : unitInterval) 1` mapping `1/2 ↦ a`
  let φ_val (t : unitInterval) : ℝ :=
    if (t : ℝ) ≤ 1 / 2 then 2 * a * (t : ℝ) else a + (1 - a) * (2 * (t : ℝ) - 1)
  have hφ_mem (t : unitInterval) : φ_val t ∈ Icc (0 : ℝ) 1 := by
    dsimp only [φ_val]; split_ifs with h
    · exact ⟨by nlinarith [ha, t.property.1], by nlinarith [ha', h]⟩
    · exact ⟨by nlinarith [ha, ha', t.property.1], by nlinarith [ha', t.property.2]⟩
  have hφ_cont : Continuous φ_val := by
    let F1 : Set unitInterval := {t | (t : ℝ) ≤ 1 / 2}
    let F2 : Set unitInterval := {t | 1 / 2 ≤ (t : ℝ)}
    have h1 : ContinuousOn φ_val F1 :=
      ContinuousOn.congr (f := fun t : unitInterval => 2 * a * (t : ℝ))
        (continuous_const.mul continuous_subtype_val).continuousOn fun t ht => by dsimp only [φ_val]; exact if_pos ht
    have h2 : ContinuousOn φ_val F2 :=
      ContinuousOn.congr (f := fun t : unitInterval => a + (1 - a) * (2 * (t : ℝ) - 1))
        (continuous_const.add (continuous_const.mul ((continuous_const.mul continuous_subtype_val).sub continuous_const))).continuousOn
        fun t ht => by
          dsimp only [φ_val]; split_ifs with h
          · have : (t : ℝ) = 1 / 2 := le_antisymm h ht; rw [this]; ring
          · rfl
    refine continuousOn_univ.mp ((eq_univ_of_forall fun t => le_total (t : ℝ) (1 / 2) : F1 ∪ F2 = univ) ▸
      ContinuousOn.union_of_isClosed h1 h2
        (isClosed_le continuous_subtype_val continuous_const) (isClosed_le continuous_const continuous_subtype_val))
  let φ : Path (0 : unitInterval) 1 :=
    ⟨⟨fun t => ⟨φ_val t, hφ_mem t⟩, hφ_cont.subtype_mk _⟩,
      Subtype.ext (by simp [φ_val]), Subtype.ext (by simp [φ_val]; split_ifs <;> linarith)⟩
  let idI : Path (0 : unitInterval) 1 := ⟨⟨id, continuous_id⟩, rfl, rfl⟩
  have hid_φ : Path.Homotopic idI φ :=
    ⟨{ toFun := fun z => linTime (idI z.2) (φ z.2) z.1
       continuous_toFun := (((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).mul
         (continuous_subtype_val.comp (idI.continuous.comp continuous_snd))).add
         ((continuous_subtype_val.comp continuous_fst).mul
           (continuous_subtype_val.comp (φ.continuous.comp continuous_snd)))).subtype_mk _
       map_zero_left := fun t => Subtype.ext (by simp [linTime])
       map_one_left := fun t => Subtype.ext (by simp [linTime])
       prop' := fun u t ht => Subtype.ext (by rcases ht with rfl | rfl <;> simp [linTime, idI, φ, φ_val] <;> split_ifs <;> linarith) }⟩
  have hreparam := (hid_φ.map ⟨jPath, jPath.continuous⟩).pathCast jPath.source.symm jPath.target.symm
  have hL : (idI.map jPath.continuous).cast jPath.source.symm jPath.target.symm = jPath := Path.ext (funext fun _ => rfl)
  have hR : (φ.map jPath.continuous).cast jPath.source.symm jPath.target.symm =
      (seedPathDom N A D.seed).trans (connectorPathDom N A K) := by
    apply Path.ext; funext t; apply Subtype.ext
    change joined K (φ_val t) = (((seedPathDom N A D.seed).trans (connectorPathDom N A K)) t).val
    rw [Path.trans_apply]; dsimp only [φ_val]; split_ifs with h
    · have hle : 2 * a * (t : ℝ) ≤ a := by nlinarith [ha]
      rw [joined_left K hle]; change D.seed.core (line (stretch 0 a (2 * a * (t : ℝ)))) = _
      simp only [seedPathDom, Path.cast_coe, intervalPath_apply]
      have hm : -1 + (1 - -1) * (2 * (t : ℝ)) ∈ Icc (-1 : ℝ) 1 := ⟨by nlinarith [unitInterval.nonneg t], by nlinarith⟩
      rw [seedTraceDom_eq N A D.seed hm, line_eq]; change D.seed.core _ = D.seed.core _
      congr 2; unfold stretch; field_simp [ha.ne']; ring
    · have hgt : a < a + (1 - a) * (2 * (t : ℝ) - 1) := by nlinarith [ha']
      rw [joined_right K hgt]; change K.core (line (stretch a 1 (a + (1 - a) * (2 * (t : ℝ) - 1)))) = _
      simp only [connectorPathDom, Path.cast_coe, intervalPath_apply]
      have hm : -1 + (1 - -1) * (2 * (t : ℝ) - 1) ∈ Icc (-1 : ℝ) 1 := ⟨by nlinarith, by nlinarith [unitInterval.le_one t]⟩
      rw [connectorDom_eq N A K hm, line_eq]; congr 2; unfold stretch; field_simp [(sub_pos.mpr ha').ne']; ring
  rw [hL, hR] at hreparam
  exact ⟨S, rfl, rfl, hsupp, jPath, hj_disk, hreparam⟩

/-- **STRENGTHENED ARC-SITE SUPPLIER (Rule 3.4)**: realizes ANY `ArcRequest X` as a smooth embedded
transverse `k = 1` attaching site whose core arc is path-homotopic rel endpoints in `Dom N A`
to `liftedRequestPathDom N A`. -/
theorem homotopic_arcSite_holds {X : Set (W U)} (N : NeatFrontier U X) (A : ArcRequest X) :
    ∃ (S : HandleSiteR2 X N .attach),
      S.k = 1 ∧ S.placement = A.placement ∧ S.disk ⊆ A.support ∧
      ∃ (c : Path (requestSourceDom N A) (requestTargetDom N A)),
        (∀ t, (c t).val.val ∈ S.disk) ∧
        Path.Homotopic c (liftedRequestPathDom N A) := by
  obtain ⟨_, _, _, Cs, Ct, _, _, _, _, hCs, _, hCt⟩ := request_straightened_endpoint_charts N A
  obtain ⟨B⟩ := global_seed_of_request N A
  obtain ⟨η, hη_ext, hη_hom⟩ := joined_tips_path_homotopic N A B Cs Ct hCs hCt
  obtain ⟨ms, hms_tip, hms_hom⟩ := path_convex_transport N A η hη_ext
  obtain ⟨D, hD_hom⟩ := homotopic_end_prepare N A B Ct ms hms_tip
  obtain ⟨K, hK_hom⟩ := homotopic_connector_for_prepared N A Ct D
  obtain ⟨S, hk1, hpl, hdisk, c, hc_disk, hc_hom⟩ := handleSite_of_connector_homotopic N A Ct D K
  have hsrc_not_ext : (requestSourceDom N A).val ∉ exterior A := fun h => h.2 (request_source_mem_neat N A)
  have hms_seed := hms_hom (requestSourceDom N A) hsrc_not_ext (seedPathDom N A B)
  have hBms_eq : ((seedPathDom N A B).map (compositeDom N A ms).continuous).cast
      (Subtype.ext (a1 := requestSourceDom N A) (composite_fixes_off_exterior ms hsrc_not_ext).symm)
      (Subtype.ext (a1 := axisTipDom N A Ct) hms_tip.symm) =
      (seedPathDom N A (B.afterMoves ms)).cast rfl (Subtype.ext (a1 := axisTipDom N A Ct) hms_tip.symm) := by
    apply Path.ext; funext t; apply Subtype.ext
    change composite ms (seedPathDom N A B t).val = (seedPathDom N A (B.afterMoves ms) t).val
    simp only [seedPathDom, Path.cast_coe, intervalPath_apply]
    have hm : -1 + (1 - -1) * (t : ℝ) ∈ Icc (-1 : ℝ) 1 := ⟨by nlinarith [unitInterval.nonneg t], by nlinarith [unitInterval.le_one t]⟩
    rw [seedTraceDom_eq N A B hm, seedTraceDom_eq N A (B.afterMoves ms) hm]; rfl
  rw [hBms_eq] at hms_seed
  have hSD : Path.Homotopic ((seedPathDom N A D.seed).cast rfl (Subtype.ext (a1 := axisTipDom N A Ct) D.tip.symm))
      ((seedPathDom N A B).trans η) := hD_hom.trans hms_seed
  have hDK_eq : (seedPathDom N A D.seed).trans (connectorPathDom N A K) =
      ((seedPathDom N A D.seed).cast rfl (Subtype.ext (a1 := axisTipDom N A Ct) D.tip.symm)).trans
        ((connectorPathDom N A K).cast (Subtype.ext (a1 := axisTipDom N A Ct) D.tip.symm) rfl) := by
    apply Path.ext; funext t; simp only [Path.cast_coe, Path.trans_apply]
  refine ⟨S, hk1, hpl, hdisk, c, hc_disk, hc_hom.trans (hDK_eq ▸ (hSD.hcomp hK_hom).trans hη_hom)⟩

/-- Complement dual for `.half s` subtracted sites: produces `S : HandleSiteR2 X N .subtract`
(`S.placement = .half s`, `S.k = 1`, `S.disk ⊆ A.support`) and a core path inside `S.disk`
path-homotopic rel endpoints to `A.path` inside `X ∩ sideSet U s ∩ A.support`. -/
theorem singleHalfOneSite_homotopic_of_arcRequest {X : Set (W U)} (N : NeatFrontier U X) {s : Side}
    (A : H1I2.ArcRequest {x | N.ρ x ≤ N.c}) (hpA : A.placement = .half s)
    (hpath : ∀ t, A.path t ∈ X ∩ sideSet U s ∩ A.support) :
    let Ssub := (X ∩ sideSet U s ∩ A.support : Set (W U))
    let aS : Ssub := ⟨A.source, A.path.source ▸ hpath 0⟩
    let bS : Ssub := ⟨A.target, A.path.target ▸ hpath 1⟩
    ∃ (S : HandleSiteR2 X N .subtract),
      S.k = 1 ∧ S.placement = .half s ∧ S.disk ⊆ A.support ∧
      ∃ c : Path aS bS,
        (∀ t, (c t).val ∈ S.disk) ∧
        Path.Homotopic c ⟨⟨fun t => ⟨A.path t, hpath t⟩, A.path.continuous.subtype_mk hpath⟩,
          Subtype.ext A.path.source, Subtype.ext A.path.target⟩ := by
  intro Ssub aS bS
  obtain ⟨S0, hk1, hpl0, hdisk0, cDom, hcDom_disk, hcDom_hom⟩ := homotopic_arcSite_holds (negNeat N) A
  let S := handleSiteFromComplement S0
  have hS_pl : S.placement = .half s := hpl0.trans hpA
  have hdom_mem (w : Dom (negNeat N) A) : w.val.val ∈ Ssub := by
    have hX : w.val.val ∈ X := N.eq.symm.subset (by
      change N.c ≤ N.ρ w.val.val
      have h : -(N.ρ w.val.val) ≤ -(N.c) := w.property.2; linarith)
    have hside : w.val.val ∈ sideSet U s := by
      have h : w.val.val ∈ arcStratum U A.placement := w.val.property
      have h' : arcStratum U A.placement = sideSet U s := by rw [hpA]; rfl
      exact h' ▸ h
    exact ⟨⟨hX, hside⟩, w.property.1⟩
  let toSsub : C(Dom (negNeat N) A, Ssub) :=
    ⟨fun w => ⟨w.val.val, hdom_mem w⟩, (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _⟩
  let c : Path aS bS := (cDom.map toSsub.continuous).cast (Subtype.ext rfl) (Subtype.ext rfl)
  have hc_disk (t : unitInterval) : (c t).val ∈ S.disk := hcDom_disk t
  have hhom := (hcDom_hom.map toSsub).pathCast (Subtype.ext rfl) (Subtype.ext rfl)
  have hR : ((liftedRequestPathDom (negNeat N) A).map toSsub.continuous).cast (Subtype.ext rfl) (Subtype.ext rfl) =
      ⟨⟨fun t => ⟨A.path t, hpath t⟩, A.path.continuous.subtype_mk hpath⟩,
        Subtype.ext A.path.source, Subtype.ext A.path.target⟩ := by
    apply Path.ext; funext t; rfl
  rw [hR] at hhom
  exact ⟨S, hk1, hS_pl, hdisk0, c, hc_disk, hhom⟩

end Poincare4D.H1.Handle.I4V
