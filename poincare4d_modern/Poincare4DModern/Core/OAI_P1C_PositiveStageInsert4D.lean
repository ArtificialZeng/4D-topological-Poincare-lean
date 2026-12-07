import Poincare4DModern.Core.OAI_P1C_PreparedRootTori4D
import OAIBridge.A8_MultiKinkStage
import OAI.DifferentialTopology.Handles.TowerCoordinates

/-! Local positive-genus insertion models. These keep the attaching germ
and use the actual A8 balanced two-kink stage, not vacuous outlet indices. -/
set_option autoImplicit false
noncomputable section

namespace Poincare4DModern.Core
open Set Function Filter Topology Metric
open OAI OAI.DifferentialTopology OAI.DifferentialTopology.Handles
open scoped ContDiff

/-- A model with positive genus, either partially capped or completely
uncapped, with the standard incoming germ and core in a fixed small
bidisk. For the uncapped model adjust all outlet framings on the actual
embedded surface and discard the caps. -/
theorem exists_positiveStage_model_P1C (m : StageType) :
    ∃ s : TowerStage m,
      SameBoundaryGerm s.surface.attachingBoundary.chart id ∧
      s.interiorSupport ⊆ ball (0 : ℂ) 1 ×ˢ ball (0 : ℂ) (1 / 2) ∧
      s.surface.sites.sites.Nonempty := by
  classical
  obtain ⟨_, s, hs, hsub, hn⟩ :=
    OAIBridge.exists_multiKink_towerStage_balanced_nonvacuous
  have hne : s.surface.sites.sites.Nonempty := by
    by_contra h
    rw [Set.not_nonempty_iff_eq_empty.mp h] at hn
    simp at hn
  cases m with
  | partiallyCapped => exact ⟨s, hs, hsub, hne⟩
  | uncapped =>
    obtain ⟨y, hy⟩ :=
      s.surface.sites.exists_framedParametrization s.surface.diffeoOn univ
    let t : FramedSurface :=
      ⟨s.surface.sites, y, hy.chart,
        s.surface.boundaryFraming.congrNear hy.boundary,
        fun _ _ => 1, fun _ _ _ _ => SmoothAt.const ..,
        fun p h r => hy.twists (⟨p, h⟩, r) trivial⟩
    let r : TowerStage .uncapped :=
      { surface := t
        freeFactorUntwisted := fun _ _ => rfl
        cap := s.cap
        capsHaveNoSites := by simp
        boundaryMatches := by simp
        disjointCaps := by simp
        disjointFromSurface := by simp }
    have hboundary : SameBoundaryGerm t.attachingBoundary.chart
        s.surface.attachingBoundary.chart := hy.boundary.symm
    have himage : t.image = s.surface.image := by
      rw [FramedSurface.image_eq, FramedSurface.image_eq]
      exact EqOn.image_eq hy.agreesOn.symm
    have hint : t.interiorImage = s.surface.interiorImage := by
      rw [FramedSurface.interiorImage, FramedSurface.interiorImage,
        himage, hboundary.framedCircle_image_eq]
    refine ⟨r, hboundary.trans hs, ?_, hne⟩
    intro x hx
    rcases hx with hx | hx
    · exact hsub (Or.inl (hint ▸ hx))
    · cases hx.1

/-- Postcompose a circle chart by a diffeomorphism on a convex ball
containing its support. This preserves the actual spin framing even
when no ambient global diffeomorphism is given. -/
private theorem FramedCircle.postcompose_onBall_P1C
    {f : ambientSelfMap} {R : ℝ} (hr : 0 < R)
    (hf : DiffeoOn f (ball (0 : complexTwoSpace) R))
    (g : FramedCircle) (h : g.support ⊆ ball (0 : complexTwoSpace) R) :
    HasNullFrameLoop (f ∘ g.chart) := by
  have p := homotopicOn_star ((convex_ball (0 : complexTwoSpace) R).starConvex
    (mem_ball_self hr))
  exact (hasNullFrameLoop_iff_join g.diffeoOn.localDiffeoAt hf.localDiffeoAt
    ((NullhomotopicIn.to p.swap (mem_ball_self hr)).front
      g.continuous_circle.continuousOn
      (fun _ _ => h (g.circle_mem_image _)))).mpr g.nullFrameLoop

/-- Postcompose a framed surface in such a convex chart; the whole
surface, boundary and all outlet germs are literally mapped. -/
private def FramedSurface.map_onBall_P1C
    {f : ambientSelfMap} {R : ℝ} (hr : 0 < R)
    (hf : DiffeoOn f (ball (0 : complexTwoSpace) R))
    (t : FramedSurface) (h : t.image ⊆ ball (0 : complexTwoSpace) R) :
    FramedSurface where
  sites := t.sites
  chart := f ∘ t.chart
  diffeoOn := t.diffeoOn.join hf (by
    intro x hx
    exact h (t.image_eq.symm ▸ mem_image_of_mem _ hx))
  boundaryFraming := FramedCircle.postcompose_onBall_P1C hr hf t.attachingBoundary
    (t.attachingBoundary_subset_image.trans h)
  twists := t.twists
  smoothTwists := t.smoothTwists
  outletFraming p hp r :=
    FramedCircle.postcompose_onBall_P1C hr hf (t.outgoingBoundary (⟨p, hp⟩, r))
      ((t.outgoingBoundary_subset_interior _).trans (sdiff_subset.trans h))

private theorem FramedSurface.map_onBall_image_P1C
    {f : ambientSelfMap} {R : ℝ} (hr : 0 < R)
    (hf : DiffeoOn f (ball (0 : complexTwoSpace) R))
    (t : FramedSurface) (h : t.image ⊆ ball (0 : complexTwoSpace) R) :
    (FramedSurface.map_onBall_P1C hr hf t h).image = f '' t.image :=
  image_comp f t.parametrization t.sites.surface

private theorem FramedSurface.map_onBall_inter_P1C
    {f : ambientSelfMap} {R : ℝ} (hr : 0 < R)
    (hf : DiffeoOn f (ball (0 : complexTwoSpace) R))
    (t : FramedSurface) (h : t.image ⊆ ball (0 : complexTwoSpace) R) :
    (FramedSurface.map_onBall_P1C hr hf t h).interiorImage = f '' t.interiorImage := by
  rw [FramedSurface.interiorImage, FramedSurface.map_onBall_image_P1C,
    FramedSurface.interiorImage]
  have b := t.attachingBoundary_subset_image.trans h
  change f '' t.image \ ((f ∘ t.attachingBoundary.chart) '' attachingCircle) = _
  rw [image_comp]
  apply Subset.antisymm
  · rintro z ⟨⟨x,hx,rfl⟩,hz⟩
    exact ⟨x, ⟨hx, fun hc => hz ⟨x,hc,rfl⟩⟩, rfl⟩
  · rintro z ⟨x,⟨hx,hxc⟩,rfl⟩
    refine ⟨⟨x,hx,rfl⟩,?_⟩
    rintro ⟨y,hy,eq⟩
    exact hxc (hf.injOn (b hy) (h hx) eq ▸ hy)

/-- The local chart need only be injective on the set containing the two
supports when transporting disjointness. -/
private theorem disjoint_image_on_P1C
    {f : ambientSelfMap} {K A B : Set complexTwoSpace}
    (hf : InjOn f K) (hAK : A ⊆ K) (hBK : B ⊆ K)
    (hd : Disjoint A B) : Disjoint (f '' A) (f '' B) := by
  refine disjoint_left.mpr ?_
  rintro z ⟨x,hx,rfl⟩ ⟨y,hy,hxy⟩
  have h : y = x := hf (hBK hy) (hAK hx) hxy
  exact disjoint_left.mp hd hx (h ▸ hy)

private def mappedCap_onBall_P1C
    {m : StageType} (r : TowerStage m)
    {f : ambientSelfMap} {R : ℝ} (hr : 0 < R)
    (hf : DiffeoOn f (ball (0 : complexTwoSpace) R))
    (h : r.support ⊆ ball (0 : complexTwoSpace) R)
    (p : ScaledDisk) : FramedSurface := by
  classical
  exact if hp : m = .partiallyCapped ∧ p ∈ r.surface.sites.sites then
    FramedSurface.map_onBall_P1C hr hf (r.cap p)
      ((r.caps hp.1 hp.2).trans (r.nostrict.trans h))
    else r.cap p

private theorem mappedCap_onBall_eq_P1C
    {m : StageType} (r : TowerStage m)
    {f : ambientSelfMap} {R : ℝ} (hr : 0 < R)
    (hf : DiffeoOn f (ball (0 : complexTwoSpace) R))
    (h : r.support ⊆ ball (0 : complexTwoSpace) R)
    (e : m = .partiallyCapped) {p : ScaledDisk} (hp : p ∈ r.surface.sites.sites) :
    mappedCap_onBall_P1C r hr hf h p =
      FramedSurface.map_onBall_P1C hr hf (r.cap p)
        ((r.caps e hp).trans (r.nostrict.trans h)) := by
  classical
  simp [mappedCap_onBall_P1C, e, hp]

/-- A local counterpart of the OAI global tower stage map: the model core,
framed boundary, free outlets and caps are transported by a real local
chart on a convex ball containing the whole stage. -/
private def TowerStage.map_onBall_P1C
    {m : StageType} (r : TowerStage m)
    {f : ambientSelfMap} {R : ℝ} (hr : 0 < R)
    (hf : DiffeoOn f (ball (0 : complexTwoSpace) R))
    (h : r.support ⊆ ball (0 : complexTwoSpace) R) : TowerStage m where
  surface := FramedSurface.map_onBall_P1C hr hf r.surface (r.body.trans h)
  freeFactorUntwisted := r.freeFactorUntwisted
  cap := mappedCap_onBall_P1C r hr hf h
  capsHaveNoSites := by
    intro e p hp
    rw [mappedCap_onBall_eq_P1C r hr hf h e hp]
    exact r.capsHaveNoSites e p hp
  boundaryMatches := by
    intro e p
    rw [mappedCap_onBall_eq_P1C r hr hf h e p.2]
    exact EventuallyEq.fun_comp (r.boundaryMatches e p) f
  disjointCaps := by
    intro e p hp q hq hn
    rw [Function.onFun, mappedCap_onBall_eq_P1C r hr hf h e hp,
      mappedCap_onBall_eq_P1C r hr hf h e hq,
      FramedSurface.map_onBall_inter_P1C, FramedSurface.map_onBall_inter_P1C]
    exact disjoint_image_on_P1C hf.injOn
      (sdiff_subset.trans ((r.caps e hp).trans (r.nostrict.trans h)))
      (sdiff_subset.trans ((r.caps e hq).trans (r.nostrict.trans h)))
      (r.disjointCaps e hp hq hn)
  disjointFromSurface := by
    intro e p hp
    rw [mappedCap_onBall_eq_P1C r hr hf h e hp,
      FramedSurface.map_onBall_image_P1C, FramedSurface.map_onBall_inter_P1C]
    exact disjoint_image_on_P1C hf.injOn (r.body.trans h)
      (sdiff_subset.trans ((r.caps e hp).trans (r.nostrict.trans h)))
      (r.disjointFromSurface e p hp)

private theorem TowerStage.map_onBall_interior_P1C
    {m : StageType} (r : TowerStage m)
    {f : ambientSelfMap} {R : ℝ} (hr : 0 < R)
    (hf : DiffeoOn f (ball (0 : complexTwoSpace) R))
    (h : r.support ⊆ ball (0 : complexTwoSpace) R) :
    (TowerStage.map_onBall_P1C r hr hf h).interiorSupport = f '' r.interiorSupport := by
  unfold TowerStage.interiorSupport
  rw [image_union]
  change (FramedSurface.map_onBall_P1C hr hf r.surface (r.body.trans h)).interiorImage ∪ _ = _
  rw [FramedSurface.map_onBall_inter_P1C]
  congr 1
  ext z
  constructor
  · rintro ⟨e,p,hp,hz⟩
    change z ∈ (mappedCap_onBall_P1C r hr hf h p).interiorImage at hz
    rw [mappedCap_onBall_eq_P1C r hr hf h e hp, FramedSurface.map_onBall_inter_P1C] at hz
    obtain ⟨x,hx,rfl⟩ := hz
    exact ⟨x, ⟨e,p,hp,hx⟩, rfl⟩
  · rintro ⟨x,⟨e,p,hp,hx⟩,rfl⟩
    refine ⟨e,p,hp,?_⟩
    change f x ∈ (mappedCap_onBall_P1C r hr hf h p).interiorImage
    rw [mappedCap_onBall_eq_P1C r hr hf h e hp, FramedSurface.map_onBall_inter_P1C]
    exact mem_image_of_mem f hx

private def baseNormalDilation_P1C (ρ : ℂ → ℝ)
    (z : complexTwoSpace) : complexTwoSpace := (z.1, ρ z.1 • z.2)

private theorem baseNormalDilation_diffeo_P1C
    (ρ : ℂ → ℝ) (hρ : ∀ z, 0 < ρ z) (hsm : ContDiff ℝ ∞ ρ) :
    IsDiffeomorphism (baseNormalDilation_P1C ρ) := by
  let rr : ℂ → ℝ := fun z => (ρ z)⁻¹
  have hrr : ContDiff ℝ ∞ rr := hsm.inv (fun z => (hρ z).ne')
  have sm : ContDiff ℝ ∞ (baseNormalDilation_P1C ρ) := by
    unfold baseNormalDilation_P1C
    fun_prop
  have smr : ContDiff ℝ ∞ (baseNormalDilation_P1C rr) := by
    unfold baseNormalDilation_P1C
    fun_prop
  have li : LeftInverse (baseNormalDilation_P1C rr) (baseNormalDilation_P1C ρ) := by
    intro z
    change (z.1, (ρ z.1)⁻¹ • (ρ z.1 • z.2)) = z
    rw [smul_smul, inv_mul_cancel₀ (hρ z.1).ne', one_smul]
  have ri : RightInverse (baseNormalDilation_P1C rr) (baseNormalDilation_P1C ρ) := by
    intro z
    change (z.1, ρ z.1 • ((ρ z.1)⁻¹ • z.2)) = z
    rw [smul_smul, mul_inv_cancel₀ (hρ z.1).ne', one_smul]
  exact ⟨fun z => (show InverseGerms (baseNormalDilation_P1C ρ)
      (baseNormalDilation_P1C rr) z from
      ⟨⟨SmoothAt.of_contDiff sm, SmoothAt.of_contDiff smr,
        Eventually.of_forall li⟩, Eventually.of_forall ri⟩).localDiffeoAt,
      li.injective, ri.surjective⟩

/-- Positive-genus replacement of an already embedded framed disk.
The insertion is in an arbitrarily small chart around its centre; the
outer full four-dimensional attaching germ remains unchanged. -/
theorem exists_positiveStage_inserted_P1C
    {f : ambientSelfMap} (hf : DiffeoOn f (zeroSlice closedUnitDisk))
    (hnull : HasNullFrameLoop f) {U : Set complexTwoSpace} (o : IsOpen U)
    (hint : f '' zeroSlice (ball (0 : ℂ) 1) ⊆ U) (m : StageType) :
    ∃ r : TowerStage m, SameBoundaryGerm r.surface.attachingBoundary.chart f ∧
      r.interiorSupport ⊆ U ∧ r.surface.sites.sites.Nonempty := by
  classical
  obtain ⟨N, hNo, hNsub, hNdiff⟩ :=
    hf.extends_to_open (isCompact_zeroSlice isCompact_closedUnitDisk)
  have hz0 : (0 : complexTwoSpace) ∈ zeroSlice closedUnitDisk := by
    simp [zeroSlice]
  have hfu : f 0 ∈ U := hint ⟨0, by simp [zeroSlice], rfl⟩
  have hNn : N ∈ 𝓝 (0 : complexTwoSpace) := hNo.mem_nhds (hNsub hz0)
  have hfn : f ⁻¹' U ∈ 𝓝 (0 : complexTwoSpace) :=
    (hf.localDiffeoAt _ hz0).smoothAt.continuousAt (o.mem_nhds hfu)
  obtain ⟨ε,hε,hεsub⟩ := Metric.mem_nhds_iff.mp (inter_mem hNn hfn)
  let r : ℝ := min (1 / 16) (ε / 4)
  have hr : 0 < r := lt_min (by norm_num) (by positivity)
  have hr16 : r ≤ 1/16 := min_le_left .. 
  have hre : r ≤ ε/4 := min_le_right ..
  have hrsmall : 2*r < ε := by linarith
  have hrone : r < 1 := by linarith
  let p : ScaledDisk := ⟨0,r,hr⟩
  let T : HandleSites := {
    sites := {p}
    finite := finite_singleton _
    disjoint := by simp
    contained := by
      rintro q hq
      obtain rfl := mem_singleton_iff.mp hq
      rintro _ ⟨z,hz,rfl⟩
      rw [ScaledDisk.parametrize, show p.center = 0 from rfl, zero_add,
        mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg hr.le]
      have hz' := closedDisk_mem.mp hz
      have := mul_le_mul_of_nonneg_left hz' hr.le
      change r * ‖z‖ < 1
      linarith }
  have hp : p ∈ T.sites := by simp [T]
  obtain ⟨b,hb,hbs,_,hb1,hb01⟩ :=
    OAI.GeometricTopology.SmoothEmbedding.exists_smooth_cutoff
      (K := closedBall (0 : ℂ) (1/4)) (isCompact_closedBall _ _)
      (U := ball (0 : ℂ) (1/2)) isOpen_ball (closedBall_subset_ball (by norm_num))
  let ρ : ℂ → ℝ := fun z => 1-(1-r)*b z
  have hρ : ∀ z, 0 < ρ z := by
    intro z
    have h := mul_le_mul_of_nonneg_left (hb01 z).2 (by linarith : 0 ≤ 1-r)
    dsimp [ρ]
    linarith
  have hρsm : ContDiff ℝ ∞ ρ := by dsimp [ρ]; fun_prop
  have hρsmall : ∀ z ∈ closedBall (0 : ℂ) (1/4), ρ z = r := by
    intro z hz
    have heq : b z = 1 := hb1.self_of_nhdsSet z hz
    dsimp [ρ]
    rw [heq]
    ring
  have hρouter : ∀ z, (1/2:ℝ) < ‖z‖ → ρ z = 1 := by
    intro z hz
    have hzero : b z = 0 := by
      by_contra hne
      exact (not_lt_of_gt hz) (mem_ball_zero_iff.mp
        (hbs (subset_closure (show z ∈ Function.support b from hne))))
    simp [ρ, hzero]
  let f' : ambientSelfMap := f ∘ baseNormalDilation_P1C ρ
  have hzero (z : complexTwoSpace) (hz : z.2 = 0) : f' z = f z := by
    rcases z with ⟨x,y⟩
    change y = 0 at hz
    subst y
    simp [f', baseNormalDilation_P1C]
  have f'near : SameBoundaryGerm f' f := by
    apply eventually_nhdsSet_iff_forall.mpr
    intro x hx
    have hx1 := (attachingCircle_iff.mp hx).1
    have hn : {z : complexTwoSpace | (1/2:ℝ) < ‖z.1‖} ∈ 𝓝 x :=
      (isOpen_lt continuous_const continuous_fst.norm).mem_nhds
        (by change (1/2:ℝ) < ‖x.1‖; rw [hx1]; norm_num)
    filter_upwards [hn] with z hz
    simp [f', baseNormalDilation_P1C, hρouter _ hz]
  have hf' : DiffeoOn f' (zeroSlice closedUnitDisk) :=
    ((baseNormalDilation_diffeo_P1C ρ hρ hρsm).diffeoOn _).join hf
      (by rintro ⟨x,y⟩ ⟨hx,rfl⟩; simp [baseNormalDilation_P1C, hx, zeroSlice])
  let A := ball (0 : complexTwoSpace) 2
  have hAsmall (z : complexTwoSpace) (hz : z ∈ A) :
      homothety 0 r z ∈ N ∩ f ⁻¹' U := by
    apply hεsub
    have hn := mem_ball_zero_iff.mp hz
    rw [homothety, smul_zero, zero_add, mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg hr.le]
    exact (mul_lt_mul_of_pos_left hn hr).trans_le (by linarith)
  let ins : ambientSelfMap := f' ∘ p.extendNormal
  have hins_eq : EqOn (f ∘ homothety 0 r) ins A := by
    intro z hz
    have hn : ‖z.1‖ < 2 := (norm_fst_le z).trans_lt (mem_ball_zero_iff.mp hz)
    have hscr : r • z.1 ∈ closedBall (0 : ℂ) (1/4) := by
      rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg hr.le]
      have := mul_lt_mul_of_pos_left hn hr
      linarith
    have hext : p.extendNormal z = (r•z.1,z.2) := by
      change (p.center+p.radius•z.1,z.2) = _
      simp only [p, zero_add]
    change f (homothety 0 r z) = f (baseNormalDilation_P1C ρ (p.extendNormal z))
    rw [hext]
    simp only [homothety, smul_zero, zero_add, baseNormalDilation_P1C]
    rw [hρsmall _ hscr]
    rfl
  have hins_diff : DiffeoOn ins A := by
    have df := ((diffeo_homothety (0:complexTwoSpace) hr.ne').diffeoOn A).join
      hNdiff (fun z hz => (hAsmall z hz).1)
    refine ⟨fun z hz => ?_, df.injOn.congr hins_eq⟩
    have ev : ∀ᶠ y in 𝓝 z, y ∈ A := isOpen_ball.mem_nhds hz
    exact (df.localDiffeoAt _ hz).congrNear (ev.mono (fun _ h => (hins_eq h).symm))
  obtain ⟨s, hs, hsU, hsne⟩ := exists_positiveStage_model_P1C m
  have hsB : s.support ⊆ A := by
    rw [s.support_eq_union, FramedCircle.support, hs.image_attachingCircle_eq, image_id]
    refine union_subset ?_ ?_
    · intro z hz
      have he := hsU hz
      rw [mem_ball_zero_iff, Prod.norm_def, max_lt_iff]
      exact ⟨(mem_ball_zero_iff.mp he.1).trans (by norm_num),
        (mem_ball_zero_iff.mp he.2).trans (by norm_num)⟩
    · intro z hz
      obtain ⟨h1,h2⟩ := attachingCircle_iff.mp hz
      rw [mem_ball_zero_iff, Prod.norm_def, h1, h2, norm_zero]
      norm_num
  let q0 := TowerStage.map_onBall_P1C s (by norm_num : 0 < (2:ℝ)) hins_diff hsB
  have hqint : q0.interiorSupport = ins '' s.interiorSupport :=
    TowerStage.map_onBall_interior_P1C s (by norm_num) hins_diff hsB
  have hqU : q0.interiorSupport ⊆ U := by
    rw [hqint]
    rintro _ ⟨z,hz,rfl⟩
    have zz := hsB (s.nostrict hz)
    rw [←hins_eq zz]
    exact (hAsmall z zz).2
  let q : ScaledDisk → TowerStage m := fun _ => q0
  have hAtt : TowerStage.FramedAttachments T q f' := by
    refine ⟨hf'.mono (zeroSlice_mono inter_subset_left),
      hnull.congrNear f'near.symm, ?_, ?_, ?_⟩
    · intro p' hp'
      obtain rfl := mem_singleton_iff.mp hp'
      exact (EventuallyEq.fun_comp hs ins).symm
    · intro p' hp'
      obtain rfl := mem_singleton_iff.mp hp'
      change Disjoint (f' '' zeroSlice T.puncturedDisk) q0.interiorSupport
      rw [hqint, disjoint_left]
      rintro _ ⟨x,hx,rfl⟩ ⟨z,hz,heq⟩
      have hzz := hsB (s.nostrict hz)
      have hxzero : x.2 = 0 := hx.2
      rw [←hins_eq hzz, hzero x hxzero] at heq
      have hxN : x ∈ N := hNsub ⟨hx.1.1, hx.2⟩
      have hxz := hNdiff.injOn (hAsmall z hzz).1 hxN heq
      have hx1 : p.parametrize z.1 = x.1 := by
        have a := congrArg Prod.fst hxz
        simpa [p, ScaledDisk.parametrize, homothety] using a
      have hzlt : ‖z.1‖ < 1 := mem_ball_zero_iff.mp (hsU hz).1
      exact (not_le_of_gt hzlt)
        ((T.mem_puncturedPlane_iff_of_disk hp (hzlt.le.trans one_le_two)).mp
          (hx1.symm ▸ hx.1.2))
    · simp [T]
  obtain ⟨y,g,hsTwist⟩ := TowerStage.exists_compatibleTwists T q
  obtain ⟨w,c⟩ := hAtt.exists_compatibleCharts
  let S := TowerStage.assemble c hAtt hsTwist
  have heq : S.interiorSupport = f' '' zeroSlice (T.puncturedDisk \ unitCircleSet) ∪
      ⋃ p ∈ T.sites, (q p).interiorSupport :=
    TowerStage.assembled_interior_eq_union c hAtt hsTwist
  refine ⟨S, c.attaching_germ_eq.trans f'near, ?_,?_⟩
  · rw [heq]
    apply union_subset
    · rintro _ ⟨x,hx,rfl⟩
      rw [hzero x hx.2]
      have hx1 : ‖x.1‖ ≤ 1 := mem_closedUnitDisk_iff.mp hx.1.1.1
      have hx2 : ‖x.1‖ ≠ 1 := fun heq => hx.1.2 (mem_unitCircleSet.mpr heq)
      exact hint ⟨x, ⟨mem_ball_zero_iff.mpr (lt_of_le_of_ne hx1 hx2),hx.2⟩,rfl⟩
    · exact iUnion₂_subset fun _ _ => hqU
  · obtain ⟨s0, hs0⟩ := hsne
    refine ⟨p.compose s0, ?_⟩
    change p.compose s0 ∈ (T.assemble (TowerStage.insertedSites q)).sites
    exact (T.mem_assembled_sites (TowerStage.insertedSites q)).mpr
      ⟨p,hp,s0,hs0,rfl⟩

end Poincare4DModern.Core

#print axioms Poincare4DModern.Core.exists_positiveStage_model_P1C

#print axioms Poincare4DModern.Core.exists_positiveStage_inserted_P1C
