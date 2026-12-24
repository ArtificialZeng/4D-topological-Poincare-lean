import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage3FiniteWhitneyHits4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage3OrientedStripCollars4D

set_option maxSynthPendingDepth 3

noncomputable section


/-! Select one compact smooth external source patch per actual source
point meeting the strict interior of a Whitney disc. The selected
ambient patch avoids the entire guiding-arc family and all other
actual hit images. Thus overlap of auxiliary hemisphere charts never
creates a duplicated external branch on the Whitney disc. -/

set_option autoImplicit false
noncomputable section
namespace Poincare4DModern.Core
open Set Metric Topology Filter Function
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff unitInterval

section ActualPatches

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ,Euc4)) ∞ M]
  {r : M → HalfLine} {δ_geom δ : ControlRadius} {K : Set M} {ι : Type}
  {P : TwoScaleGenuineSmoothCInfDETInput r δ_geom K ι}
  {S : Stage2BalancedDETData P δ}
  (D : Stage3MixedWhitneyArcs S)

private def sourceChartMap (S : Stage2BalancedDETData P δ) : SheetDom ι → Euc 2 → M
  | Sum.inl (i,x) => discCoreMap4D (S.F₁ i)
  | Sum.inr (i,u) => sphereLocalCoreMap4D (S.G₁ i) u

private def sourceChartCenter : SheetDom ι → Euc 2
  | Sum.inl (_,x) => x.1
  | Sum.inr (_,u) => sphereLocalCoord4D u

private def sourceChartDomain : SheetDom ι → Set (Euc 2)
  | Sum.inl _ => OpenD2
  | Sum.inr _ => Set.univ

private def sourceChartLift (a : SheetDom ι) (z : Euc 2) : SheetDom ι := by
  classical
  exact match a with
  | Sum.inl (i,x) => if h : z ∈ OpenD2 then Sum.inl (i,⟨z,Metric.ball_subset_closedBall h⟩)
      else Sum.inl (i,x)
  | Sum.inr (i,u) => Sum.inr (i,⟨sphereLocalParam4D u z,by
      unfold sphereLocalParam4D
      split_ifs
      · exact sphereS2HemispherePlus_mem_sphere z
      · exact sphereS2HemisphereMinusOriented_mem_sphere z⟩)

private lemma sourceChartDomain_open (a : SheetDom ι) : IsOpen (sourceChartDomain a) := by
  cases a
  · exact Metric.isOpen_ball
  · exact isOpen_univ

private lemma sourceChartMap_smooth (S : Stage2BalancedDETData P δ) (a : SheetDom ι) :
    ContMDiff (𝓘(ℝ,Euc2)) (𝓘(ℝ,Euc4)) ∞ (sourceChartMap S a) := by
  rcases a with ⟨i,x⟩|⟨i,u⟩
  · exact (S.F₁ i).contMDiff_extMap.comp
      (euc4ProdCLE.symm.contDiff.comp (contDiff_id.prodMk contDiff_const)).contMDiff
  · have hsm : ContDiff ℝ ∞ (sphereLocalParam4D u) := by
      unfold sphereLocalParam4D; split_ifs
      · exact contDiff_sphereS2HemispherePlus
      · exact contDiff_sphereS2HemisphereMinusOriented
    exact (S.G₁ i).contMDiff_extMap.comp (hsm.prodMk contDiff_const).contMDiff

private lemma sourceChartLift_center (a : SheetDom ι)
    (ha : sourceChartCenter a ∈ sourceChartDomain a) :
    sourceChartLift a (sourceChartCenter a) = a := by
  rcases a with ⟨i,x⟩|⟨i,u⟩
  · change (sourceChartLift (Sum.inl (i,x)) x.1) = _
    have hx : x.1 ∈ OpenD2 := ha
    simp [sourceChartLift,hx]
  · change Sum.inr (i,⟨sphereLocalParam4D u (sphereLocalCoord4D u),_⟩) = Sum.inr (i,u)
    apply congrArg Sum.inr
    refine Prod.ext rfl (Subtype.ext ?_)
    change sphereLocalParam4D u (sphereLocalCoord4D u) = u.1
    unfold sphereLocalCoord4D sphereLocalParam4D
    by_cases hz : 0 ≤ u.1 2
    · rw [ite_eq_left hz,ite_eq_left hz]
      change sphereS2HemispherePlus (sphereUPlus u) = u.1
      exact sphereS2HemispherePlus_uPlus (by linarith)
    · rw [ite_eq_right hz,ite_eq_right hz]
      change sphereS2HemisphereMinusOriented (sphereUMinus u) = u.1
      exact sphereS2HemisphereMinusOriented_uMinus (by linarith)

private lemma sourceChartMap_eq (S : Stage2BalancedDETData P δ) (a : SheetDom ι)
    {z : Euc 2} (hz : z ∈ sourceChartDomain a) :
    sourceChartMap S a z = sheetCore S.F₁ S.G₁ (sourceChartLift a z) := by
  rcases a with ⟨i,x⟩|⟨i,u⟩
  · change discCoreMap4D (S.F₁ i) z = sheetCore S.F₁ S.G₁ (sourceChartLift (Sum.inl (i,x)) z)
    have hz' : z ∈ OpenD2 := hz
    simpa [sourceChartLift,hz',sheetCore] using
      (discCoreMap4D_eq_core (S.F₁ i) ⟨z,Metric.ball_subset_closedBall hz'⟩)
  · let v : SphereS2 := ⟨sphereLocalParam4D u z,by
        unfold sphereLocalParam4D; split_ifs
        · exact sphereS2HemispherePlus_mem_sphere z
        · exact sphereS2HemisphereMinusOriented_mem_sphere z⟩
    change (S.G₁ i).extMap (v.1,0) = (S.G₁ i).core v
    exact (S.G₁ i).extMap_eq v ⟨0,mem_closedBall_self zero_le_one⟩

private lemma sourceChartLift_inj (a : SheetDom ι) :
    Set.InjOn (sourceChartLift a) (sourceChartDomain a) := by
  rcases a with ⟨i,x⟩|⟨i,u⟩
  · intro z hz w hw he
    change sourceChartLift (Sum.inl (i,x)) z = sourceChartLift (Sum.inl (i,x)) w at he
    have hz' : z ∈ OpenD2 := hz
    have hw' : w ∈ OpenD2 := hw
    have ht : (Sum.inl (i,⟨z,Metric.ball_subset_closedBall hz'⟩) : SheetDom ι) =
        Sum.inl (i,⟨w,Metric.ball_subset_closedBall hw'⟩) := by
      simpa [sourceChartLift,hz',hw'] using he
    exact congrArg Subtype.val (congrArg Prod.snd (Sum.inl.inj ht))
  · intro z hz w hw he
    change (Sum.inr (i,(⟨sphereLocalParam4D u z,_⟩ : SphereS2)) : SheetDom ι) =
      Sum.inr (i,(⟨sphereLocalParam4D u w,_⟩ : SphereS2)) at he
    have h := congrArg (fun y : ι × SphereS2 => y.2.1) (Sum.inr.inj he)
    change sphereLocalParam4D u z = sphereLocalParam4D u w at h
    unfold sphereLocalParam4D at h
    by_cases hs : 0 ≤ u.1 2
    · rw [ite_eq_left hs,ite_eq_left hs] at h
      exact sphereS2HemispherePlus_injective h
    · rw [ite_eq_right hs,ite_eq_right hs] at h
      have hval : (⟨sphereS2HemisphereMinusOriented z,sphereS2HemisphereMinusOriented_mem_sphere z⟩ : SphereS2) =
          ⟨sphereS2HemisphereMinusOriented w,sphereS2HemisphereMinusOriented_mem_sphere w⟩ := Subtype.ext h
      have h' := congrArg sphereUMinus hval
      rwa [sphereUMinus_sphereS2HemisphereMinusOriented,sphereUMinus_sphereS2HemisphereMinusOriented] at h'

/-- The exact Whitney boundary, obtained from the normalized original
disc/sphere strip formulas. -/
theorem whitney_boundary_in_guiding_circle
    (k : D.κ) {b : Bool} {δW : ControlRadius} {ρ : ℝ} {Φ : Euc4 → M}
    (W : FramedWhitneyDiscOnCollar4D r δW (K ∪ ⋃ i, Set.range (P.boundary i).map) ρ Φ)
    (hρ : 0 < ρ)
    (hF : ∀ s t : ℝ, |s| ≤ 1+ρ/4 → |t| < ρ/4 →
      Φ (parabSheetF (WithLp.toLp 2 ![s,t])) = D.orientedDiscStripMap k b (WithLp.toLp 2 ![s,t,(0:ℝ),0]))
    (hG : ∀ t s : ℝ, |s| ≤ 1+ρ/4 → |t| < ρ/4 →
      Φ (parabSheetG (WithLp.toLp 2 ![t,s])) = D.sphereStripMap k (WithLp.toLp 2 ![t,s,(0:ℝ),0])) :
    W.wCore '' (parabLens2D \ parabLensInt2D) ⊆ D.image k := by
  rintro _ ⟨p,⟨hp,hnot⟩,rfl⟩
  have hs : p 0 ∈ Set.Icc (-1:ℝ) 1 := abs_le.mp hp.1
  have hside : p 1 = p 0^2-1 ∨ p 1 = 1-p 0^2 := by
    by_contra h
    push Not at h
    have h1 : p 0^2-1 < p 1 := lt_of_le_of_ne hp.2.1 h.1.symm
    have h2 : p 1 < 1-p 0^2 := lt_of_le_of_ne hp.2.2 h.2
    have h3 : |p 0| < 1 := by rw [← sq_abs] at h1 h2; nlinarith [abs_nonneg (p 0)]
    exact hnot ⟨h3,h1,h2⟩
  unfold FramedWhitneyDiscOnCollar4D.wCore
  rcases hside with hlo|hhi
  · have hz : (WithLp.toLp 2 ![(0:ℝ),p 0,p 1,0] : Euc4) =
        parabSheetF (WithLp.toLp 2 ![p 0,(0:ℝ)]) := by ext j; fin_cases j <;> simp [parabSheetF,hlo]
    rw [hz,W.eq_parabSheetF (p 0) 0 (by linarith [W.hrtop_pos,hp.1])
      (by rw [abs_zero]; exact div_pos W.hrtop_pos (by norm_num)),hF (p 0) 0 (by linarith [hp.1]) (by rw [abs_zero]; exact div_pos hρ (by norm_num)),
      D.orientedDiscStripMap_on_arc]
    exact Or.inl ⟨Stage3MixedWhitneyArcs.stripClock (p 0) hs,(D.discStripMap_on_arc k (p 0) hs).symm⟩
  · have hz : (WithLp.toLp 2 ![(0:ℝ),p 0,p 1,0] : Euc4) =
        parabSheetG (WithLp.toLp 2 ![(0:ℝ),p 0]) := by ext j; fin_cases j <;> simp [parabSheetG,hhi]
    rw [hz,W.eq_parabSheetG 0 (p 0) (by linarith [W.hrtop_pos,hp.1])
      (by rw [abs_zero]; exact div_pos W.hrtop_pos (by norm_num)),hG 0 (p 0) (by linarith [hp.1]) (by rw [abs_zero]; exact div_pos hρ (by norm_num))]
    exact Or.inr ⟨Stage3MixedWhitneyArcs.stripClock (p 0) hs,(D.sphereStripMap_on_arc k (p 0) hs).symm⟩

/-- Finite exact external branch charts for a whole-generic Whitney
disc: one source chart per distinct actual source point; any hit of a
selected chart in its compact parameter domain occurs only at its
interior center and only in the strict Whitney interior. The chosen
charts satisfy the transversality, finiteness and no-double-branch
conditions consumed by the triple-elimination construction. -/
theorem exists_actual_external_hit_patches
    {δW : ControlRadius} {ρ : ℝ} {Φ : Euc4 → M}
    (W : FramedWhitneyDiscOnCollar4D r δW (K ∪ ⋃ i, Set.range (P.boundary i).map) ρ Φ)
    (hboundary : W.wCore '' (parabLens2D \ parabLensInt2D) ⊆ ⋃ l, D.image l)
    (htrD : ∀ p ∈ parabLensInt2D, ∀ i (x : ClosedD2),
      IsManifoldTransverseAt 4 W.wCore (discCoreMap4D (S.F₁ i)) p x.1)
    (htrG : ∀ p ∈ parabLensInt2D, ∀ i (u : SphereS2),
      IsManifoldTransverseAt 4 W.wCore (sphereLocalCoreMap4D (S.G₁ i) u) p (sphereLocalCoord4D u))
    (hnoDp : ∀ p ∈ parabLensInt2D, ∀ a d : SheetDom ι, a ≠ d →
      sheetCore S.F₁ S.G₁ a = sheetCore S.F₁ S.G₁ d → W.wCore p ≠ sheetCore S.F₁ S.G₁ a)
    (harc : ∀ p ∈ parabLensInt2D, ∀ l (t : unitInterval),
      W.wCore p ≠ D.discArc l t ∧ W.wCore p ≠ D.sphereArc l t)
    (hfinite : {pa : Euc 2 × SheetDom ι | pa.1 ∈ parabLensInt2D ∧
      W.wCore pa.1 = sheetCore S.F₁ S.G₁ pa.2}.Finite) :
    ∃ (n : ℕ) (source : Fin n → SheetDom ι)
      (surf : Fin n → Euc 2 → M) (c : Fin n → Euc 2) (rad : Fin n → ℝ),
      Function.Injective source ∧
      (∀ j, 0 < rad j) ∧
      (∀ j, ContMDiff (𝓘(ℝ,Euc2)) (𝓘(ℝ,Euc4)) ∞ (surf j)) ∧
      (∀ j, surf j (c j) = sheetCore S.F₁ S.G₁ (source j)) ∧
      (∀ p ∈ parabLensInt2D, ∀ a : SheetDom ι, W.wCore p = sheetCore S.F₁ S.G₁ a →
        ∃ j, source j = a ∧ W.wCore p = surf j (c j)) ∧
      (∀ j, ∀ p ∈ parabLens2D, ∀ y ∈ Metric.closedBall (c j) (rad j),
        W.wCore p = surf j y → p ∈ parabLensInt2D ∧ y = c j) ∧
      (∀ j, ∀ p ∈ parabLens2D, ∀ y ∈ Metric.closedBall (c j) (rad j),
        IsManifoldTransverseAt 4 W.wCore (surf j) p y) ∧
      (∀ j, {py : Euc 2 × Euc 2 | py.1 ∈ parabLens2D ∧
        py.2 ∈ Metric.closedBall (c j) (rad j) ∧ W.wCore py.1 = surf j py.2}.Finite) ∧
      (∀ j₁ j₂, ∀ y₁ ∈ Metric.closedBall (c j₁) (rad j₁), ∀ y₂ ∈ Metric.closedBall (c j₂) (rad j₂),
        (j₁ ≠ j₂ ∨ y₁ ≠ y₂) → surf j₁ y₁ = surf j₂ y₂ → ∀ p ∈ parabLens2D, W.wCore p ≠ surf j₁ y₁) := by
  classical
  let Hit : Set (Euc 2 × SheetDom ι) :=
    {pa | pa.1 ∈ parabLensInt2D ∧ W.wCore pa.1 = sheetCore S.F₁ S.G₁ pa.2}
  let T := Prod.snd '' Hit
  have hT : T.Finite := hfinite.image _
  let H := sheetCore S.F₁ S.G₁
  have hsrc (a : SheetDom ι) (ha : a ∈ T) :
      ∃ p ∈ parabLensInt2D, W.wCore p = H a := by
    obtain ⟨⟨p,z⟩,hz,he⟩ := ha
    change z = a at he
    subst z
    exact ⟨p,hz.1,hz.2⟩
  have hTinj : Set.InjOn H T := by
    intro a ha d hd he
    by_contra h
    obtain ⟨p,hp,hpa⟩ := hsrc a ha
    exact hnoDp p hp a d h he hpa
  have hArcClosed : IsClosed (⋃ l, D.image l) :=
    D.locallyFinite_image.isClosed_iUnion (fun k => (D.isCompact_image k).isClosed)
  have hcenter_clear (a : SheetDom ι) (ha : a ∈ T) : H a ∉ ⋃ l, D.image l := by
    obtain ⟨p,hp,hpa⟩ := hsrc a ha
    rw [← hpa]
    intro hb
    obtain ⟨l,hl⟩ := Set.mem_iUnion.mp hb
    rcases hl with ⟨t,ht⟩|⟨t,ht⟩
    · exact (harc p hp l t).1 ht.symm
    · exact (harc p hp l t).2 ht.symm
  have hcenterDom (a : SheetDom ι) (ha : a ∈ T) : sourceChartCenter a ∈ sourceChartDomain a := by
    rcases a with ⟨i,x⟩|⟨i,u⟩
    · change x.1 ∈ OpenD2
      by_contra hn
      have hnorm : ‖(x:Euc2)‖ = 1 :=
        le_antisymm (norm_le_one_of_closedD2 x) (not_lt.mp (mt mem_ball_zero_iff.mpr hn))
      let z : BoundaryS1 := ⟨x.1,mem_sphere_zero_iff_norm.mpr hnorm⟩
      have hz : boundaryS1ToD2 z = x := Subtype.ext rfl
      have hb : (S.F₁ i).core x ∈ Set.range (P.boundary i).map := by
        rw [← hz,(S.F₁ i).core_agrees_boundary z]; exact ⟨_,rfl⟩
      obtain ⟨p,hp,hpa⟩ := hsrc (Sum.inl (i,x)) ha
      change W.wCore p = (S.F₁ i).core x at hpa
      have hW : W.wCore p ∈ W.Ψ_W '' Metric.thickening W.r_W parabLens4D := by
        have hl := parabLensInt2D_subset_parabLens2D hp
        exact ⟨WithLp.toLp 2 ![(0:ℝ),p 0,p 1,0],
          Metric.self_subset_thickening W.hrW_pos _ ⟨rfl,rfl,hl.1,hl.2.1,hl.2.2⟩,rfl⟩
      exact Set.disjoint_left.mp W.disj_K hW (hpa.symm ▸ (Or.inr (Set.mem_iUnion.mpr ⟨i,hb⟩) :
        (S.F₁ i).core x ∈ K ∪ ⋃ i, Set.range (P.boundary i).map))
    · trivial
  let O (a : SheetDom ι) : Set M := ((⋃ l, D.image l) ∪ H '' (T \ {a}))ᶜ
  have hOopen (a : SheetDom ι) : IsOpen (O a) :=
    (hArcClosed.union ((hT.diff).image H).isClosed).isOpen_compl
  have hcenterO (a : SheetDom ι) (ha : a ∈ T) : H a ∈ O a := by
    intro hb
    rcases hb with he | ⟨d,hd,he⟩
    · exact hcenter_clear a ha he
    · exact hd.2 (hTinj hd.1 ha he)
  let V (a : SheetDom ι) := sourceChartDomain a ∩ sourceChartMap S a ⁻¹' O a
  have hVopen (a : SheetDom ι) : IsOpen (V a) :=
    (sourceChartDomain_open a).inter ((hOopen a).preimage (sourceChartMap_smooth S a).continuous)
  have hCV (a : SheetDom ι) (ha : a ∈ T) : sourceChartCenter a ∈ V a := by
    refine ⟨hcenterDom a ha,?_⟩
    change sourceChartMap S a (sourceChartCenter a) ∈ O a
    rw [sourceChartMap_eq S a (hcenterDom a ha),sourceChartLift_center a (hcenterDom a ha)]
    exact hcenterO a ha
  have hballs (a : T) : ∃ R : ℝ, 0 < R ∧ Metric.closedBall (sourceChartCenter a.1) R ⊆ V a.1 := by
    obtain ⟨R,hR,hsub⟩ := Metric.isOpen_iff.mp (hVopen a.1) _ (hCV a.1 a.2)
    exact ⟨R/2,half_pos hR,(Metric.closedBall_subset_ball (half_lt_self hR)).trans hsub⟩
  choose R hR hRsub using hballs
  letI : Finite T := hT.to_subtype
  letI : Fintype T := Fintype.ofFinite T
  let n := Fintype.card T
  let e : Fin n ≃ T := (Fintype.equivFin _).symm
  let a (j : Fin n) := (e j).1
  let surf (j : Fin n) := sourceChartMap S (a j)
  let c (j : Fin n) := sourceChartCenter (a j)
  let rad (j : Fin n) := R (e j)
  have ha_inj : Function.Injective a := fun j l he => e.injective (Subtype.ext he)
  have hcenter (j : Fin n) : surf j (c j) = H (a j) := by
    change sourceChartMap S (a j) (sourceChartCenter (a j)) = _
    rw [sourceChartMap_eq S (a j) (hcenterDom (a j) (e j).2),sourceChartLift_center (a j) (hcenterDom (a j) (e j).2)]
  have hcover (p : Euc 2) (hp : p ∈ parabLensInt2D) (z : SheetDom ι) (he : W.wCore p = H z) :
      ∃ j, a j = z ∧ W.wCore p = surf j (c j) := by
    have hz : z ∈ T := ⟨(p,z),⟨hp,he⟩,rfl⟩
    let j := e.symm ⟨z,hz⟩
    have hj : a j = z := congrArg Subtype.val (e.apply_symm_apply ⟨z,hz⟩)
    exact ⟨j,hj,by rw [hcenter,hj]; exact he⟩
  have hexact (j : Fin n) (p : Euc 2) (hp : p ∈ parabLens2D) (y : Euc 2) (hy : y ∈ Metric.closedBall (c j) (rad j))
      (he : W.wCore p = surf j y) : p ∈ parabLensInt2D ∧ y = c j := by
    have hyV := hRsub (e j) hy
    have ho : surf j y ∈ O (a j) := hyV.2
    have hpint : p ∈ parabLensInt2D := by
      by_contra h
      exact ho (Or.inl (he ▸ hboundary ⟨p,⟨hp,h⟩,rfl⟩))
    let z := sourceChartLift (a j) y
    have hzEq : surf j y = H z := sourceChartMap_eq S (a j) hyV.1
    have hzT : z ∈ T := ⟨(p,z),⟨hpint,he.trans hzEq⟩,rfl⟩
    have hza : z = a j := by
      by_contra h
      exact ho (Or.inr ⟨z,⟨hzT,h⟩,hzEq.symm⟩)
    have hcenterLift : sourceChartLift (a j) (c j) = a j :=
      sourceChartLift_center (a j) (hcenterDom (a j) (e j).2)
    have hyEq : y = c j := sourceChartLift_inj (a j) hyV.1
      (hcenterDom (a j) (e j).2) (hza.trans hcenterLift.symm)
    exact ⟨hpint,hyEq⟩
  refine ⟨n,a,surf,c,rad,ha_inj,fun j => hR (e j),fun j => sourceChartMap_smooth S (a j),hcenter,
    hcover,hexact,?_,?_,?_⟩
  · intro j p hp y hy he
    obtain ⟨hpint,hyEq⟩ := hexact j p hp y hy he
    subst y
    cases hau : a j with
    | inl z =>
      obtain ⟨i,x⟩ := z
      have hsurf : surf j = discCoreMap4D (S.F₁ i) := by change sourceChartMap S (a j) = _; rw [hau]; rfl
      have hc : c j = x.1 := by change sourceChartCenter (a j) = _; rw [hau]; rfl
      rw [hsurf,hc] at he ⊢
      exact htrD p hpint i x he
    | inr z =>
      obtain ⟨i,u⟩ := z
      have hsurf : surf j = sphereLocalCoreMap4D (S.G₁ i) u := by change sourceChartMap S (a j) = _; rw [hau]; rfl
      have hc : c j = sphereLocalCoord4D u := by change sourceChartCenter (a j) = _; rw [hau]; rfl
      rw [hsurf,hc] at he ⊢
      exact htrG p hpint i u he
  · intro j
    refine (hfinite.image (fun pa : Euc 2 × SheetDom ι => (pa.1,c j))).subset ?_
    rintro ⟨p,y⟩ ⟨hp,hy,he⟩
    obtain ⟨hpint,hyEq⟩ := hexact j p hp y hy he
    subst y
    refine ⟨(p,a j),⟨hpint,he.trans (hcenter j)⟩,rfl⟩
  · intro j₁ j₂ y₁ hy₁ y₂ hy₂ hne he p hp hw
    obtain ⟨hpint,hy₁c⟩ := hexact j₁ p hp y₁ hy₁ hw
    obtain ⟨_,hy₂c⟩ := hexact j₂ p hp y₂ hy₂ (hw.trans he)
    have hsurf_eq : surf j₁ (c j₁) = surf j₂ (c j₂) := by
      rw [← hy₁c,← hy₂c]
      exact he
    have heH : H (a j₁) = H (a j₂) :=
      (hcenter j₁).symm.trans (hsurf_eq.trans (hcenter j₂))
    have hj : j₁ = j₂ := ha_inj (hTinj (e j₁).2 (e j₂).2 heH)
    subst j₂
    exact hne.elim (fun h => h rfl) (fun h => h (hy₁c.trans hy₂c.symm))


/-- Public exact source chart data for the selected hit patches. -/
def stage3ActualSourceChartMap (S : Stage2BalancedDETData P δ) : SheetDom ι → Euc 2 → M :=
  sourceChartMap S

def stage3ActualSourceChartCenter : SheetDom ι → Euc 2 :=
  sourceChartCenter

def stage3ActualSourceChartDomain : SheetDom ι → Set (Euc 2) :=
  sourceChartDomain

lemma stage3ActualSourceChartMap_disc (i : ι) (x : ClosedD2) :
    stage3ActualSourceChartMap S (Sum.inl (i,x)) = discCoreMap4D (S.F₁ i) := rfl

lemma stage3ActualSourceChartMap_sphere (i : ι) (u : SphereS2) :
    stage3ActualSourceChartMap S (Sum.inr (i,u)) = sphereLocalCoreMap4D (S.G₁ i) u := rfl

lemma stage3ActualSourceChartCenter_disc (i : ι) (x : ClosedD2) :
    stage3ActualSourceChartCenter (Sum.inl (i,x)) = x.1 := rfl

lemma stage3ActualSourceChartCenter_sphere (i : ι) (u : SphereS2) :
    stage3ActualSourceChartCenter (Sum.inr (i,u)) = sphereLocalCoord4D u := rfl


theorem exists_actual_external_hit_patches_with_sources
    {δW : ControlRadius} {ρ : ℝ} {Φ : Euc4 → M}
    (W : FramedWhitneyDiscOnCollar4D r δW (K ∪ ⋃ i, Set.range (P.boundary i).map) ρ Φ)
    (hboundary : W.wCore '' (parabLens2D \ parabLensInt2D) ⊆ ⋃ l, D.image l)
    (htrD : ∀ p ∈ parabLensInt2D, ∀ i (x : ClosedD2),
      IsManifoldTransverseAt 4 W.wCore (discCoreMap4D (S.F₁ i)) p x.1)
    (htrG : ∀ p ∈ parabLensInt2D, ∀ i (u : SphereS2),
      IsManifoldTransverseAt 4 W.wCore (sphereLocalCoreMap4D (S.G₁ i) u) p (sphereLocalCoord4D u))
    (hnoDp : ∀ p ∈ parabLensInt2D, ∀ a d : SheetDom ι, a ≠ d →
      sheetCore S.F₁ S.G₁ a = sheetCore S.F₁ S.G₁ d → W.wCore p ≠ sheetCore S.F₁ S.G₁ a)
    (harc : ∀ p ∈ parabLensInt2D, ∀ l (t : unitInterval),
      W.wCore p ≠ D.discArc l t ∧ W.wCore p ≠ D.sphereArc l t)
    (hfinite : {pa : Euc 2 × SheetDom ι | pa.1 ∈ parabLensInt2D ∧
      W.wCore pa.1 = sheetCore S.F₁ S.G₁ pa.2}.Finite) :
    ∃ (n : ℕ) (source : Fin n → SheetDom ι)
      (surf : Fin n → Euc 2 → M) (c : Fin n → Euc 2) (rad : Fin n → ℝ),
      Function.Injective source ∧
      (∀ j, surf j = stage3ActualSourceChartMap S (source j)) ∧
      (∀ j, c j = stage3ActualSourceChartCenter (source j)) ∧
      (∀ j, Metric.closedBall (c j) (rad j) ⊆ stage3ActualSourceChartDomain (source j)) ∧
      (∀ j, 0 < rad j) ∧
      (∀ j, ContMDiff (𝓘(ℝ,Euc2)) (𝓘(ℝ,Euc4)) ∞ (surf j)) ∧
      (∀ j, surf j (c j) = sheetCore S.F₁ S.G₁ (source j)) ∧
      (∀ p ∈ parabLensInt2D, ∀ a : SheetDom ι, W.wCore p = sheetCore S.F₁ S.G₁ a →
        ∃ j, source j = a ∧ W.wCore p = surf j (c j)) ∧
      (∀ j, ∀ p ∈ parabLens2D, ∀ y ∈ Metric.closedBall (c j) (rad j),
        W.wCore p = surf j y → p ∈ parabLensInt2D ∧ y = c j) ∧
      (∀ j, ∀ p ∈ parabLens2D, ∀ y ∈ Metric.closedBall (c j) (rad j),
        IsManifoldTransverseAt 4 W.wCore (surf j) p y) ∧
      (∀ j, {py : Euc 2 × Euc 2 | py.1 ∈ parabLens2D ∧
        py.2 ∈ Metric.closedBall (c j) (rad j) ∧ W.wCore py.1 = surf j py.2}.Finite) ∧
      (∀ j₁ j₂, ∀ y₁ ∈ Metric.closedBall (c j₁) (rad j₁), ∀ y₂ ∈ Metric.closedBall (c j₂) (rad j₂),
        (j₁ ≠ j₂ ∨ y₁ ≠ y₂) → surf j₁ y₁ = surf j₂ y₂ → ∀ p ∈ parabLens2D, W.wCore p ≠ surf j₁ y₁) := by
  classical
  let Hit : Set (Euc 2 × SheetDom ι) :=
    {pa | pa.1 ∈ parabLensInt2D ∧ W.wCore pa.1 = sheetCore S.F₁ S.G₁ pa.2}
  let T := Prod.snd '' Hit
  have hT : T.Finite := hfinite.image _
  let H := sheetCore S.F₁ S.G₁
  have hsrc (a : SheetDom ι) (ha : a ∈ T) :
      ∃ p ∈ parabLensInt2D, W.wCore p = H a := by
    obtain ⟨⟨p,z⟩,hz,he⟩ := ha
    change z = a at he
    subst z
    exact ⟨p,hz.1,hz.2⟩
  have hTinj : Set.InjOn H T := by
    intro a ha d hd he
    by_contra h
    obtain ⟨p,hp,hpa⟩ := hsrc a ha
    exact hnoDp p hp a d h he hpa
  have hArcClosed : IsClosed (⋃ l, D.image l) :=
    D.locallyFinite_image.isClosed_iUnion (fun k => (D.isCompact_image k).isClosed)
  have hcenter_clear (a : SheetDom ι) (ha : a ∈ T) : H a ∉ ⋃ l, D.image l := by
    obtain ⟨p,hp,hpa⟩ := hsrc a ha
    rw [← hpa]
    intro hb
    obtain ⟨l,hl⟩ := Set.mem_iUnion.mp hb
    rcases hl with ⟨t,ht⟩|⟨t,ht⟩
    · exact (harc p hp l t).1 ht.symm
    · exact (harc p hp l t).2 ht.symm
  have hcenterDom (a : SheetDom ι) (ha : a ∈ T) : sourceChartCenter a ∈ sourceChartDomain a := by
    rcases a with ⟨i,x⟩|⟨i,u⟩
    · change x.1 ∈ OpenD2
      by_contra hn
      have hnorm : ‖(x:Euc2)‖ = 1 :=
        le_antisymm (norm_le_one_of_closedD2 x) (not_lt.mp (mt mem_ball_zero_iff.mpr hn))
      let z : BoundaryS1 := ⟨x.1,mem_sphere_zero_iff_norm.mpr hnorm⟩
      have hz : boundaryS1ToD2 z = x := Subtype.ext rfl
      have hb : (S.F₁ i).core x ∈ Set.range (P.boundary i).map := by
        rw [← hz,(S.F₁ i).core_agrees_boundary z]; exact ⟨_,rfl⟩
      obtain ⟨p,hp,hpa⟩ := hsrc (Sum.inl (i,x)) ha
      change W.wCore p = (S.F₁ i).core x at hpa
      have hW : W.wCore p ∈ W.Ψ_W '' Metric.thickening W.r_W parabLens4D := by
        have hl := parabLensInt2D_subset_parabLens2D hp
        exact ⟨WithLp.toLp 2 ![(0:ℝ),p 0,p 1,0],
          Metric.self_subset_thickening W.hrW_pos _ ⟨rfl,rfl,hl.1,hl.2.1,hl.2.2⟩,rfl⟩
      exact Set.disjoint_left.mp W.disj_K hW (hpa.symm ▸ (Or.inr (Set.mem_iUnion.mpr ⟨i,hb⟩) :
        (S.F₁ i).core x ∈ K ∪ ⋃ i, Set.range (P.boundary i).map))
    · trivial
  let O (a : SheetDom ι) : Set M := ((⋃ l, D.image l) ∪ H '' (T \ {a}))ᶜ
  have hOopen (a : SheetDom ι) : IsOpen (O a) :=
    (hArcClosed.union ((hT.diff).image H).isClosed).isOpen_compl
  have hcenterO (a : SheetDom ι) (ha : a ∈ T) : H a ∈ O a := by
    intro hb
    rcases hb with he | ⟨d,hd,he⟩
    · exact hcenter_clear a ha he
    · exact hd.2 (hTinj hd.1 ha he)
  let V (a : SheetDom ι) := sourceChartDomain a ∩ sourceChartMap S a ⁻¹' O a
  have hVopen (a : SheetDom ι) : IsOpen (V a) :=
    (sourceChartDomain_open a).inter ((hOopen a).preimage (sourceChartMap_smooth S a).continuous)
  have hCV (a : SheetDom ι) (ha : a ∈ T) : sourceChartCenter a ∈ V a := by
    refine ⟨hcenterDom a ha,?_⟩
    change sourceChartMap S a (sourceChartCenter a) ∈ O a
    rw [sourceChartMap_eq S a (hcenterDom a ha),sourceChartLift_center a (hcenterDom a ha)]
    exact hcenterO a ha
  have hballs (a : T) : ∃ R : ℝ, 0 < R ∧ Metric.closedBall (sourceChartCenter a.1) R ⊆ V a.1 := by
    obtain ⟨R,hR,hsub⟩ := Metric.isOpen_iff.mp (hVopen a.1) _ (hCV a.1 a.2)
    exact ⟨R/2,half_pos hR,(Metric.closedBall_subset_ball (half_lt_self hR)).trans hsub⟩
  choose R hR hRsub using hballs
  letI : Finite T := hT.to_subtype
  letI : Fintype T := Fintype.ofFinite T
  let n := Fintype.card T
  let e : Fin n ≃ T := (Fintype.equivFin _).symm
  let a (j : Fin n) := (e j).1
  let surf (j : Fin n) := sourceChartMap S (a j)
  let c (j : Fin n) := sourceChartCenter (a j)
  let rad (j : Fin n) := R (e j)
  have ha_inj : Function.Injective a := fun j l he => e.injective (Subtype.ext he)
  have hcenter (j : Fin n) : surf j (c j) = H (a j) := by
    change sourceChartMap S (a j) (sourceChartCenter (a j)) = _
    rw [sourceChartMap_eq S (a j) (hcenterDom (a j) (e j).2),sourceChartLift_center (a j) (hcenterDom (a j) (e j).2)]
  have hcover (p : Euc 2) (hp : p ∈ parabLensInt2D) (z : SheetDom ι) (he : W.wCore p = H z) :
      ∃ j, a j = z ∧ W.wCore p = surf j (c j) := by
    have hz : z ∈ T := ⟨(p,z),⟨hp,he⟩,rfl⟩
    let j := e.symm ⟨z,hz⟩
    have hj : a j = z := congrArg Subtype.val (e.apply_symm_apply ⟨z,hz⟩)
    exact ⟨j,hj,by rw [hcenter,hj]; exact he⟩
  have hexact (j : Fin n) (p : Euc 2) (hp : p ∈ parabLens2D) (y : Euc 2) (hy : y ∈ Metric.closedBall (c j) (rad j))
      (he : W.wCore p = surf j y) : p ∈ parabLensInt2D ∧ y = c j := by
    have hyV := hRsub (e j) hy
    have ho : surf j y ∈ O (a j) := hyV.2
    have hpint : p ∈ parabLensInt2D := by
      by_contra h
      exact ho (Or.inl (he ▸ hboundary ⟨p,⟨hp,h⟩,rfl⟩))
    let z := sourceChartLift (a j) y
    have hzEq : surf j y = H z := sourceChartMap_eq S (a j) hyV.1
    have hzT : z ∈ T := ⟨(p,z),⟨hpint,he.trans hzEq⟩,rfl⟩
    have hza : z = a j := by
      by_contra h
      exact ho (Or.inr ⟨z,⟨hzT,h⟩,hzEq.symm⟩)
    have hcenterLift : sourceChartLift (a j) (c j) = a j :=
      sourceChartLift_center (a j) (hcenterDom (a j) (e j).2)
    have hyEq : y = c j := sourceChartLift_inj (a j) hyV.1
      (hcenterDom (a j) (e j).2) (hza.trans hcenterLift.symm)
    exact ⟨hpint,hyEq⟩
  refine ⟨n,a,surf,c,rad,ha_inj,fun j => rfl,fun j => rfl,fun j y hy => (hRsub (e j) hy).1,fun j => hR (e j),fun j => sourceChartMap_smooth S (a j),hcenter,
    hcover,hexact,?_,?_,?_⟩
  · intro j p hp y hy he
    obtain ⟨hpint,hyEq⟩ := hexact j p hp y hy he
    subst y
    cases hau : a j with
    | inl z =>
      obtain ⟨i,x⟩ := z
      have hsurf : surf j = discCoreMap4D (S.F₁ i) := by change sourceChartMap S (a j) = _; rw [hau]; rfl
      have hc : c j = x.1 := by change sourceChartCenter (a j) = _; rw [hau]; rfl
      rw [hsurf,hc] at he ⊢
      exact htrD p hpint i x he
    | inr z =>
      obtain ⟨i,u⟩ := z
      have hsurf : surf j = sphereLocalCoreMap4D (S.G₁ i) u := by change sourceChartMap S (a j) = _; rw [hau]; rfl
      have hc : c j = sphereLocalCoord4D u := by change sourceChartCenter (a j) = _; rw [hau]; rfl
      rw [hsurf,hc] at he ⊢
      exact htrG p hpint i u he
  · intro j
    refine (hfinite.image (fun pa : Euc 2 × SheetDom ι => (pa.1,c j))).subset ?_
    rintro ⟨p,y⟩ ⟨hp,hy,he⟩
    obtain ⟨hpint,hyEq⟩ := hexact j p hp y hy he
    subst y
    refine ⟨(p,a j),⟨hpint,he.trans (hcenter j)⟩,rfl⟩
  · intro j₁ j₂ y₁ hy₁ y₂ hy₂ hne he p hp hw
    obtain ⟨hpint,hy₁c⟩ := hexact j₁ p hp y₁ hy₁ hw
    obtain ⟨_,hy₂c⟩ := hexact j₂ p hp y₂ hy₂ (hw.trans he)
    have hsurf_eq : surf j₁ (c j₁) = surf j₂ (c j₂) := by
      rw [← hy₁c,← hy₂c]
      exact he
    have heH : H (a j₁) = H (a j₂) :=
      (hcenter j₁).symm.trans (hsurf_eq.trans (hcenter j₂))
    have hj : j₁ = j₂ := ha_inj (hTinj (e j₁).2 (e j₂).2 heH)
    subst j₂
    exact hne.elim (fun h => h rfl) (fun h => h (hy₁c.trans hy₂c.symm))


#print axioms exists_actual_external_hit_patches_with_sources


/-- Actual tagged source represented by a selected external chart
coordinate. This excludes ambiguity from overlaps of source charts in
the ambient manifold. -/
def stage3ActualSourceChartLift (a : SheetDom ι) (q : Euc 2) : SheetDom ι :=
  sourceChartLift a q

theorem stage3ActualSourceChartLift_map_eq (a : SheetDom ι) {q : Euc 2}
    (hq : q ∈ stage3ActualSourceChartDomain a) :
    stage3ActualSourceChartMap S a q =
      sheetCore S.F₁ S.G₁ (stage3ActualSourceChartLift a q) :=
  sourceChartMap_eq S a hq

theorem stage3ActualSourceChartLift_inj (a : SheetDom ι) :
    Set.InjOn (stage3ActualSourceChartLift a) (stage3ActualSourceChartDomain a) :=
  sourceChartLift_inj a

theorem stage3ActualSourceChartLift_disc (i : ι) (x y : ClosedD2)
    (hy : y.1 ∈ OpenD2) :
    stage3ActualSourceChartLift (Sum.inl (i,x)) y.1 = Sum.inl (i,y) := by
  unfold stage3ActualSourceChartLift
  simp [sourceChartLift,hy]

theorem stage3ActualSourceChartLift_sphere (i : ι) (u v : SphereS2)
    {q : Euc 2} (hq : sphereLocalParam4D u q = v.1) :
    stage3ActualSourceChartLift (Sum.inr (i,u)) q = Sum.inr (i,v) := by
  change (Sum.inr (i,(⟨sphereLocalParam4D u q,_⟩ : SphereS2)) : SheetDom ι) = Sum.inr (i,v)
  exact congrArg Sum.inr (Prod.ext rfl (Subtype.ext hq))

theorem stage3ActualSourceChartCenter_lift (a : SheetDom ι)
    (ha : stage3ActualSourceChartCenter a ∈ stage3ActualSourceChartDomain a) :
    stage3ActualSourceChartLift a (stage3ActualSourceChartCenter a) = a :=
  sourceChartLift_center a ha

#print axioms stage3ActualSourceChartLift_map_eq
#print axioms stage3ActualSourceChartLift_inj

end ActualPatches

#print axioms whitney_boundary_in_guiding_circle
#print axioms exists_actual_external_hit_patches
end Poincare4DModern.Core
