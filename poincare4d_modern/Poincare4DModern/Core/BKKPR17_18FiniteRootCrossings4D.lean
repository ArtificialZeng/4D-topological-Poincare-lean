import Poincare4DModern.Core.BKKPR17_18PushOff4D
import Poincare4DModern.Core.OAIRootBaseMeridianTransport4D

/-! Finite compact smooth parameters of the actual root surface
(base and all punctured torus pieces). The seam circles are included
with a redundant second parameter; transversality preparation against
these parameters makes actual seam hits impossible by finiteness. -/
set_option autoImplicit false
noncomputable section
namespace Poincare4DModern.Core
open Set Function Metric Topology Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff

private def rootAngleBox : Set Euc2 :=
  {u | u 0 ∈ Icc (-Real.pi) Real.pi ∧ u 1 ∈ Icc (-Real.pi) Real.pi}

private lemma rootAngleBox_cpt : IsCompact rootAngleBox := by
  let f : ℝ × ℝ → Euc2 := fun p => WithLp.toLp 2 ![p.1,p.2]
  have hfc : Continuous f := by
    apply (EuclideanSpace.equiv (Fin 2) ℝ).symm.continuous.comp
    exact continuous_pi fun i => by
      fin_cases i
      · exact continuous_fst
      · exact continuous_snd
  have hEq : rootAngleBox = f '' (Icc (-Real.pi) Real.pi ×ˢ Icc (-Real.pi) Real.pi) := by
    ext x; constructor
    · intro hx
      refine ⟨(x 0,x 1),hx,?_⟩
      ext i; fin_cases i <;> rfl
    · rintro ⟨⟨a,c⟩,h,rfl⟩
      exact h
  rw [hEq]
  exact (isCompact_Icc.prod isCompact_Icc).image hfc

private lemma circle_angle_principal (θ : BoundaryS1) :
    ∃ t : ℝ, t ∈ Icc (-Real.pi) Real.pi ∧ rotAngle2D t torusBaseE0 = (θ:Euc2) := by
  let z : ℂ := ⟨(θ:Euc2) 0,(θ:Euc2) 1⟩
  have hzn : ‖z‖=1 := by
    have h1 := EuclideanSpace.norm_sq_eq (θ:Euc2)
    rw [Fin.sum_univ_two,mem_sphere_zero_iff_norm.mp θ.2] at h1
    simp only [Real.norm_eq_abs,sq_abs] at h1
    have h2 : ‖z‖ ^ 2 = ((θ:Euc2) 0)^2+((θ:Euc2) 1)^2 := by
      rw [Complex.sq_norm,Complex.normSq_apply]
      simp [z,sq]
    nlinarith [norm_nonneg z]
  refine ⟨z.arg,⟨(Complex.neg_pi_lt_arg z).le,Complex.arg_le_pi z⟩,?_⟩
  ext i; fin_cases i
  · simpa [rotAngle2D,torusBaseE0,z,hzn] using
      Complex.cos_arg (show z≠0 by intro h; rw [h,norm_zero] at hzn; norm_num at hzn)
  · simpa [rotAngle2D,torusBaseE0,z,hzn] using Complex.sin_arg z

private lemma rootAngle_cd : ContDiff ℝ ∞ (fun t : ℝ => rotAngle2D t torusBaseE0) :=
  contDiff_rotAngle2D.comp (contDiff_id.prodMk contDiff_const)

private def rootTorusZero (t : Euc2) : Euc4 :=
  torusThickMap (rotAngle2D (t 0) torusBaseE0) (rotAngle2D (t 1) torusBaseE0) 0

private lemma rootTorusZero_cd : ContDiff ℝ ∞ rootTorusZero := by
  unfold rootTorusZero torusThickMap
  simp only [PiLp.zero_apply,mul_zero,add_zero,one_smul]
  exact contDiff_euc2ProdToEuc4.comp
    ((rootAngle_cd.comp (EuclideanSpace.proj (𝕜 := ℝ) (0:Fin 2)).contDiff).prodMk
     (rootAngle_cd.comp (EuclideanSpace.proj (𝕜 := ℝ) (1:Fin 2)).contDiff))

private def rootTorusAngleDomain : Set Euc2 :=
  rootAngleBox ∩ {t | (1/16:ℝ) ≤
    ‖rotAngle2D (t 0) torusBaseE0-torusBaseE0‖^2+
    ‖rotAngle2D (t 1) torusBaseE0-torusBaseE0‖^2}

private lemma rootTorusAngleDomain_cpt : IsCompact rootTorusAngleDomain := by
  apply rootAngleBox_cpt.inter_right
  have h0 := (rootAngle_cd.continuous.comp (EuclideanSpace.proj (𝕜 := ℝ) (0:Fin 2)).continuous).sub
    (continuous_const : Continuous (fun _ : Euc2 => torusBaseE0))
  have h1 := (rootAngle_cd.continuous.comp (EuclideanSpace.proj (𝕜 := ℝ) (1:Fin 2)).continuous).sub
    (continuous_const : Continuous (fun _ : Euc2 => torusBaseE0))
  exact isClosed_le continuous_const ((h0.norm.pow 2).add (h1.norm.pow 2))

private lemma rootTorusZero_image : rootTorusZero '' rootTorusAngleDomain = modelPuncturedTorusCore := by
  ext q; constructor
  · rintro ⟨t,ht,rfl⟩
    let θ : BoundaryS1 := ⟨rotAngle2D (t 0) torusBaseE0,
      mem_sphere_zero_iff_norm.mpr (by rw [norm_rotAngle2D,norm_torusBaseE0])⟩
    let φ : BoundaryS1 := ⟨rotAngle2D (t 1) torusBaseE0,
      mem_sphere_zero_iff_norm.mpr (by rw [norm_rotAngle2D,norm_torusBaseE0])⟩
    exact ⟨(θ,φ),ht.2,rfl⟩
  · rintro ⟨⟨θ,φ⟩,h,rfl⟩
    obtain ⟨a,ha,hθ⟩ := circle_angle_principal θ
    obtain ⟨c,hc,hφ⟩ := circle_angle_principal φ
    let t : Euc2 := WithLp.toLp 2 ![a,c]
    refine ⟨t,⟨⟨ha,hc⟩,?_⟩,?_⟩
    · change (1/16:ℝ) ≤ ‖rotAngle2D a torusBaseE0-torusBaseE0‖^2+
        ‖rotAngle2D c torusBaseE0-torusBaseE0‖^2
      rw [hθ,hφ]; exact h
    · change torusThickMap (rotAngle2D a torusBaseE0) (rotAngle2D c torusBaseE0) 0=_
      rw [hθ,hφ]

private def rootBaseZero (u : Euc2) : Euc4 := euc2ProdToEuc4 (u,0)

private lemma rootBaseZero_cd : ContDiff ℝ ∞ rootBaseZero :=
  contDiff_euc2ProdToEuc4.comp (contDiff_id.prodMk contDiff_const)

private def rootBaseDomain (g : ℕ) : Set Euc2 :=
  ClosedD2 ∩ {u|∀ j : Fin g,punctureRadius g≤‖u-punctureCenter g j‖}

private lemma rootBaseDomain_cpt (g : ℕ) : IsCompact (rootBaseDomain g) := by
  apply (isCompact_closedBall (0:Euc2) 1).inter_right
  rw [show {u : Euc2 | ∀ j : Fin g,punctureRadius g≤‖u-punctureCenter g j‖} =
    ⋂ j : Fin g,{u : Euc2|punctureRadius g≤‖u-punctureCenter g j‖} by ext u; simp]
  exact isClosed_iInter fun j => isClosed_le continuous_const (continuous_id.sub continuous_const).norm

private lemma rootBaseZero_image (g : ℕ) (hg : 1≤g) :
    rootBaseZero '' rootBaseDomain g =
      handleToEuc4 '' (puncturedDiscBase g hg ∩ {p : StandardHandle|(p.2:Euc2)=0}) := by
  ext q; constructor
  · rintro ⟨u,hu,rfl⟩
    exact ⟨(⟨u,hu.1⟩,⟨0,mem_closedBall_self zero_le_one⟩),⟨hu.2,rfl⟩,rfl⟩
  · rintro ⟨p,⟨hp,hv⟩,rfl⟩
    refine ⟨p.1.1,⟨p.1.2,hp⟩,?_⟩
    change euc2ProdToEuc4 (p.1.1,0)=euc2ProdToEuc4 (p.1.1,p.2.1)
    rw [hv]

private def rootSeamZero (g : ℕ) (j : Fin g) (u : Euc2) : Euc4 :=
  rootBaseZero (punctureCenter g j+punctureRadius g • rotAngle2D (u 0) torusBaseE0)

private lemma rootSeamZero_cd (g : ℕ) (j : Fin g) : ContDiff ℝ ∞ (rootSeamZero g j) :=
  rootBaseZero_cd.comp (contDiff_const.add
    ((rootAngle_cd.comp (EuclideanSpace.proj (𝕜 := ℝ) (0:Fin 2)).contDiff).const_smul (punctureRadius g)))

private lemma rootSeamZero_sub (g : ℕ) (hg : 1≤g) (j : Fin g) (u : Euc2) :
    rootSeamZero g j u ∈ rootBaseZero '' rootBaseDomain g := by
  let v := punctureCenter g j+punctureRadius g • rotAngle2D (u 0) torusBaseE0
  have hv : ‖v-punctureCenter g j‖=punctureRadius g := by
    dsimp [v]
    rw [add_sub_cancel_left,norm_smul,Real.norm_eq_abs,abs_of_pos (punctureRadius_pos hg),
      norm_rotAngle2D,norm_torusBaseE0,mul_one]
  let p : StandardHandle := (⟨v,mem_closedBall_zero_iff.mpr
    (lt_trans (punctureBall_norm_lt_quarter hg j hv.le) (by norm_num)).le⟩,
    ⟨0,mem_closedBall_self zero_le_one⟩)
  have hp : p ∈ punctureSeam g j := hv
  have hP := punctureSeam_subset_puncturedDiscBase hg j hp
  exact ⟨v,⟨p.1.2,hP⟩,rfl⟩

private lemma rootSeamZero_hits (g : ℕ) (hg : 1≤g) (j : Fin g) {u : Euc2}
    (hu : ‖u-punctureCenter g j‖=punctureRadius g) :
    ∃ t ∈ rootAngleBox, rootSeamZero g j t = rootBaseZero u := by
  let θ : BoundaryS1 := ⟨(punctureRadius g)⁻¹ • (u-punctureCenter g j),by
    apply mem_sphere_zero_iff_norm.mpr
    rw [norm_smul,Real.norm_eq_abs,abs_inv,abs_of_pos (punctureRadius_pos hg),hu,
      inv_mul_cancel₀ (punctureRadius_pos hg).ne']⟩
  obtain ⟨a,ha,hθ⟩ := circle_angle_principal θ
  let t : Euc2 := WithLp.toLp 2 ![a,0]
  refine ⟨t,⟨ha,⟨by linarith [Real.pi_pos],Real.pi_pos.le⟩⟩,?_⟩
  change rootBaseZero (punctureCenter g j+punctureRadius g • rotAngle2D a torusBaseE0)=_
  rw [hθ]
  change rootBaseZero (punctureCenter g j+punctureRadius g • ((punctureRadius g)⁻¹ • (u-punctureCenter g j)))=_
  rw [smul_smul,mul_inv_cancel₀ (punctureRadius_pos hg).ne',one_smul,add_comm,sub_add_cancel]

private lemma rootTorusCore_subset : modelPuncturedTorusCore ⊆ modelPuncturedTorus4D := by
  rintro _ ⟨q,hq,rfl⟩
  exact ⟨(q,⟨0,mem_closedBall_self zero_le_one⟩),⟨hq,trivial⟩,rfl⟩

/-- Make a genuine moving cap meet the complete model root core in
finitely many points, without moving the attaching region or leaving
the open control room. It avoids every puncture seam. If a crossing
lies on the root's base piece it is strict; torus-piece crossings are
kept rather than silently assumed absent. -/
theorem SmoothModelSurfaceStage4D.exists_cap_finiteCore_crossings
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ,Euc4)) ∞ M]
    {K : Set M} {b b_D : FramedDiskBoundary M K}
    (S : SmoothModelSurfaceStage4D b) (D : SmoothCap4D b_D)
    (hBroot : Disjoint (range b_D.map) S.toThickened.thickening)
    (V : Set M) (hVo : IsOpen V)
    (hD_V : D.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2} ⊆ V)
    (hVK : Disjoint V K) (hVb : Disjoint V (range b_D.map))
    (hVrootB : Disjoint V (range b.map)) :
    ∃ D' : SmoothCap4D b_D,
      D'.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2} ⊆ V ∧
      (∀ p : attachingRegion, D'.disc.framing p.1=D.disc.framing p.1) ∧
      {u : ClosedD2 | D'.disc.core u ∈ S.toThickened.coreSurface}.Finite ∧
      (range D'.disc.core ∩ S.toThickened.coreSurface).Finite ∧
      (∀ j : Fin S.toThickened.genus, Disjoint (range D'.disc.core)
        (S.baseMap '' (handleToEuc4 '' (punctureSeam S.toThickened.genus j ∩
          {p : StandardHandle | (p.2:Euc2)=0})))) ∧
      (∀ u ∈ range D'.disc.core ∩ (S.baseMap '' (handleToEuc4 ''
          (puncturedDiscBase S.toThickened.genus S.genus_pos ∩ {p : StandardHandle | (p.2:Euc2)=0}))),
        ∃ p ∈ strictRootPuncturedBase S.toThickened.genus,
          S.baseMap (euc2ProdToEuc4 (p,0))=u) := by
  classical
  let g := S.toThickened.genus
  let I := Option (Fin g ⊕ Fin g)
  let e := Fintype.equivFin I
  let L := Fintype.card I
  let E : I → Euc2 → M
    | none => S.baseMap ∘ rootBaseZero
    | some (Sum.inl j) => S.torusMap j ∘ rootTorusZero
    | some (Sum.inr j) => S.baseMap ∘ rootSeamZero g j
  let KE : I → Set Euc2
    | none => rootBaseDomain g
    | some (Sum.inl _) => rootTorusAngleDomain
    | some (Sum.inr _) => rootAngleBox
  let UE : I → Set Euc2
    | none => rootBaseZero ⁻¹' S.baseOpenDom
    | some (Sum.inl j) => rootTorusZero ⁻¹' S.torusOpenDom j
    | some (Sum.inr j) => rootSeamZero g j ⁻¹' S.baseOpenDom
  have hBaseSub : rootBaseZero '' rootBaseDomain g ⊆ S.baseOpenDom := by
    rw [rootBaseZero_image g S.genus_pos]
    exact (image_mono inter_subset_left).trans S.base_subset_dom
  have hBaseCore : S.baseMap '' (rootBaseZero '' rootBaseDomain g) ⊆ S.toThickened.coreSurface := by
    rw [rootBaseZero_image g S.genus_pos,S.coreSurface_eq]
    exact subset_union_left
  have hTorSub : rootTorusZero '' rootTorusAngleDomain ⊆ modelPuncturedTorus4D := by
    rw [rootTorusZero_image]; exact rootTorusCore_subset
  have hKEc (i : I) : IsCompact (KE i) := by
    cases i with
    | none => exact rootBaseDomain_cpt g
    | some s =>
      cases s with
      | inl j => exact rootTorusAngleDomain_cpt
      | inr j => exact rootAngleBox_cpt
  have hUEo (i : I) : IsOpen (UE i) := by
    cases i with
    | none => exact S.isOpen_baseOpenDom.preimage rootBaseZero_cd.continuous
    | some s =>
      cases s with
      | inl j => exact (S.isOpen_torusOpenDom j).preimage rootTorusZero_cd.continuous
      | inr j => exact S.isOpen_baseOpenDom.preimage (rootSeamZero_cd g j).continuous
  have hKEUE (i : I) : KE i ⊆ UE i := by
    cases i with
    | none => exact fun u hu => hBaseSub ⟨u,hu,rfl⟩
    | some s =>
      cases s with
      | inl j => exact fun u hu => S.torus_subset_dom j (hTorSub ⟨u,hu,rfl⟩)
      | inr j => exact fun u _ => hBaseSub (rootSeamZero_sub g S.genus_pos j u)
  have hEcd (i : I) : ContMDiffOn (𝓘(ℝ,Euc2)) (𝓘(ℝ,Euc4)) ∞ (E i) (UE i) := by
    cases i with
    | none => exact S.contMDiffOn_baseMap.comp rootBaseZero_cd.contMDiff.contMDiffOn (fun _ h=>h)
    | some s =>
      cases s with
      | inl j => exact (S.contMDiffOn_torusMap j).comp rootTorusZero_cd.contMDiff.contMDiffOn (fun _ h=>h)
      | inr j => exact S.contMDiffOn_baseMap.comp (rootSeamZero_cd g j).contMDiff.contMDiffOn (fun _ h=>h)
  have hEK (i : I) : E i '' KE i ⊆ S.toThickened.coreSurface := by
    cases i with
    | none => exact fun x ⟨u,hu,hx⟩ => hBaseCore ⟨rootBaseZero u,⟨u,hu,rfl⟩,hx⟩
    | some s =>
      cases s with
      | inl j =>
        intro x hx
        rw [S.coreSurface_eq]
        right; apply mem_iUnion.mpr; refine ⟨j,?_⟩
        obtain ⟨u,hu,hx⟩ := hx
        exact ⟨rootTorusZero u,(rootTorusZero_image ▸ (show rootTorusZero u ∈ rootTorusZero '' rootTorusAngleDomain from ⟨u,hu,rfl⟩)),hx⟩
      | inr j =>
        rintro x ⟨u,hu,hx⟩
        exact hBaseCore ⟨rootSeamZero g j u,rootSeamZero_sub g S.genus_pos j u,hx⟩
  have hCover : S.toThickened.coreSurface ⊆ ⋃ i : I, E i '' KE i := by
    intro x hx
    rw [S.coreSurface_eq,←rootBaseZero_image g S.genus_pos] at hx
    rcases hx with hx | hx
    · obtain ⟨_,⟨u,hu,rfl⟩,rfl⟩ := hx
      exact mem_iUnion.mpr ⟨none,u,hu,rfl⟩
    · obtain ⟨j,hj⟩ := mem_iUnion.mp hx
      rw [←rootTorusZero_image] at hj
      obtain ⟨_,⟨u,hu,rfl⟩,rfl⟩ := hj
      exact mem_iUnion.mpr ⟨some (Sum.inl j),u,hu,rfl⟩
  obtain ⟨D',r,hr,hcoll,hD'V,_,_,_,hD'F⟩ :=
    exists_transverse_cap_perturbation D
      (E := fun i : Fin L => E (e.symm i)) (KE := fun i => KE (e.symm i)) (UE := fun i => UE (e.symm i))
      (fun i => hKEc (e.symm i)) (fun i => hUEo (e.symm i)) (fun i => hKEUE (e.symm i))
      (fun i => hEcd (e.symm i)) (fun i => hBroot.symm.mono_left
        ((hEK (e.symm i)).trans S.toThickened.coreSurface_subset)) V hVo hD_V hVK hVb
  have hF (i : I) :
      {p : ClosedD2 × Euc2 | p.2 ∈ KE i ∧ D'.disc.core p.1=E i p.2}.Finite := by
    simpa using hD'F (e i)
  have hPar : {u : ClosedD2 | D'.disc.core u ∈ S.toThickened.coreSurface}.Finite := by
    apply (Set.finite_iUnion fun i : I => (hF i).image Prod.fst).subset
    intro u hu
    obtain ⟨i,t,ht,heq⟩ := mem_iUnion.mp (hCover hu)
    exact mem_iUnion.mpr ⟨i,(u,t),⟨ht,heq.symm⟩,rfl⟩
  have hSeam (j : Fin g) (u : ClosedD2) (p : Euc2) (hp : ‖p-punctureCenter g j‖=punctureRadius g) :
      D'.disc.core u ≠ S.baseMap (rootBaseZero p) := by
    intro heq
    obtain ⟨t,ht,htp⟩ := rootSeamZero_hits g S.genus_pos j hp
    let f : ℕ → ClosedD2 × Euc2 := fun n => (u,WithLp.toLp 2 ![t 0,((n:ℝ)+1)⁻¹])
    have hfi : Injective f := by
      intro n m h
      have he := congrArg (fun a : ClosedD2 × Euc2 => a.2 1) h
      change ((n:ℝ)+1)⁻¹=((m:ℝ)+1)⁻¹ at he
      have he' := inv_injective he
      exact_mod_cast (add_right_cancel he')
    have hfsub : range f ⊆ {p' : ClosedD2 × Euc2 | p'.2 ∈ KE (some (Sum.inr j)) ∧
        D'.disc.core p'.1=E (some (Sum.inr j)) p'.2} := by
      rintro _ ⟨n,rfl⟩
      refine ⟨⟨ht.1,?_⟩,?_⟩
      · change ((n:ℝ)+1)⁻¹ ∈ Icc (-Real.pi) Real.pi
        have hn : (1:ℝ) ≤ (n:ℝ)+1 := by have h : (0:ℝ)≤(n:ℝ) := Nat.cast_nonneg n; linarith
        have hnn : (0:ℝ) ≤ ((n:ℝ)+1)⁻¹ := by positivity
        have h1 : ((n:ℝ)+1)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hn
        exact ⟨by linarith [Real.pi_pos],by linarith [Real.two_le_pi]⟩
      · change D'.disc.core u=S.baseMap (rootBaseZero
          (punctureCenter g j+punctureRadius g • rotAngle2D (t 0) torusBaseE0))
        rw [←htp] at heq
        exact heq
    exact (Set.infinite_range_of_injective hfi) ((hF (some (Sum.inr j))).subset hfsub)
  refine ⟨D',hD'V,fun p => (D'.disc.agrees_boundary p).trans (D.disc.agrees_boundary p).symm,hPar,?_,?_,?_⟩
  · apply (hPar.image D'.disc.core).subset
    rintro x ⟨⟨u,rfl⟩,hu⟩; exact ⟨u,hu,rfl⟩
  · intro j
    rw [Set.disjoint_left]
    rintro x ⟨u,rfl⟩ ⟨_,⟨p,⟨hp,hv⟩,rfl⟩,heq⟩
    apply hSeam j u p.1.1 hp
    change S.baseMap (euc2ProdToEuc4 (p.1.1,p.2.1)) = D'.disc.core u at heq
    rw [hv] at heq
    exact heq.symm
  · rw [←rootBaseZero_image g S.genus_pos]
    rintro x ⟨⟨u,rfl⟩,⟨_,⟨p,hp,rfl⟩,heq⟩⟩
    refine ⟨p,⟨?_,fun j => ?_⟩,heq⟩
    · by_contra h
      have hn : ‖p‖=1 := le_antisymm (mem_closedBall_zero_iff.mp hp.1) (not_lt.mp h)
      let q : attachingRegion := ⟨(⟨p,hp.1⟩,⟨0,mem_closedBall_self zero_le_one⟩),mem_sphere_zero_iff_norm.mpr hn⟩
      have hrootEq : S.baseMap (rootBaseZero p)=b.map q := S.agrees_b q
      have hDroot : D'.disc.core u ∈ range b.map := ⟨q,hrootEq.symm.trans heq⟩
      by_cases hui : u.1 ∈ OpenD2
      · exact Set.disjoint_left.mp hVrootB
          (hD'V ⟨(u,⟨0,mem_closedBall_self zero_le_one⟩),hui,rfl⟩) hDroot
      · have hnu : ‖u.1‖=1 := le_antisymm (mem_closedBall_zero_iff.mp u.2)
          (le_of_not_gt (fun h' => hui (mem_ball_zero_iff.mpr h')))
        let q' : attachingRegion := ⟨(u,⟨0,mem_closedBall_self zero_le_one⟩),mem_sphere_zero_iff_norm.mpr hnu⟩
        exact Set.disjoint_left.mp hBroot ⟨q',(D'.disc.agrees_boundary q').symm⟩
          (S.toThickened.coreSurface_subset (hBaseCore ⟨rootBaseZero p,⟨p,hp,rfl⟩,heq⟩))
    · exact lt_of_le_of_ne (hp.2 j) (fun h => hSeam j u p h.symm heq.symm)

end Poincare4DModern.Core

#print axioms Poincare4DModern.Core.SmoothModelSurfaceStage4D.exists_cap_finiteCore_crossings
