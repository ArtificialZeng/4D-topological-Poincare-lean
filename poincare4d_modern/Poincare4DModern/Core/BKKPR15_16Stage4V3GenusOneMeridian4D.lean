import Poincare4DModern.Core.BKKPR15_16Stage4V3ModelCollar4D
import Poincare4DModern.Core.BKKPR15_16Stage4V3Meridian_NonVacuity4D
import Poincare4DModern.Core.BKKPR15_16Stage4V3NormalReparam4D
import Poincare4DModern.Core.BKKPR15_16Stage4V3GeneralPatch4D

/-! The concrete regular meridian in the actual genus-one inversion/
torus chart, with the exact normalized product patch and full clearance
from the root away from that patch and from the entire protected collar.
The construction does not assume the normalizer fixes any annulus
inside the unit disk. -/

set_option autoImplicit false
noncomputable section
namespace Poincare4DModern.Core
open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff

private lemma nvV3_fst_coord_le (z : Euc4) :
    z 0 ≤ ‖euc4FstCLM z‖ := by
  change (euc4FstCLM z) 0 ≤ ‖euc4FstCLM z‖
  exact (le_abs_self _).trans (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le (euc4FstCLM z) 0)

lemma nvV3_raw_dom (z : Euc4) (h₁ : (1/4:ℝ)<z 0)
    (h₂ : ‖euc4SndCLM z‖<3/2) : z ∈ modelBaseDomA3 := by
  exact ⟨by linarith [nvV3_fst_coord_le z],h₂⟩

private lemma nvV3_chord_norm (z : Euc4) (h₁ : (1/4:ℝ)<z 0) :
    ‖euc4FstCLM (invertBaseA3 z)‖ < 1/16 := by
  rw [norm_invertBaseA3_first,div_lt_iff₀ (by linarith [nvV3_fst_coord_le z])]
  linarith [nvV3_fst_coord_le z]

private lemma nvV3_invert_snd (z : Euc4) :
    euc4SndCLM (invertBaseA3 z) = euc4SndCLM z := by
  unfold invertBaseA3
  change (euc4ToEuc2Prod (euc2ProdToEuc4 _)).2=_
  rw [euc4ToEuc2Prod_euc2ProdToEuc4]

private lemma nvV3_raw_eq (z : Euc4) :
    genusOneBaseMapA3 z = torusChordMap
      (euc2ProdToEuc4
        (euc4FstCLM (invertBaseA3 z), euc4SndCLM z)) := by
  unfold genusOneBaseMapA3
  rw [Function.comp_apply,← nvV3_invert_snd z]
  exact congrArg torusChordMap (euc2ProdToEuc4_euc4ToEuc2Prod (invertBaseA3 z)).symm

/-- The entire meridian sphere stays in the positive-positive torus quadrant,
including the closing portion where its normal radius may exceed one. -/
theorem nvV3_raw_positive (z : Euc4) (h₁ : (1/4:ℝ)<z 0)
    (h₂ : ‖euc4SndCLM z‖<3/2) :
    0 < (genusOneBaseMapA3 z) 0 ∧ 0 < (genusOneBaseMapA3 z) 2 := by
  let q := euc4FstCLM (invertBaseA3 z)
  let v := euc4SndCLM z
  have hq : ‖q‖ < 1/16 := nvV3_chord_norm z h₁
  have hq_i (i : Fin 2) : |q i|<1/16 :=
    (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le q i).trans_lt hq
  have hv_i (i : Fin 2) : |v i|<3/2 :=
    (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le v i).trans_lt h₂
  rw [nvV3_raw_eq]
  change 0 < (1+(1/4:ℝ)*v 0)*(1-(q 0)^2/2) ∧
    0 < (1+(1/4:ℝ)*v 1)*(1-(q 1)^2/2)
  constructor <;> apply mul_pos
  · linarith [(abs_lt.mp (hv_i 0)).1]
  · have h := pow_le_pow_left₀ (abs_nonneg (q 0)) (hq_i 0).le 2
    rw [sq_abs] at h
    nlinarith
  · linarith [(abs_lt.mp (hv_i 1)).1]
  · have h := pow_le_pow_left₀ (abs_nonneg (q 1)) (hq_i 1).le 2
    rw [sq_abs] at h
    nlinarith

/-- A source point with the above support never lies in the punctured
torus piece, irrespective of its full normal coordinate. -/
theorem nvV3_raw_not_torus (z : Euc4) (h₁ : (1/4:ℝ)<z 0)
    (h₂ : ‖euc4SndCLM z‖<3/2) :
    genusOneBaseMapA3 z ∉ modelPuncturedTorus4D := by
  intro h
  let q := euc4FstCLM (invertBaseA3 z)
  let v := euc4SndCLM z
  have hq : ‖q‖<1/16 := nvV3_chord_norm z h₁
  have hq' : ‖q‖<1 := by linarith
  obtain ⟨_,_,_,hInv⟩ := chordMap_bounds_A3 hq' h₂
  have hInv' : torusThickInvV (genusOneBaseMapA3 z) = v := by
    rw [nvV3_raw_eq]
    exact hInv
  obtain ⟨⟨⟨θ,φ⟩,w⟩,hw,heq⟩ := h
  have hV := (torusThickInv_leftInverse (mem_sphere_zero_iff_norm.mp θ.2)
    (mem_sphere_zero_iff_norm.mp φ.2) (mem_closedBall_zero_iff.mp w.2)).2.2
  change torusThickMap θ.1 φ.1 w.1 = genusOneBaseMapA3 z at heq
  rw [heq,hInv'] at hV
  have hv : ‖v‖≤1 := by rw [hV]; exact mem_closedBall_zero_iff.mp w.2
  let v' : ClosedD2 := ⟨v,mem_closedBall_zero_iff.mpr hv⟩
  have hz : torusChordMap (euc2ProdToEuc4 (q,v'.1)) ∈ modelPuncturedTorus4D := by
    rw [← nvV3_raw_eq z]
    exact ⟨((θ,φ),w),hw,heq⟩
  have hbad := (chordMap_model_iff_A3 hq' v').mp hz
  linarith

private lemma nvV3_center_norm : ‖nvV3Center‖ = (1/3:ℝ) := by
  have h : ‖nvV3Center‖^2=(1/3:ℝ)^2 := by
    rw [EuclideanSpace.norm_sq_eq,Fin.sum_univ_two]
    simp [nvV3Center]
  nlinarith [norm_nonneg nvV3Center]

lemma nvV3_punctureRadius_one {g : ℕ} (hg : g=1) :
    punctureRadius g = (1/16:ℝ) := by subst g; norm_num [punctureRadius]

lemma nvV3_punctureCenter_one {g : ℕ} (hg : g=1) (j : Fin g) :
    punctureCenter g j = 0 := by
  subst g
  have hj : j.1=0 := by omega
  ext i; fin_cases i
  · change -(1/8:ℝ)+(2*(j.1:ℝ)+1)/(8*(1:ℕ))=0
    rw [hj]
    norm_num
  · rfl

lemma nvV3_normalizer_closed_ranges (ψ : SmoothEucDiffeo 2)
    (houter : ∀ x : Euc2, 1≤‖x‖ → ψ.toEquiv x=x)
    (hhole : ∀ x : Euc2, ‖x‖≤1/16 → ψ.toEquiv x=x) :
    (∀ x, ‖ψ.toEquiv x‖≤1 ↔ ‖x‖≤1) ∧
    (∀ x, 1/16≤‖ψ.toEquiv x‖ ↔ 1/16≤‖x‖) ∧
    (∀ x, ‖ψ.toEquiv x‖<1 ↔ ‖x‖<1) ∧
    (∀ x, 1/16<‖ψ.toEquiv x‖ ↔ 1/16<‖x‖) := by
  have hSame (x : Euc2) (h : ψ.toEquiv (ψ.toEquiv x) = ψ.toEquiv x) : ψ.toEquiv x=x :=
    ψ.toEquiv.injective h
  have houtle (x : Euc2) : ‖ψ.toEquiv x‖ ≤ 1 ↔ ‖x‖≤1 := by
    constructor
    · intro hx
      by_contra! hh
      rw [houter x hh.le] at hx
      linarith
    · intro hx
      by_contra! hh
      rw [hSame x (houter _ hh.le)] at hh
      linarith
  have houtlt (x : Euc2) : ‖ψ.toEquiv x‖ < 1 ↔ ‖x‖<1 := by
    constructor
    · intro hx
      by_contra! hh
      rw [houter x hh] at hx
      linarith
    · intro hx
      by_contra! hh
      rw [hSame x (houter _ hh)] at hh
      linarith
  have hholele (x : Euc2) : ‖ψ.toEquiv x‖≤1/16 ↔ ‖x‖≤1/16 := by
    constructor
    · intro hx
      rwa [hSame x (hhole _ hx)] at hx
    · intro hx
      rwa [hhole x hx]
  have hholelt (x : Euc2) : ‖ψ.toEquiv x‖<1/16 ↔ ‖x‖<1/16 := by
    constructor
    · intro hx
      rwa [hSame x (hhole _ hx.le)] at hx
    · intro hx
      rwa [hhole x hx.le]
  exact ⟨houtle,fun x => by simpa only [not_lt] using not_congr (hholelt x),
    houtlt,fun x => by simpa only [not_le] using not_congr (hholele x)⟩

/-- A full offpatch point in our raw sphere chart avoids the actual root
thickening, after the arbitrary disk normalization (not an assumption of
clearance from an arbitrary root). -/
theorem nvV3_raw_not_root
    (S : SmoothModelSurfaceStage4D genusOneBaseBoundaryA3) (hg : S.toThickened.genus=1)
    (ψ : SmoothEucDiffeo 2)
    (houter : ∀ x : Euc2, 1≤‖x‖ → ψ.toEquiv x=x)
    (hhole : ∀ x : Euc2, ‖x‖≤1/16 → ψ.toEquiv x=x)
    (hbase : S.baseMap = fun z => genusOneBaseMapA3 (euc2ProdToEuc4
      (ψ.toEquiv (euc4FstCLM z),euc4SndCLM z)))
    (htorus : ∀ j, S.torusMap j=id)
    (z : Euc4) (h₁ : (1/4:ℝ)<z 0) (h₂ : ‖euc4SndCLM z‖<3/2)
    (hoff : 2<z 0 ∨ 1<‖euc4SndCLM z‖) :
    genusOneBaseMapA3 z ∉ S.toThickened.thickening := by
  intro h
  rw [S.thickening_eq] at h
  rcases h with ⟨_,⟨p,hp,rfl⟩,heq⟩ | h
  · let y := euc2ProdToEuc4 (ψ.toEquiv p.1.1,p.2.1)
    have hp₁ : ‖p.1.1‖≤1 := mem_closedBall_zero_iff.mp p.1.2
    have hp₂ : ‖p.2.1‖≤1 := mem_closedBall_zero_iff.mp p.2.2
    have hp₀ : 1/16≤‖p.1.1‖ := by
      let j : Fin S.toThickened.genus := (0:Fin 1).cast hg.symm
      have hs := hp j
      rw [nvV3_punctureRadius_one hg,nvV3_punctureCenter_one hg j,sub_zero] at hs
      exact hs
    obtain ⟨hUnit,hHole,_,_⟩ := nvV3_normalizer_closed_ranges ψ houter hhole
    have hy₀ : 1/16≤‖euc4FstCLM y‖ := by
      change 1/16≤‖(euc4ToEuc2Prod (euc2ProdToEuc4 _)).1‖
      rw [euc4ToEuc2Prod_euc2ProdToEuc4]
      exact (hHole _).mpr hp₀
    have hy₁ : ‖euc4FstCLM y‖≤1 := by
      change ‖(euc4ToEuc2Prod (euc2ProdToEuc4 _)).1‖≤1
      rw [euc4ToEuc2Prod_euc2ProdToEuc4]
      exact (hUnit _).mpr hp₁
    have hy₂ : ‖euc4SndCLM y‖≤1 := by
      change ‖(euc4ToEuc2Prod (euc2ProdToEuc4 _)).2‖≤1
      rw [euc4ToEuc2Prod_euc2ProdToEuc4]
      exact hp₂
    rw [hbase] at heq
    change genusOneBaseMapA3 (euc2ProdToEuc4
      (ψ.toEquiv (euc4ToEuc2Prod (euc2ProdToEuc4 _)).1,
        (euc4ToEuc2Prod (euc2ProdToEuc4 _)).2)) = _ at heq
    rw [euc4ToEuc2Prod_euc2ProdToEuc4] at heq
    have hyz : y=z := genusOneBaseA3_injOn ⟨by linarith,by linarith⟩
      (nvV3_raw_dom z h₁ h₂) heq
    rw [hyz] at hy₁ hy₂
    rcases hoff with h | h
    · linarith [nvV3_fst_coord_le z]
    · linarith
  · rcases mem_iUnion.mp h with ⟨j,hj⟩
    rw [htorus j,Set.image_id] at hj
    exact nvV3_raw_not_torus z h₁ h₂ hj

/-- If a raw source point lies on the collar, all its original coordinates
satisfy the literal collar radius bounds. This is a full-frame statement. -/
theorem nvV3_raw_collar_bounds (z : Euc4) (h₁ : (1/4:ℝ)<z 0)
    (h₂ : ‖euc4SndCLM z‖<3/2)
    (hz : genusOneBaseMapA3 z ∈ range nvV3OuterCollar.collarMap) :
    (1/2:ℝ)≤‖euc4FstCLM z‖ ∧ ‖euc4FstCLM z‖≤2 ∧ ‖euc4SndCLM z‖≤1 := by
  obtain ⟨p,heq⟩ := hz
  rw [nvV3OuterCollar_exact] at heq
  let y := euc2ProdToEuc4 ((2:ℝ) • p.1.1.1,p.1.2.1)
  have hy₀ : ‖euc4FstCLM y‖=2*‖p.1.1.1‖ := by
    change ‖(euc4ToEuc2Prod (euc2ProdToEuc4 _)).1‖=_
    rw [euc4ToEuc2Prod_euc2ProdToEuc4,norm_smul,Real.norm_eq_abs,abs_of_pos (by norm_num)]
  have hy₂ : ‖euc4SndCLM y‖≤1 := by
    change ‖(euc4ToEuc2Prod (euc2ProdToEuc4 _)).2‖≤1
    rw [euc4ToEuc2Prod_euc2ProdToEuc4]
    exact mem_closedBall_zero_iff.mp p.1.2.2
  have hLo : (1/4:ℝ) ≤ ‖p.1.1.1‖ := p.2
  have hHi : ‖p.1.1.1‖ ≤ 1 := mem_closedBall_zero_iff.mp p.1.1.2
  have hyz : y=z := genusOneBaseA3_injOn ⟨by linarith,by linarith⟩
    (nvV3_raw_dom z h₁ h₂) heq
  rw [← hyz]
  exact ⟨by linarith,by linarith,hy₂⟩

/-- Concrete root-meridian construction in the actual A3 genus-one model
chart, including the entire closed collar avoidance. For the normalized
model the centre is the inverse-normalizer image of the fixed original
centre; a small smooth reparametrization of the normal fibre produces
the exact affine patch in the normalized coordinates. -/
theorem exists_genusOne_root_meridian_v3
    (S : SmoothModelSurfaceStage4D genusOneBaseBoundaryA3) (hg : S.toThickened.genus=1)
    (ψ : SmoothEucDiffeo 2)
    (houter : ∀ x : Euc2, 1≤‖x‖ → ψ.toEquiv x=x)
    (hhole : ∀ x : Euc2, ‖x‖≤1/16 → ψ.toEquiv x=x)
    (hbase : S.baseMap = fun z => genusOneBaseMapA3 (euc2ProdToEuc4
      (ψ.toEquiv (euc4FstCLM z),euc4SndCLM z)))
    (htorus : ∀ j, S.torusMap j=id) :
    ∃ (D : CInfFramedSphere Euc4 ∅) (c : Euc2) (ρ : ℝ) (patch : C(ClosedD2,SphereS2)),
      0<ρ ∧ ‖c‖+ρ<1 ∧
      (∀ j : Fin S.toThickened.genus, punctureRadius S.toThickened.genus + ρ <
        ‖c-punctureCenter S.toThickened.genus j‖) ∧
      IsEmbedding patch ∧ patch ⟨0,mem_closedBall_self zero_le_one⟩=v3MeridianPole ∧
      (∀ w v, Function.Bijective (fderiv ℝ
        (chartAt Euc4 (D.framing (w,v)) ∘ sphereLocalFramedMap4D D w)
        (euc2ProdToEuc4 (sphereLocalCoord4D w,v.1)))) ∧
      (∀ u v : ClosedD2, D.framing (patch u,v) =
        S.baseMap (euc2ProdToEuc4 (c+ρ•v.1,u.1))) ∧
      Disjoint (D.framing '' {p : SphereS2 × ClosedD2 | p.1 ∉ range patch}) S.toThickened.thickening ∧
      Disjoint (range D.framing) (range nvV3OuterCollar.collarMap) ∧
      (∀ z ∈ range D.framing, (0:ℝ)<z 0 ∧ (0:ℝ)<z 2) := by
  obtain ⟨D₀,τ,patch,hτ,hτle,hpatch,hPole,hD₀reg,hPatch,hClose,hSupp⟩ :=
    v3_meridian_euclidean_nonvacuous
  let c := ψ.toEquiv.symm nvV3Center
  have hc : ψ.toEquiv c=nvV3Center := ψ.toEquiv.apply_symm_apply _
  obtain ⟨_,_,hUnit,hHole⟩ := nvV3_normalizer_closed_ranges ψ houter hhole
  have hc₁ : ‖c‖<1 := (hUnit c).mp (by rw [hc,nvV3_center_norm]; norm_num)
  have hc₀ : 1/16<‖c‖ := (hHole c).mp (by rw [hc,nvV3_center_norm]; norm_num)
  let R := min (1-‖c‖) (‖c‖-1/16)
  have hR : 0<R := lt_min (sub_pos.mpr hc₁) (sub_pos.mpr hc₀)
  obtain ⟨ρ,hρ,hρR,a,ha0,ha,hAff⟩ :=
    exists_normalized_patch_fibre_v3 ψ nvV3Center hτ hR
  have hRoom : ‖c‖+ρ<1 := by
    have h := hρR.trans_le (min_le_left (1-‖c‖) (‖c‖-1/16))
    linarith
  have hPunct : ∀ j : Fin S.toThickened.genus, punctureRadius S.toThickened.genus + ρ <
        ‖c-punctureCenter S.toThickened.genus j‖ := by
    intro j
    rw [nvV3_punctureRadius_one hg,nvV3_punctureCenter_one hg j,sub_zero]
    have h := hρR.trans_le (min_le_right (1-‖c‖) (‖c‖-1/16))
    linarith
  obtain ⟨Dn,hN,hNreg⟩ := exists_regular_sphere_normal_reparam_v3 D₀ a ha hD₀reg
  have hSuppN (w : SphereS2) (v : ClosedD2) :
      (1/4:ℝ)<(Dn.framing (w,v)) 0 ∧ ‖euc4SndCLM (Dn.framing (w,v))‖<3/2 := by
    rw [hN]
    exact ⟨(hSupp w ⟨a.toEquiv v.1,ha v.2⟩).1,(hSupp w ⟨a.toEquiv v.1,ha v.2⟩).2.1⟩
  have hDom : range Dn.framing ⊆ modelBaseDomA3 := by
    rintro _ ⟨⟨w,v⟩,rfl⟩
    exact nvV3_raw_dom _ (hSuppN w v).1 (hSuppN w v).2
  obtain ⟨D,hD,hDreg⟩ := exists_regular_sphere_chart_transport_v3 Dn
    isOpen_modelBaseDomA3 genusOneBaseA3_smooth genusOneBaseA3_bijective_fderiv
    genusOneBaseA3_injOn hDom (K := ∅) (disjoint_empty _) hNreg
  have hNpatch (u v : ClosedD2) :
      Dn.framing (patch u,v) =
        euc2ProdToEuc4 (nvV3Center+τ • a.toEquiv v.1,u.1) := by
    rw [hN,hPatch]
  have hNclose (w : SphereS2) (v : ClosedD2) (hw : w ∉ range patch) :
      2<(Dn.framing (w,v)) 0 ∨ 1<‖euc4SndCLM (Dn.framing (w,v))‖ := by
    rw [hN]
    exact hClose w ⟨a.toEquiv v.1,ha v.2⟩ hw
  refine ⟨D,c,ρ,patch,hρ,hRoom,hPunct,hpatch,hPole,hDreg,?_,?_,?_,?_⟩
  · intro u v
    rw [hD,hNpatch,hAff,hbase]
    change genusOneBaseMapA3 (euc2ProdToEuc4 (ψ.toEquiv (c+ρ•v.1),u.1)) =
      genusOneBaseMapA3 (euc2ProdToEuc4
        (ψ.toEquiv (euc4ToEuc2Prod (euc2ProdToEuc4 _)).1,
         (euc4ToEuc2Prod (euc2ProdToEuc4 _)).2))
    rw [euc4ToEuc2Prod_euc2ProdToEuc4]
  · rw [disjoint_left]
    rintro _ ⟨⟨w,v⟩,hw,rfl⟩ hz
    rw [hD] at hz
    exact nvV3_raw_not_root S hg ψ houter hhole hbase htorus _ 
      (hSuppN w v).1 (hSuppN w v).2 (hNclose w v hw) hz
  · rw [disjoint_left]
    rintro _ ⟨⟨w,v⟩,rfl⟩ hz
    rw [hD] at hz
    obtain ⟨hLo,hHi,hNorm⟩ := nvV3_raw_collar_bounds _
      (hSuppN w v).1 (hSuppN w v).2 hz
    by_cases hw : w ∈ range patch
    · obtain ⟨u,rfl⟩ := hw
      rw [hNpatch] at hLo
      change 1/2 ≤ ‖(euc4ToEuc2Prod (euc2ProdToEuc4 _)).1‖ at hLo
      rw [euc4ToEuc2Prod_euc2ProdToEuc4] at hLo
      have hNv : ‖a.toEquiv v.1‖≤1 := mem_closedBall_zero_iff.mp (ha v.2)
      have h : ‖nvV3Center+τ • a.toEquiv v.1‖≤1/3+τ := by
        calc
          ‖nvV3Center+τ • a.toEquiv v.1‖ ≤ ‖nvV3Center‖+‖τ • a.toEquiv v.1‖ := norm_add_le _ _
          _ = 1/3+τ*‖a.toEquiv v.1‖ := by rw [nvV3_center_norm,norm_smul,Real.norm_eq_abs,abs_of_pos hτ]
          _ ≤ _ := by linarith [mul_le_of_le_one_right hτ.le hNv]
      linarith
    · rcases hNclose w v hw with hh | hh
      · linarith [nvV3_fst_coord_le (Dn.framing (w,v))]
      · linarith
  · rintro _ ⟨⟨w,v⟩,rfl⟩
    rw [hD]
    exact nvV3_raw_positive _ (hSuppN w v).1 (hSuppN w v).2

#print axioms nvV3_raw_not_root
#print axioms exists_genusOne_root_meridian_v3

end Poincare4DModern.Core
