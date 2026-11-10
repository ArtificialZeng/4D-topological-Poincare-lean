import HoleCEstimates
open Set
noncomputable section
set_option autoImplicit false
namespace Poincare4D.IdealDesign
open Metric
open Poincare4D.BingShrinking.Whitehead (Ambient stageT tubeChart levelTube tubeChart_mem_levelTube)
open Poincare4D.PieceQuotient (SamePiece)
open DS045CantorGapIntervals (leftEndpoint rightEndpoint)

variable {P : List Bool → Set (List Step)} {e : List Bool} {p : List Step}

/-- The model extension has a nonempty suffix, so it has a first step. -/
theorem holeCModel_extend (hP : IsPathDesign P) (hp : p ∈ P e) {d : Bool} {K : ℕ} {t : List Step}
    (ht : t ∈ holeCModelIdx P e p d (K+1)) :
    ∃ r ∈ holeCModelIdx P e p d K, ∃ st : Step, ∃ v : List Step, t = r ++ st :: v := by
  change p ++ t ∈ P (e ++ branchWord (holeCBranch d) (K+1+1)) at ht
  have ht' : p ++ t ∈ P ((e ++ branchWord (holeCBranch d) (K+1)) ++ [holeCBranch d (K+1)]) := by
    simpa only [branchWord_succ,List.append_assoc] using ht
  obtain ⟨q,hq,u,hu,heq⟩ := hP.ext _ _ _ ht'
  obtain ⟨p₀,hp₀,r,hqr,-,-⟩ := hP.ancestor e (branchWord (holeCBranch d) (K+1)) q hq
  obtain ⟨p₁,-,-,-,-,huniq⟩ := hP.ancestor e (branchWord (holeCBranch d) (K+1+1)) (p++t) ht
  have hpre : p₀ <+: p++t := by rw [heq,hqr,List.append_assoc]; exact List.prefix_append _ _
  have hpp : p₀ = p := (huniq p₀ hp₀ hpre).trans (huniq p hp (List.prefix_append _ _)).symm
  subst p₀
  obtain ⟨st,v,rfl⟩ := List.exists_cons_of_ne_nil hu
  refine ⟨r,?_,st,v,?_⟩
  · change p++r ∈ P (e++branchWord (holeCBranch d) (K+1))
    rwa [hqr] at hq
  · apply List.append_cancel_left (as := p)
    simpa only [hqr,List.append_assoc] using heq

/-- Every point of a model child tube has coordinates in the small level tube of its first step. -/
theorem holeCModel_child_coordinates (r : List Step) (st : Step) (v : List Step)
    {x : Real.Angle × ℂ} (hx : x ∈ tube3 (r++st::v)) :
    ∃ w ∈ levelTube (1/64), pathMap r (outer st w) = x := by
  obtain ⟨y,hy,heq⟩ := hx
  have hy' := pathMap_mapsTo v hy
  have hu : ‖(Poincare4D.ActualDesignOpenCharts.twistH
      (Poincare4D.ActualDesignOpenCharts.gaugeH st.s (pathMap v y))).2‖ ≤ 2 := by
    rw [norm_twist_gauge]
    exact mem_closedBall_zero_iff.1 hy'.2
  refine ⟨tubeChart (Poincare4D.ActualDesignOpenCharts.twistH
    (Poincare4D.ActualDesignOpenCharts.gaugeH st.s (pathMap v y))),tubeChart_mem_levelTube hu,?_⟩
  rw [← heq,pathMap_append,Function.comp_apply,pathMap_cons,Function.comp_apply,stepMap_eq]

namespace HoleCData
variable {θ : List Bool → List Step → ℝ × ℝ → ℝ} {lam₁ tol : ℝ}
  {Xc Xm : Type} [MetricSpace Xc] [MetricSpace Xm] {qc : ↥coreK → Xc} {qm : ↥coreK → Xm}
  {B : HoleCBase P θ e p lam₁ qc qm} (D : HoleCData B tol)

/-- All points of one nontrivial factor fibre have one ratio and lie in one model child tube. -/
structure FibreChart (y : Xm) where
  lam : ℝ
  lam_pos : 0 < lam
  lam_le : lam ≤ lam₁
  lam_ne : lam ≠ 1
  d : Bool
  r : List Step
  st : Step
  v : List Step
  r_mem : r ∈ holeCModelIdx P e p d D.K
  child_mem : r++st::v ∈ holeCModelIdx P e p d (D.K+1)
  T : Set Ambient
  face : ∀ Z ∈ T, Z ∈ faceModel e
  height : ∀ Z ∈ T, Z.2.1 = holeCFaceLevel e d
  norm : ∀ Z ∈ T, ‖Z.2.2‖ ≤ B.r₀
  child : ∀ Z ∈ T, (Z.1,Z.2.2) ∈ tube3 (r++st::v)
  fibre : B.a ⁻¹' {y} = (holeCParam qc e p lam) '' T

theorem exists_fibreChart (hP : IsPathDesign P) (hp : p ∈ P e)
    (hqc : IsHoleCQuotient P θ e p qc) (hqm : IsHoleModQuotient P θ e p lam₁ qm)
    {y : Xm} (hy : (B.a ⁻¹' {y}).Nontrivial) : Nonempty (D.FibreChart y) := by
  obtain ⟨u,hu,v,hv,hne⟩ := hy
  obtain ⟨x,rfl⟩ := hqc.2.1 u
  obtain ⟨x',rfl⟩ := hqc.2.1 v
  obtain ⟨lam,h0,hl,hne1,X,hX,Y,hY,hs,hx,hx'⟩ :=
    holeCFactor_separated_pair qc hqc qm hqm B.a B.aq hne (hu.trans hv.symm)
  have hXX := fun n => ssp_left (hs n)
  have hXr := face_norm_le B.faces hX hXX
  have hcoreX := B.param_core ⟨h0.le,hl.trans B.lam_lt.le⟩ hX hXr
  have hS := B.param_singleton hP h0 (hl.trans B.lam_lt.le) hne1 hX hXr
  have hparam : holeCParam qc e p lam X = qc x := by
    unfold holeCParam
    rw [coreProj_of_mem hcoreX]
    congr 1
    exact Subtype.ext hx.symm
  have hy' : B.a (holeCParam qc e p lam X) = y := by rw [hparam]; exact hu
  let T : Set Ambient := {Z | Z ∈ faceModel e ∧ ∀ n : ℕ,
    SameStagePiece P n (lift4 (pathMap p) X) (lift4 (pathMap p) Z)}
  obtain ⟨d,hd⟩ : ∃ d : Bool, X.2.1=holeCFaceLevel e d := by
    rcases hX.2 with hh | hh
    · exact ⟨false,hh⟩
    · exact ⟨true,hh⟩
  have hZh : ∀ Z ∈ T, Z.2.1=holeCFaceLevel e d := by
    intro Z hZ
    have hh : Z.2.1=X.2.1 := by
      cases d
      · exact ((branchWh_holds P hP).2.2.1 e (lift4 (pathMap p) X) (lift4 (pathMap p) Z) hd).1 hZ.2 |>.1
      · exact ((branchWh_holds P hP).2.1 e (lift4 (pathMap p) X) (lift4 (pathMap p) Z) hd).1 hZ.2 |>.1
    exact hh.trans hd
  have hxst : (X.1,X.2.2) ∈ stageT := ⟨mem_univ _,mem_closedBall_zero_iff.2 hX.1⟩
  have hmodel : ∀ Z ∈ T, ∀ k : ℕ, SamePiece (holeCModelIdx P e p d) tube3 k (X.1,X.2.2) (Z.1,Z.2.2) := by
    intro Z hZ
    apply (holeCModel_all_iff hP hp d hxst ⟨mem_univ _,mem_closedBall_zero_iff.2 hZ.1.1⟩).2
    have eX : ((X.1,holeCFaceLevel e d,X.2.2) : Ambient)=X := by rw [← hd]
    have eZ : ((Z.1,holeCFaceLevel e d,Z.2.2) : Ambient)=Z := by rw [← hZh Z hZ]
    simpa only [eX,eZ] using hZ.2
  have hXT : X ∈ T := ⟨hX,hXX⟩
  obtain ⟨t,ht,hxt,-⟩ := hmodel X hXT (D.K+1)
  have hTt : ∀ Z ∈ T, (Z.1,Z.2.2) ∈ tube3 t := by
    intro Z hZ
    obtain ⟨t',ht',hxt',hzt'⟩ := hmodel Z hZ (D.K+1)
    have he : t'=t := by
      by_contra hn
      exact Set.disjoint_left.1 ((isPieceSystem_holeCModel hP hp d).disjoint (D.K+1) t' ht' t ht hn) hxt' hxt
    rwa [← he]
  obtain ⟨r,hr,st,v,heq⟩ := holeCModel_extend hP hp ht
  subst t
  have hfib : B.a ⁻¹' {y} = (holeCParam qc e p lam) '' T := by
    rw [← hy']
    rw [holeCFactor_radial_fibre B.r_lt.le (B.lam_lt.le.trans B.L_lt.le) (B.lam_lt.le.trans B.L_two)
      B.faces qc hqc qm hqm B.a B.aq h0 hl hX hXX hS.1.2]
    ext z
    constructor
    · rintro ⟨Z,hZ,hsZ,rfl⟩
      exact ⟨Z,⟨hZ,hsZ⟩,rfl⟩
    · rintro ⟨Z,hZ,rfl⟩
      exact ⟨Z,hZ.1,hZ.2,rfl⟩
  exact ⟨{
    lam := lam, lam_pos := h0, lam_le := hl, lam_ne := hne1, d := d, r := r, st := st, v := v,
    r_mem := hr, child_mem := ht, T := T, face := fun Z hZ => hZ.1, height := hZh,
    norm := fun Z hZ => face_norm_le B.faces hZ.1 (fun n => ssp_left (ssp_symm (hZ.2 n))),
    child := hTt, fibre := hfib }⟩
end HoleCData
end Poincare4D.IdealDesign
