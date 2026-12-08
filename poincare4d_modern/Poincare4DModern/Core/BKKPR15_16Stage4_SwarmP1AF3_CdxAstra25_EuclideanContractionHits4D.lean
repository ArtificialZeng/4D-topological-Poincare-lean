import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmV5FinalA1_04_SymStabilityAndM2Close4D

/-! Exact collision criteria on the signed sheets of the symmetric contraction.
A finite clean family of precursor cores admits a positive contraction width
at which both kinds of hits involving spheres disappear. -/
set_option autoImplicit false
set_option maxHeartbeats 1600000
noncomputable section
namespace Poincare4DModern.Core
open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ,Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type} {η : ControlRadius}
  {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
  {A : Stage3CassonGeometricData P (p1aPreparedCassonRadius (stage4PieceRadius_A3 η))}
  {fb : SwarmV5FinalBase η P A} (pre : SwarmV5FinalM1Pre fb)

private abbrev zNormal : ClosedD2 := ⟨0,mem_closedBall_self zero_le_one⟩

def cdxAstra25_precursorFrame (a : (fb.B.S3.S.κ × Bool) × Bool) : C(StandardHandle,M) :=
  if a.2 then (swarmW13_part2C_Mdisc pre a.1.1 a.1.2).framing
  else (swarmW13_part2C_Udisc fb a.1.1 a.1.2).framing

section Criteria
variable {ε : fb.B.S3.S.κ → ℝ} (hε : ∀ k, 0 < ε k) (le64 : ∀ k, ε k ≤ 1/64)
  (leM : ∀ k, ε k ≤ pre.ηM_sym k/2)
  (S : SwarmV5FinalSymSphereFamily fb pre.C_par pre.MA_par pre.MB_par pre.ηM_sym pre.x_sym ε)

private abbrev off (k : fb.B.S3.S.κ) (σ : Bool) :=
  symSheetOffset (hε k) (pre.hηM_pos k) (leM k) σ

private theorem sheet_eq (k : fb.B.S3.S.κ) (s : Bool) (u : ClosedD2) (σ : Bool) :
    (S.sph k).sphere.core (swarmW13_part2C_capPt s u σ) =
      cdxAstra25_precursorFrame pre ((k,s),true) (u,off pre hε leM k σ) := by
  rw [swarmW13_part2C_capPt_core_eq (hε k) (pre.hηM_pos k) (leM k) (S.sph k)]
  cases s <;> rfl

theorem cdxAstra25_contraction_hits_unshifted_iff (k l : fb.B.S3.S.κ) (b : Bool) :
    (∃ q x, (S.sph k).sphere.core q = (swarmW13_part2C_Udisc fb l b).core x) ↔
    ∃ (s σ : Bool) (u x : ClosedD2), ‖u.1‖ ≤ Real.sqrt (1/2) ∧
      cdxAstra25_precursorFrame pre ((k,s),true) (u,off pre hε leM k σ) =
        cdxAstra25_precursorFrame pre ((l,b),false) (x,zNormal) := by
  constructor
  · rintro ⟨q,x,he⟩
    have hn : ¬ (1/128 < symRadSqB q.1 ∧ 1/128 < symRadSqA q.1) := by
      rintro ⟨hB,hA⟩
      apply S.model_disj_U k l b q zNormal hB hA
      change (S.sph k).sphere.core q ∈ _
      rw [he]
      cases b
      · exact (fb.U.meridianA_tubed l).range_core_subset ⟨x,rfl⟩
      · exact (fb.U.meridianB_tubed l).range_core_subset ⟨x,rfl⟩
    obtain ⟨s,u,σ,hu,rfl⟩ := swarmW13_part2C_capPt_decomp128 hn
    exact ⟨s,σ,u,x,hu,(sheet_eq pre hε leM S k s u σ).symm.trans he⟩
  · rintro ⟨s,σ,u,x,_,he⟩
    exact ⟨_,x,(sheet_eq pre hε leM S k s u σ).trans he⟩

include le64 in
theorem cdxAstra25_contraction_offdiag_iff (k l : fb.B.S3.S.κ) :
    (∃ q p, (k,q) ≠ (l,p) ∧ (S.sph k).sphere.core q = (S.sph l).sphere.core p) ↔
    ∃ (s t σ τ : Bool) (u v : ClosedD2), ‖u.1‖ ≤ Real.sqrt (1/2) ∧ ‖v.1‖ ≤ Real.sqrt (1/2) ∧
      (k,s,u,σ) ≠ (l,t,v,τ) ∧
      cdxAstra25_precursorFrame pre ((k,s),true) (u,off pre hε leM k σ) =
        cdxAstra25_precursorFrame pre ((l,t),true) (v,off pre hε leM l τ) := by
  constructor
  · rintro ⟨q,p,hn,he⟩
    obtain ⟨_,_,s,t,u,v,σ,τ,hu,hv,rfl,rfl⟩ := swarmW13_part2C_hitS_caps hε le64 S hn he
    refine ⟨s,t,σ,τ,u,v,hu,hv,?_,(sheet_eq pre hε leM S k s u σ).symm.trans
      (he.trans (sheet_eq pre hε leM S l t v τ))⟩
    rintro e
    exact hn (congrArg (fun a : fb.B.S3.S.κ × Bool × ClosedD2 × Bool =>
      (a.1,swarmW13_part2C_capPt a.2.1 a.2.2.1 a.2.2.2)) e)
  · rintro ⟨s,t,σ,τ,u,v,_,_,hn,he⟩
    refine ⟨_,_,?_,(sheet_eq pre hε leM S k s u σ).trans (he.trans (sheet_eq pre hε leM S l t v τ).symm)⟩
    intro e
    obtain ⟨rfl,ep⟩ := Prod.mk.inj e
    obtain ⟨rfl,rfl,rfl⟩ := swarmW13_part2C_capPt_inj ep
    exact hn rfl
end Criteria

omit [SecondCountableTopology M] [ChartedSpace Euc4 M] [IsManifold 𝓘(ℝ, Euc4) ∞ M] in
private theorem compact_width {I : Type} [Finite I] (f : I → C(StandardHandle,M))
    (loc : ∀ i (u : StandardHandle), ∃ U ∈ 𝓝 u, InjOn (f i) U)
    (clean : ∀ i j (x y : ClosedD2), f i (x,zNormal) = f j (y,zNormal) → i = j ∧ x = y) :
    ∃ t > (0:ℝ), ∀ i j (x y : StandardHandle), ‖x.2.1‖ < t → ‖y.2.1‖ < t →
      f i x = f j y → i = j ∧ x = y := by
  classical
  let _ : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  let _ : CompactSpace StandardHandle := instCompactSpaceProd
  have pairWidth (i j : I) : ∃ c > (0:ℝ), ∀ x y : StandardHandle,
      ‖x.2.1‖ < c → ‖y.2.1‖ < c → f i x = f j y → i = j ∧ x = y := by
    let bad : Set (StandardHandle × StandardHandle) := {p | f i p.1 = f j p.2 ∧ ¬(i = j ∧ p.1 = p.2)}
    have cl : IsClosed bad := by
      rw [← isOpen_compl_iff,isOpen_iff_mem_nhds]
      rintro ⟨x,y⟩ h
      by_cases he : f i x = f j y
      · have good : i = j ∧ x = y := by by_contra hn; exact h ⟨he,hn⟩
        obtain ⟨rfl,rfl⟩ := good
        obtain ⟨U,hU,inj⟩ := loc i x
        exact mem_of_superset (prod_mem_nhds hU hU) (fun _ hu e => e.2 ⟨rfl,inj hu.1 hu.2 e.1⟩)
      · have hc := isClosed_eq ((f i).continuous.comp (continuous_fst (X:=StandardHandle) (Y:=StandardHandle)))
          ((f j).continuous.comp continuous_snd)
        exact mem_of_superset (hc.isOpen_compl.mem_nhds he) (fun _ hn hbad => hn hbad.1)
    let m (p : StandardHandle × StandardHandle) := max ‖p.1.2.1‖ ‖p.2.2.1‖
    have cm : Continuous m := ((continuous_subtype_val.comp (continuous_snd.comp continuous_fst)).norm).max
      ((continuous_subtype_val.comp (continuous_snd.comp continuous_snd)).norm)
    by_cases hn : bad.Nonempty
    · obtain ⟨p,hp,hm⟩ := cl.isCompact.exists_isMinOn hn cm.continuousOn
      have pos : 0 < m p := by
        by_contra! h
        have hx : p.1.2 = zNormal := Subtype.ext (norm_le_zero_iff.mp ((le_max_left ..).trans h))
        have hy : p.2.2 = zNormal := Subtype.ext (norm_le_zero_iff.mp ((le_max_right ..).trans h))
        have he : f i (p.1.1,p.1.2) = f j (p.2.1,p.2.2) := hp.1
        rw [hx,hy] at he
        obtain ⟨hij,hu⟩ := clean i j _ _ he
        exact hp.2 ⟨hij,Prod.ext hu (hx.trans hy.symm)⟩
      refine ⟨m p,pos,fun x y hx hy he => ?_⟩
      by_contra h
      have hb : (x,y) ∈ bad := ⟨he,h⟩
      have bound : m p ≤ m (x,y) := hm hb
      exact (max_lt hx hy).not_ge bound
    · exact ⟨1,one_pos,fun x y _ _ he => by by_contra h; exact hn ⟨(x,y),he,h⟩⟩
  choose w hw prop using pairWidth
  let _ := Fintype.ofFinite I
  by_cases hI : Nonempty I
  · let i := Classical.choice hI
    let p : Finset (I × I) := Finset.univ
    have hne : p.Nonempty := ⟨(i,i),Finset.mem_univ _⟩
    refine ⟨p.inf' hne (fun a => w a.1 a.2),(Finset.lt_inf'_iff hne).mpr (fun a _ => hw a.1 a.2),?_⟩
    intro a b x y hx hy
    have hb := Finset.inf'_le (s:=p) (fun e => w e.1 e.2) (Finset.mem_univ (a,b))
    exact prop a b x y (hx.trans_le hb) (hy.trans_le hb)
  · exact ⟨1,one_pos,fun i => (hI ⟨i⟩).elim⟩

/-- With finitely many labels and embedded disjoint precursor cores, every
sufficiently thin legal contraction is embedded and clears both U caps. -/
theorem cdxAstra25_clean_contraction_width [Finite fb.B.S3.S.κ]
    (clean : ∀ i j (x y : ClosedD2),
      cdxAstra25_precursorFrame pre i (x,zNormal) = cdxAstra25_precursorFrame pre j (y,zNormal) →
      i = j ∧ x = y) :
    ∃ e : fb.B.S3.S.κ → ℝ, (∀ k, 0 < e k ∧ e k ≤ 1/64 ∧ e k ≤ pre.ηM_sym k/2) ∧
      ∀ ε : fb.B.S3.S.κ → ℝ, (∀ k, 0 < ε k) → (∀ k, ε k ≤ e k) →
      ∀ S : SwarmV5FinalSymSphereFamily fb pre.C_par pre.MA_par pre.MB_par pre.ηM_sym pre.x_sym ε,
        (∀ k l b q x, (S.sph k).sphere.core q ≠ (swarmW13_part2C_Udisc fb l b).core x) ∧
        ∀ k l q p, (S.sph k).sphere.core q = (S.sph l).sphere.core p → (k,q) = (l,p) := by
  have loc (a : (fb.B.S3.S.κ × Bool) × Bool) (x : StandardHandle) :
      ∃ U ∈ 𝓝 x, InjOn (cdxAstra25_precursorFrame pre a) U := by
    rcases a with ⟨ks,f⟩
    cases f
    · exact (swarmW13_part2C_Udisc fb ks.1 ks.2).locally_injective x
    · exact (swarmW13_part2C_Mdisc pre ks.1 ks.2).locally_injective x
  obtain ⟨t,ht,hinj⟩ := compact_width (cdxAstra25_precursorFrame pre) loc clean
  let e k := min (1/64:ℝ) (min (pre.ηM_sym k / 2) (t * pre.ηM_sym k / 2))
  have es k : 0 < e k ∧ e k ≤ 1/64 ∧ e k ≤ pre.ηM_sym k/2 :=
    ⟨lt_min (by norm_num) (lt_min (half_pos (pre.hηM_pos k)) (half_pos (mul_pos ht (pre.hηM_pos k)))),
      min_le_left ..,(min_le_right ..).trans (min_le_left ..)⟩
  refine ⟨e,es,?_⟩
  intro ε hε hle S
  have hm k := (hle k).trans (es k).2.2
  have h64 k := (hle k).trans (es k).2.1
  have narrow k σ : ‖(off pre hε hm k σ).1‖ < t := by
    rw [off,swarmW13_part2C_symSheetOffset_norm]
    apply (div_lt_iff₀ (pre.hηM_pos k)).mpr
    have hb := (hle k).trans ((min_le_right ..).trans (min_le_right ..) : e k ≤ t * pre.ηM_sym k / 2)
    linarith [mul_pos ht (pre.hηM_pos k)]
  refine ⟨?_,?_⟩
  · intro k l b q x hit
    obtain ⟨s,σ,u,v,_,he⟩ := (cdxAstra25_contraction_hits_unshifted_iff pre hε hm S k l b).mp ⟨q,x,hit⟩
    have hz : ‖zNormal.1‖ < t := by simpa using ht
    have h := (hinj ((k,s),true) ((l,b),false) (u,off pre hε hm k σ) (v,zNormal) (narrow k σ) hz he).1
    exact Bool.noConfusion (congrArg Prod.snd h)
  · intro k l q p he
    by_contra hn
    obtain ⟨s,t',σ,τ,u,v,_,_,hne,eq⟩ :=
      (cdxAstra25_contraction_offdiag_iff pre hε h64 hm S k l).mp ⟨q,p,hn,he⟩
    obtain ⟨hi,hp⟩ := hinj ((k,s),true) ((l,t'),true) (u,off pre hε hm k σ) (v,off pre hε hm l τ) (narrow k σ) (narrow l τ) eq
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Prod.mk.inj hi).1
    obtain ⟨rfl,hw⟩ := Prod.mk.inj hp
    have hcoord := congrArg (fun w : ClosedD2 => w.1 1) hw
    have pos := div_pos (hε k) (pre.hηM_pos k)
    have hσ : σ = τ := by cases σ <;> cases τ <;> simp [off,symSheetOffset] at hcoord ⊢ <;> linarith
    exact hne (hσ ▸ rfl)

#print axioms cdxAstra25_contraction_hits_unshifted_iff
#print axioms cdxAstra25_contraction_offdiag_iff
#print axioms cdxAstra25_clean_contraction_width
end Poincare4DModern.Core
