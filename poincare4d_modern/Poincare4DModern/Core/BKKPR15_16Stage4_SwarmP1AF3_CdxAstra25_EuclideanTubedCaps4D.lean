import Batteries.Tactic.OpenPrivate
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxAstra25_UniqueWhitneyBase4D

/-! Embedded first-stage tubed meridians on the Euclidean two-disc input.
The normal disks of the two Casson duals are shrunk before choosing the tubes. -/
set_option autoImplicit false
set_option maxHeartbeats 1800000
noncomputable section
namespace Poincare4DModern.Core
open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical

/-- A compact pair of framed spheres has a uniform normal width on which every
intersection comes from identical parameters on the same sphere. -/
private theorem sphere_width (i j : Fin 2) :
    ∃ c > (0:ℝ), ∀ x y : SphereS2 × ClosedD2, ‖x.2.1‖ < c → ‖y.2.1‖ < c →
      (a4WitnessDual i).framing x = (a4WitnessDual j).framing y → i = j ∧ x = y := by
  let _ : CompactSpace SphereS2 := isCompact_iff_compactSpace.mp (isCompact_sphere _ _)
  let _ : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  let X := SphereS2 × ClosedD2
  let F := (a4WitnessDual i).framing
  let G := (a4WitnessDual j).framing
  let bad : Set (X × X) := {p | F p.1 = G p.2 ∧ ¬(i = j ∧ p.1 = p.2)}
  have hcl : IsClosed bad := by
    rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
    rintro ⟨x,y⟩ h
    by_cases eqn : F x = G y
    · have good : i = j ∧ x = y := by
        by_contra hn
        exact h ⟨eqn,hn⟩
      obtain ⟨rfl,rfl⟩ := good
      obtain ⟨U,hU,inj⟩ := (a4WitnessDual i).locally_injective x
      refine mem_of_superset (prod_mem_nhds hU hU) ?_
      exact fun _ hu e => e.2 ⟨rfl,inj hu.1 hu.2 e.1⟩
    · have hc := isClosed_eq (F.continuous.comp (continuous_fst (X := X) (Y := X)))
          (G.continuous.comp continuous_snd)
      exact mem_of_superset (hc.isOpen_compl.mem_nhds eqn) (fun _ hne hbad => hne hbad.1)
  let m (p : X × X) := max ‖p.1.2.1‖ ‖p.2.2.1‖
  have cm : Continuous m :=
    ((continuous_subtype_val.comp (continuous_snd.comp continuous_fst)).norm).max
      ((continuous_subtype_val.comp (continuous_snd.comp continuous_snd)).norm)
  have pos (p : X × X) (h : p ∈ bad) : 0 < m p := by
    by_contra! hn
    have hx : p.1.2.1 = 0 := norm_le_zero_iff.mp ((le_max_left ..).trans hn)
    have hy : p.2.2.1 = 0 := norm_le_zero_iff.mp ((le_max_right ..).trans hn)
    have e : (a4WitnessDual i).core p.1.1 = (a4WitnessDual j).core p.2.1 := by
      have a : p.1.2 = ⟨0,mem_closedBall_self zero_le_one⟩ := Subtype.ext hx
      have b : p.2.2 = ⟨0,mem_closedBall_self zero_le_one⟩ := Subtype.ext hy
      change (a4WitnessDual i).framing (_,_) = (a4WitnessDual j).framing (_,_)
      have hf : (a4WitnessDual i).framing (p.1.1,p.1.2) = (a4WitnessDual j).framing (p.2.1,p.2.2) := h.1
      rwa [a,b] at hf
    have hij : i = j := by
      by_contra ne
      rw [a4WitnessDual_core_eq, a4WitnessDual_core_eq] at e
      fin_cases i <;> fin_cases j
      · exact ne rfl
      · exact disjoint_left.mp witnessDual0_disjoint_witnessDual1 ⟨_,rfl⟩ ⟨_,e.symm⟩
      · exact disjoint_left.mp witnessDual0_disjoint_witnessDual1 ⟨_,e.symm⟩ ⟨_,rfl⟩
      · exact ne rfl
    subst j
    exact h.2 ⟨rfl,Prod.ext (a4WitnessDual_core_injective i e) (Subtype.ext (hx.trans hy.symm))⟩
  by_cases hn : bad.Nonempty
  · obtain ⟨p,hp,hmin⟩ := hcl.isCompact.exists_isMinOn hn cm.continuousOn
    refine ⟨m p,pos p hp,fun x y hx hy e => ?_⟩
    by_contra h
    have he : (x,y) ∈ bad := ⟨e,h⟩
    have hm : m p ≤ m (x,y) := hmin he
    exact (max_lt hx hy).not_ge hm
  · exact ⟨1,one_pos,fun x y _ _ e => by by_contra h; exact hn ⟨(x,y),e,h⟩⟩

private theorem thin_data (η : ControlRadius) :
    let P := a4WitnessDETInput (p1aPieceInputRadius η)
    ∃ A : Stage3CassonGeometricData P (p1aPreparedCassonRadius (stage4PieceRadius_A3 η)),
      A.F = witnessDisc ∧ (∀ i, (A.G i).core = (a4WitnessDual i).core) ∧
      ∀ i j (p q : SphereS2 × ClosedD2), (A.G i).framing p = (A.G j).framing q →
        i = j ∧ p = q := by
  classical
  intro P
  let old := a4WitnessCassonData (p1aPieceInputRadius η) (p1aPreparedCassonRadius (stage4PieceRadius_A3 η))
  choose c hc clear using sphere_width
  let e := min 1 ((Finset.univ : Finset (Fin 2 × Fin 2)).inf' Finset.univ_nonempty fun p => c p.1 p.2) / 2
  have hm : 0 < (Finset.univ : Finset (Fin 2 × Fin 2)).inf' Finset.univ_nonempty (fun p => c p.1 p.2) :=
    (Finset.lt_inf'_iff _).mpr fun p _ => hc p.1 p.2
  have he : 0 < e := half_pos (lt_min one_pos hm)
  have he1 : e ≤ 1 := (half_lt_self (lt_min one_pos hm)).le.trans (min_le_left ..)
  have hec (i j : Fin 2) : e < c i j := (half_lt_self (lt_min one_pos hm)).trans_le
    ((min_le_right ..).trans (Finset.inf'_le (fun p : Fin 2 × Fin 2 => c p.1 p.2) (Finset.mem_univ (i,j))))
  let H i := swarmW04EThinSphere (old.G i) he he1
  have hcore i u : (H i).core u = (old.G i).core u := swarmW04EThinSphere_core _ _ _ _
  have hmap i : sphereLocalCoreMap4D (H i) = sphereLocalCoreMap4D (old.G i) := swarmW04EThinSphere_localCore _ _ _
  have Hsub i : range (H i).framing ⊆ range (old.G i).framing := swarmW04EThinSphere_range_subset _ _ _
  let A : Stage3CassonGeometricData P (p1aPreparedCassonRadius (stage4PieceRadius_A3 η)) :=
    { old with
      G := H
      G_small := fun i => (old.G_small i).mono (Hsub i)
      FG_lf := locallyFinite_of_finite _
      G_disj_bdy := fun i j => (old.G_disj_bdy i j).mono_left (Hsub i)
      G_bij := fun i => swarmW04EThinSphere_bij _ he he1 (old.G_bij i)
      diag := fun i => by simpa only [hcore] using old.diag i
      diag_unique := fun i x y u v e₁ e₂ => old.diag_unique i x y u v
        (e₁.trans (hcore i u)) (e₂.trans (hcore i v))
      off_diag := fun i j ne => by
        have e : (H j).core = (old.G j).core := ContinuousMap.ext (hcore j)
        simpa only [e] using old.off_diag i j ne
      FG_transv := fun i j x u h => by
        rw [hmap]; exact old.FG_transv i j x u (h.trans (hcore j u))
      GG_ne_balanced := fun i j h => by simpa only [hcore,hmap] using old.GG_ne_balanced i j h
      GG_self_balanced := fun i => by simpa only [hcore,hmap] using old.GG_self_balanced i
      no_triple := by
        have hs : sheetCore old.F H = sheetCore old.F old.G := by
          funext x
          cases x with
          | inl p => rfl
          | inr p => exact hcore p.1 p.2
        simpa only [hs] using old.no_triple }
  refine ⟨A,rfl,fun i => ContinuousMap.ext (hcore i),?_⟩
  intro i j p q eqn
  have bound (v : ClosedD2) : ‖e • v.1‖ < c i j := by
    rw [norm_smul,Real.norm_of_nonneg he.le]
    exact (mul_le_mul_of_nonneg_left (norm_le_one_of_closedD2 v) he.le).trans_lt (by simpa using hec i j)
  obtain ⟨h,eqpair⟩ := clear i j
    (p.1,⟨e • p.2.1,swarmW04E_smul_mem_closedD2 he he1 p.2⟩)
    (q.1,⟨e • q.2.1,swarmW04E_smul_mem_closedD2 he he1 q.2⟩) (bound p.2) (bound q.2) eqn
  have hf := congrArg (fun z : SphereS2 × ClosedD2 => z.1) eqpair
  exact ⟨h,Prod.ext hf (Subtype.ext
    (smul_right_injective (Euc 2) he.ne' (congrArg (fun x : SphereS2 × ClosedD2 => x.2.1) eqpair)))⟩


/-- The two polar cutouts miss a common open patch of the unit sphere. -/
private theorem common_far (u v : SphereS2) :
    ∃ y : SphereS2, 1 < dist y u ∧ 1 < dist y v := by
  classical
  let K := Submodule.span ℝ ({u.1,v.1} : Set (Euc 3))
  have hdim : Module.finrank ℝ K ≤ 2 := by
    have hs := finrank_span_le_card (R := ℝ) ({u.1,v.1} : Set (Euc 3))
    apply hs.trans
    simpa using (Finset.card_le_two (a := u.1) (b := v.1))
  have hn : Kᗮ ≠ ⊥ := by
    intro eqn
    have h := K.finrank_add_finrank_orthogonal
    rw [eqn] at h
    rw [finrank_bot, Nat.add_zero, finrank_euclideanSpace_fin] at h
    omega
  obtain ⟨a,ha,han⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hn
  let y : SphereS2 := ⟨‖a‖⁻¹ • a,by
    rw [mem_sphere_zero_iff_norm, norm_smul,Real.norm_of_nonneg (by positivity)]
    exact inv_mul_cancel₀ (norm_ne_zero_iff.mpr han)⟩
  have far (w : SphereS2) (hw : w.1 ∈ K) : 1 < dist y w := by
    have horth := (Submodule.mem_orthogonal K a).mp ha w.1 hw
    have hzero : inner ℝ w.1 y.1 = 0 := by
      change inner ℝ w.1 (‖a‖⁻¹ • a) = 0
      rw [real_inner_smul_right,horth,mul_zero]
    have hdist := norm_sub_sq_real w.1 y.1
    rw [hzero,mem_sphere_zero_iff_norm.mp w.2,mem_sphere_zero_iff_norm.mp y.2] at hdist
    rw [dist_comm,Subtype.dist_eq,dist_eq_norm]
    nlinarith [norm_nonneg (w.1-y.1)]
  exact ⟨y,far u (Submodule.subset_span (by simp)),far v (Submodule.subset_span (by simp))⟩

/-- Distinct tubed meridians cannot use the same sheet at the same
offset. Otherwise their spherical inserts coincide over an open patch,
conflicting with finiteness of their transverse intersections. -/
theorem cdxAstra25_first_tubed_offsets_separate
    {M : Type} [MetricSpace M] [SecondCountableTopology M]
    [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ,Euc4)) ∞ M]
    {r : M → HalfLine} {K : Set M} {ι : Type} {η : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    {A : Stage3CassonGeometricData P (p1aPreparedCassonRadius (stage4PieceRadius_A3 η))}
    {Q : SwarmW09CStage3BundleWithQNF η P A} (T : SwarmW09CUnifiedFourTubing Q)
    {k l : Q.B.S3.S.κ × Fin 4} (hne : k ≠ l) (ht : swarmW09CFourTarget Q k = swarmW09CFourTarget Q l) :
    T.off k ≠ T.off l := by
  intro ho
  let pole := T.u_g k
  let param (t : Q.B.S3.S.κ × Fin 4) (x : ClosedD2) :=
    swarmW12SphereFlipHomeo (T.u_g t) (T.flip_b t)
      (swarmW10StereoAtInv (T.u_g t) ((16 / (3 * T.ρ_s t ^ 2)) • x.1))
  have cap (t : Q.B.S3.S.κ × Fin 4) (v : SphereS2) (hv : 1 < dist v (T.u_g t)) :
      ∃ x : ClosedD2, ‖x.1‖ ≤ 1 / 2 * ((3 / 8 : ℝ) * T.ρ_s t) ∧ param t x = v := by
    let u := swarmW12InnerCapInv (T.u_g t) (T.flip_b t) (T.ρ_s t) v
    have hu : ‖u‖ < 1 / 2 * T.ρ_s t := swarmW12_innerCapInv_norm_lt (T.ρ_pos t) one_pos
      (T.ρ_lt_half t) hv.le
    have hk : ‖((3 / 8 : ℝ) • u)‖ < 1 / 2 * ((3 / 8 : ℝ) * T.ρ_s t) := by
      rw [norm_smul,Real.norm_of_nonneg (by norm_num)]
      linarith
    let x : ClosedD2 := ⟨(3 / 8 : ℝ) • u,mem_closedBall_zero_iff.mpr
      (by linarith [T.ρ_lt_half t])⟩
    refine ⟨x,hk.le,?_⟩
    dsimp only [param,x]
    rw [smul_smul,show (16 / (3 * T.ρ_s t ^ 2)) * (3 / 8) = 2 / T.ρ_s t ^ 2 by ring]
    exact swarmW12_innerCap_right_inv _ _ (T.ρ_pos t) (fun e => by norm_num [e] at hv)
  let H := {p : ClosedD2 × ClosedD2 | (T.M_tubed k).core p.1 = (T.M_tubed l).core p.2}
  have finH : H.Finite := swarmP1AExtra_finite_disc_pair_hits P.orient _ _ (T.bij k)
    (fun x y e => by
      obtain ⟨hx,hy⟩ := T.only_in_ne k l hne x y e
      exact ⟨by linarith [T.ρ_lt_half k],by linarith [T.ρ_lt_half l]⟩)
    (fun x y => T.four_transverse k l x y (fun e => hne (Prod.mk.inj e).1))
  let poleInv := swarmW10StereoAtInv pole
  let O := {w : Euc 2 | 1 < dist (poleInv w) pole ∧ 1 < dist (poleInv w) (T.u_g l)}
  have co : Continuous poleInv := swarmW10_continuous_stereoAtInv _
  have op : IsOpen O := (isOpen_lt continuous_const (co.dist continuous_const)).inter
    (isOpen_lt continuous_const (co.dist continuous_const))
  obtain ⟨v,h₁,h₂⟩ := common_far pole (T.u_g l)
  let z := swarmW10StereoAt pole v
  have vz : poleInv z = v := swarmW10_stereoAt_right_inv _ (fun e => by norm_num [e] at h₁)
  have hz : z ∈ O := by exact ⟨vz ▸ h₁,vz ▸ h₂⟩
  apply infinite_of_mem_nhds z (op.mem_nhds hz)
  refine (finH.image (fun p => swarmW10StereoAt pole (param k p.1))).subset ?_
  intro w hw
  obtain ⟨x,hx,ex⟩ := cap k (poleInv w) hw.1
  obtain ⟨y,hy,ey⟩ := cap l (poleInv w) hw.2
  refine ⟨(x,y),?_,?_⟩
  · change (T.M_tubed k).core x = (T.M_tubed l).core y
    rw [T.core_in k x hx,T.core_in l y hy]
    change (Q.B.S3.S.G' _).parallelPushoff _ (param k x) =
      (Q.B.S3.S.G' _).parallelPushoff _ (param l y)
    rw [ex,ey,ht,ho]
  · change swarmW10StereoAt pole (param k x) = w
    rw [ex]
    exact swarmW10_stereoAt_left_inv _ _

/-- Every first-piping choice from a collectively embedded input family of
dual framings has collectively embedded meridian cores. -/
theorem cdxAstra25_first_piping_of_injective_dual_framings
    {M : Type} [MetricSpace M] [SecondCountableTopology M]
    [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ,Euc4)) ∞ M]
    {r : M → HalfLine} {K : Set M} {ι : Type} {η : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    {A : Stage3CassonGeometricData P (p1aPreparedCassonRadius (stage4PieceRadius_A3 η))}
    (clean : ∀ i j (p q : SphereS2 × ClosedD2), (A.G i).framing p = (A.G j).framing q →
      i = j ∧ p = q)
    {Q : SwarmW09CStage3BundleWithQNF η P A} (T : SwarmW09CUnifiedFourTubing Q) :
    Injective (fun p : (Q.B.S3.S.κ × Fin 4) × ClosedD2 => (T.M_tubed p.1).core p.2) := by
  rintro ⟨k,x⟩ ⟨l,y⟩ eqn
  by_cases ne : k = l
  · subst l
    refine congrArg (Prod.mk k) ?_
    by_contra ne
    change (T.M_tubed k).core x = (T.M_tubed k).core y at eqn
    obtain ⟨hx,hy⟩ := T.only_in_self k x y ne eqn
    rw [T.core_in k x hx,T.core_in k y hy,Q.B.hG_eq] at eqn
    obtain ⟨_,he⟩ := clean _ _ _ _ eqn
    have h := (swarmW12SphereFlipHomeo (T.u_g k) (T.flip_b k)).injective (congrArg Prod.fst he)
    have hs := congrArg (swarmW10StereoAt (T.u_g k)) h
    rw [swarmW10_stereoAt_left_inv,swarmW10_stereoAt_left_inv] at hs
    exact ne (Subtype.ext (smul_right_injective (Euc 2)
      (div_ne_zero (by norm_num) (mul_ne_zero (by norm_num) (pow_ne_zero _ (T.ρ_pos k).ne'))) hs))
  · change (T.M_tubed k).core x = (T.M_tubed l).core y at eqn
    obtain ⟨hx,hy⟩ := T.only_in_ne k l ne x y eqn
    rw [T.core_in k x hx,T.core_in l y hy,Q.B.hG_eq] at eqn
    obtain ⟨h,e⟩ := clean _ _ _ _ eqn
    exact (cdxAstra25_first_tubed_offsets_separate T ne h (congrArg Prod.snd e)).elim

open private hitParameters from Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxAstra25_UniqueWhitneyBase4D

/-- The two prescribed crossings and disjoint outer collars force exactly one
Whitney label already at the first-piping stage. -/
theorem cdxAstra25_first_piping_one_label
    {η : ControlRadius} {A : Stage3CassonGeometricData (a4WitnessDETInput (p1aPieceInputRadius η))
      (p1aPreparedCassonRadius (stage4PieceRadius_A3 η))}
    (Q : SwarmW09CStage3BundleWithQNF η _ A) (eqF : A.F = witnessDisc) :
    Nonempty Q.B.S3.S.κ ∧ Subsingleton Q.B.S3.S.κ ∧
      ∀ k, witnessDisc0.core xPosEuc4 ∈ range (Q.B.S3.S.outerCollar k).collarMap := by
  have hF (i : Fin 2) : (Q.B.S3.S.F' i).core = (witnessDisc i).core := by
    rw [Q.B.hcoreF,eqF]
    rfl
  have he := (witnessDisc0_inter_witnessDisc1_exact xPosEuc4 xPosEuc4).mpr (Or.inl ⟨rfl,rfl⟩)
  have hAt (i : Fin 2) : (Q.B.S3.S.F' i).core xPosEuc4 = witnessDisc0.core xPosEuc4 := by
    rw [hF]
    fin_cases i
    · rfl
    · exact he.symm
  have hneq : ((0 : Fin 2), xPosEuc4) ≠ ((1 : Fin 2), xPosEuc4) :=
    fun h => (show (0 : Fin 2) ≠ 1 by decide) (congrArg Prod.fst h)
  obtain ⟨k₀,_,_⟩ := Q.B.S3.S.whitneyPair_covers 0 1 _ _ hneq ((hAt 0).trans (hAt 1).symm)
  have every (k : Q.B.S3.S.κ) : witnessDisc0.core xPosEuc4 ∈
      Set.range (Q.B.S3.S.outerCollar k).collarMap := by
    let W := Q.B.S3.S.whitneyPair k
    have both (s : Bool) := hitParameters W.firstDisc W.secondDisc
      (W.firstPoint s) (W.secondPoint s) (W.distinct s)
      (by simpa only [hF] using W.same_image s)
    have usePos (s : Bool) (h : W.firstPoint s = xPosEuc4) :
        witnessDisc0.core xPosEuc4 ∈ Set.range (Q.B.S3.S.outerCollar k).collarMap := by
      obtain ⟨p,_,hp⟩ := Q.B.S3.S.whitneyPair_in_collar k s
      refine ⟨p,hp.trans ?_⟩
      change (Q.B.S3.S.F' W.firstDisc).core (W.firstPoint s) = _
      rw [h,hAt]
    rcases both true with hp | ht
    · exact usePos true hp.1
    rcases both false with hp | hf
    · exact usePos false hp.1
    have st := W.signed true
    have sf := W.signed false
    rw [ht.1, ht.2] at st
    rw [hf.1, hf.2] at sf
    have h := st.symm.trans sf
    norm_num [signToInt] at h
  exact ⟨⟨k₀⟩,⟨fun k l => by
    by_contra hn
    exact disjoint_left.mp (Q.B.S3.S.outerCollar_pw hn) (every k) (every l)⟩,every⟩

/-- On the concrete Euclidean input one can choose the dual widths before
the Stage-3 package or first piping, retaining the original sheet and dual cores. -/
theorem cdxAstra25_euclidean_first_piping_uniform (η : ControlRadius) :
    let P := a4WitnessDETInput (p1aPieceInputRadius η)
    ∃ A : Stage3CassonGeometricData P (p1aPreparedCassonRadius (stage4PieceRadius_A3 η)),
      A.F = witnessDisc ∧ (∀ i, (A.G i).core = (a4WitnessDual i).core) ∧
      ∀ (Q : SwarmW09CStage3BundleWithQNF η P A) (T : SwarmW09CUnifiedFourTubing Q),
        Nonempty Q.B.S3.S.κ ∧
        Injective (fun p : (Q.B.S3.S.κ × Fin 4) × ClosedD2 => (T.M_tubed p.1).core p.2) := by
  intro P
  obtain ⟨A,eqF,eqG,clean⟩ := thin_data η
  refine ⟨A,eqF,eqG,fun Q T => ⟨?_,cdxAstra25_first_piping_of_injective_dual_framings clean T⟩⟩
  exact (cdxAstra25_first_piping_one_label Q eqF).1

/-- A nonempty legal Euclidean first-piping example has collective core
injectivity across all four meridian families, with every original sheet
framing disjoint from all the selected Clifford thickenings. -/
theorem cdxAstra25_euclidean_first_piping_joint_injective (η : ControlRadius) :
    let P := a4WitnessDETInput (p1aPieceInputRadius η)
    ∃ (A : Stage3CassonGeometricData P (p1aPreparedCassonRadius (stage4PieceRadius_A3 η)))
      (Q : SwarmV5FineStage3QNF η P A) (T : SwarmW09CUnifiedFourTubing Q.Q),
      Nonempty Q.Q.B.S3.S.κ ∧ A.F = witnessDisc ∧ (∀ i, (A.G i).core = (a4WitnessDual i).core) ∧
      (∀ i k, Disjoint (range (Q.Q.B.S3.S.F' i).framing) (Q.Q.B.S3.pkg.lift k).model.toThickened.thickening) ∧
      Injective (fun p : (Q.Q.B.S3.S.κ × Fin 4) × ClosedD2 => (T.M_tubed p.1).core p.2) := by
  intro P
  obtain ⟨A,eqF,eqG,allQ⟩ := cdxAstra25_euclidean_first_piping_uniform η
  obtain ⟨Q,dis⟩ := swarmP1AExtra_exists_fineStage3QNF_F_avoid_body η P A
  obtain ⟨T⟩ := swarmW09C_exists_unifiedFourTubing Q.Q
  exact ⟨A,Q,T,(allQ Q.Q T).1,eqF,eqG,dis,(allQ Q.Q T).2⟩

/-- Each of the four meridians is embedded and all distinct-index pairs are disjoint. -/
theorem cdxAstra25_euclidean_first_tubed_caps (η : ControlRadius) :
    let P := a4WitnessDETInput (p1aPieceInputRadius η)
    ∃ (A : Stage3CassonGeometricData P (p1aPreparedCassonRadius (stage4PieceRadius_A3 η)))
      (Q : SwarmV5FineStage3QNF η P A) (T : SwarmW09CUnifiedFourTubing Q.Q),
      Nonempty Q.Q.B.S3.S.κ ∧ A.F = witnessDisc ∧ (∀ i, (A.G i).core = (a4WitnessDual i).core) ∧
      (∀ kt, Injective (T.M_tubed kt).core) ∧
      ∀ k l, k ≠ l → Disjoint (range (T.M_tubed k).core) (range (T.M_tubed l).core) := by
  intro P
  obtain ⟨A,Q,T,hκ,eqF,eqG,_,inj⟩ := cdxAstra25_euclidean_first_piping_joint_injective η
  refine ⟨A,Q,T,hκ,eqF,eqG,?_,?_⟩
  · exact fun k x y eqn => congrArg Prod.snd (inj (a₁ := (k,x)) (a₂ := (k,y)) eqn)
  · rintro k l ne
    rw [disjoint_left]
    rintro _ ⟨x,rfl⟩ ⟨y,hit⟩
    exact ne (congrArg Prod.fst (inj (a₁ := (k,x)) (a₂ := (l,y)) hit.symm))

#print axioms cdxAstra25_first_piping_one_label
#print axioms cdxAstra25_first_piping_of_injective_dual_framings
#print axioms cdxAstra25_euclidean_first_piping_uniform
#print axioms cdxAstra25_first_tubed_offsets_separate
#print axioms cdxAstra25_euclidean_first_tubed_caps
#print axioms cdxAstra25_euclidean_first_piping_joint_injective
end Poincare4DModern.Core
