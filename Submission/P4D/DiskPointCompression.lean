import Submission.P4D.Port436
import Submission.P4D.FlatSourceOpenTransport
import Submission.P4D.ParameterBaseChange
import Submission.P4D.DifferentialGeometry.Topology.ClosedBall.RadialCompression

set_option autoImplicit true
set_option maxHeartbeats 8000000

noncomputable section


noncomputable section
set_option autoImplicit false
open Set Metric Topology
open scoped ContinuousMap
open LashofHandleContract (RegularFamily AgreeNear)
open DifferentialGeometry.Topology

namespace LashofDiskPointCompression

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private def coeff (c : ℝ) (t : unitInterval) : ℝ := 1 - (t : ℝ) + (t : ℝ) * c

private theorem coeff_continuous (c : ℝ) : Continuous (coeff c) :=
  (continuous_const.sub continuous_subtype_val).add
    (continuous_subtype_val.mul continuous_const)

private theorem coeff_pos {c : ℝ} (hc : 0 < c) (hc1 : c ≤ 1)
    (t : unitInterval) : 0 < coeff c t := by
  have h := mul_nonneg (sub_nonneg.mpr t.property.2) (sub_nonneg.mpr hc1)
  unfold coeff
  nlinarith

private theorem coeff_le_one {c : ℝ} (hc1 : c ≤ 1) (t : unitInterval) :
    coeff c t ≤ 1 := by
  have h := mul_nonneg t.property.1 (sub_nonneg.mpr hc1)
  unfold coeff
  nlinarith

private theorem continuous_stretch {T : Type*} [TopologicalSpace T]
    {δ : ℝ} (hδ : 0 < δ) (c : T → ℝ) (hc : Continuous c) :
    Continuous (fun z : T × E => radialStretch δ (c z.1) z.2) := by
  unfold radialStretch
  exact ((continuous_const.add ((hc.comp continuous_fst).mul
    ((continuous_const.max continuous_snd.norm).sub continuous_const))).div
      (continuous_const.max continuous_snd.norm)
      (fun z => (lt_of_lt_of_le hδ (le_max_left δ ‖z.2‖)).ne')).smul continuous_snd

/-- Actual ambient compression homeomorphisms, with positive coefficient at
EVERY time; the limiting coefficient zero is never used as a homeomorphism. -/
def compression (δ c : ℝ) (hδ : 0 < δ) (hc : 0 < c) (hc1 : c ≤ 1)
    (t : unitInterval) : E ≃ₜ E :=
  radialStretchHomeomorph δ (coeff c t) hδ (coeff_pos hc hc1 t)

theorem continuous_compression (δ c : ℝ) (hδ : 0 < δ) (hc : 0 < c) (hc1 : c ≤ 1) :
    Continuous (fun z : unitInterval × E => compression δ c hδ hc hc1 z.1 z.2) :=
  continuous_stretch hδ (coeff c) (coeff_continuous c)

theorem continuous_compression_symm (δ c : ℝ) (hδ : 0 < δ) (hc : 0 < c)
    (hc1 : c ≤ 1) :
    Continuous (fun z : unitInterval × E => (compression δ c hδ hc hc1 z.1).symm z.2) :=
  continuous_stretch hδ (fun t => (coeff c t)⁻¹)
    ((coeff_continuous c).inv₀ fun t => (coeff_pos hc hc1 t).ne')

@[simp] theorem compression_zero (δ c : ℝ) (hδ : 0 < δ) (hc : 0 < c)
    (hc1 : c ≤ 1) (x : E) : compression δ c hδ hc hc1 0 x = x := by
  change radialStretch δ (coeff c 0) x = x
  have hn : max δ ‖x‖ ≠ 0 := (lt_of_lt_of_le hδ (le_max_left _ _)).ne'
  simp [coeff,radialStretch,hn]

theorem compression_fixed (δ c : ℝ) (hδ : 0 < δ) (hc : 0 < c)
    (hc1 : c ≤ 1) (t : unitInterval) {x : E} (hx : ‖x‖ ≤ δ) :
    compression δ c hδ hc hc1 t x = x := radialStretch_of_norm_le hδ hx

theorem compression_preserves_disk {δ c : ℝ} (hδ : 0 < δ)
    (hc : 0 < c) (hc1 : c ≤ 1) (t : unitInterval) :
    MapsTo (compression δ c hδ hc hc1 t) (closedBall (0:E) 1) (closedBall 0 1) := by
  intro x hx
  rw [mem_closedBall_zero_iff] at hx ⊢
  by_cases hxδ : ‖x‖ ≤ δ
  · rw [compression_fixed δ c hδ hc hc1 t hxδ]
    exact hx
  · change ‖radialStretch δ (coeff c t) x‖ ≤ 1
    rw [norm_radialStretch_of_le_norm hδ (coeff_pos hc hc1 t) (le_of_not_ge hxδ)]
    have hmul := mul_le_mul_of_nonneg_right (coeff_le_one hc1 t)
      (sub_nonneg.mpr (le_of_not_ge hxδ))
    linarith

/-- A parameter-preserving WHOLE source homeomorphism, not a collection of
unrelated slice embeddings. It supplies true total regularity after restriction. -/
def sourceHomeomorph {A : Type*} [TopologicalSpace A]
    (δ c : ℝ) (hδ : 0 < δ) (hc : 0 < c) (hc1 : c ≤ 1) :
    ((A × unitInterval) × E) ≃ₜ ((A × unitInterval) × E) where
  toFun z := (z.1,compression δ c hδ hc hc1 z.1.2 z.2)
  invFun z := (z.1,(compression δ c hδ hc hc1 z.1.2).symm z.2)
  left_inv z := Prod.ext rfl ((compression δ c hδ hc hc1 z.1.2).symm_apply_apply z.2)
  right_inv z := Prod.ext rfl ((compression δ c hδ hc hc1 z.1.2).apply_symm_apply z.2)
  continuous_toFun := continuous_fst.prodMk
    ((continuous_compression δ c hδ hc hc1).comp
      ((continuous_snd.comp continuous_fst).prodMk continuous_snd))
  continuous_invFun := continuous_fst.prodMk
    ((continuous_compression_symm δ c hδ hc hc1).comp
      ((continuous_snd.comp continuous_fst).prodMk continuous_snd))

variable [ProperSpace E]

/-- Compress the original point-agreement into an entire disk, and compare the
original disk family to the resulting extension by an actual total regular
homotopy. No compression, extension or homotopy is supplied as an input. -/
theorem exists_disk_point_comparison {A B Q : Type*}
    [TopologicalSpace A] [TopologicalSpace B] [TopologicalSpace Q]
    (V U : TopologicalSpace.Opens E) (hDV : closedBall (0:E) 1 ⊆ V)
    (_h0U : (0:E) ∈ U) (F : RegularFamily A V Q) (H : RegularFamily B U Q)
    (r : C(A,B)) (hagree : AgreeNear ({0}:Set E) F.eval (H.along r)) :
    ∃ (N : TopologicalSpace.Opens E) (_hDN : closedBall (0:E) 1 ⊆ N)
      (hNV : N ≤ V) (e : E ≃ₜ E) (heN : MapsTo e N U)
      (G : RegularFamily B N Q) (K : RegularFamily (A × unitInterval) N Q),
      (∀ b (x:N), G.eval (b,x) = H.eval (b,⟨e x.val,heN x.property⟩)) ∧
      (∀ a (x:N), K.eval ((a,0),x) = F.eval (a,⟨x.val,hNV x.property⟩)) ∧
      (∀ a (x:N), K.eval ((a,1),x) = G.eval (r a,x)) ∧
      AgreeNear ({0}:Set E) K.eval
        (F.along (ContinuousMap.fst : C(A × unitInterval,A))) ∧
      AgreeNear ({0}:Set E) G.eval H.eval := by
  obtain ⟨O,h0O,hOV,hOU,hagreeO⟩ := hagree
  obtain ⟨ρ,hρ,hρO⟩ := Metric.isOpen_iff.mp O.isOpen 0 (h0O (mem_singleton _))
  let ε : ℝ := min (ρ/2) (1/2)
  have hε : 0 < ε := lt_min (half_pos hρ) (by norm_num)
  have hερ : ε < ρ := (min_le_left _ _).trans_lt (by linarith)
  have hε1 : ε < 1 := (min_le_right _ _).trans_lt (by norm_num)
  let δ := ε/2
  let c := δ/2
  have hδ : 0 < δ := half_pos hε
  have hc : 0 < c := half_pos hδ
  have hc1 : c ≤ 1 := by dsimp [c,δ]; linarith
  let e := compression (E := E) δ c hδ hc hc1 1
  have hεO : ball (0:E) ε ⊆ O := (ball_subset_ball hερ.le).trans hρO
  have hlast : MapsTo e (closedBall (0:E) 1) O := by
    intro x hx
    apply hεO
    rw [mem_ball_zero_iff]
    by_cases hxδ : ‖x‖ ≤ δ
    · rw [show e x = x from compression_fixed δ c hδ hc hc1 1 hxδ]
      exact hxδ.trans_lt (by dsimp [δ]; linarith)
    · change ‖radialStretch δ (coeff c 1) x‖ < ε
      have hco : coeff c 1 = c := by simp [coeff]
      rw [hco,norm_radialStretch_of_le_norm hδ hc (le_of_not_ge hxδ)]
      have hx1 : ‖x‖ ≤ 1 := mem_closedBall_zero_iff.mp hx
      have hm := mul_le_mul_of_nonneg_left (sub_le_sub_right hx1 δ) hc.le
      have hm' : c * (1-δ) ≤ c := by nlinarith [mul_nonneg hc.le hδ.le]
      dsimp [c,δ] at *
      linarith
  have hopen : IsOpen {z : unitInterval × E |
      compression δ c hδ hc hc1 z.1 z.2 ∈ V ∧ e z.2 ∈ O} :=
    (V.isOpen.preimage (continuous_compression δ c hδ hc hc1)).inter
      (O.isOpen.preimage (e.continuous.comp continuous_snd))
  have hwhole : (univ : Set unitInterval) ×ˢ closedBall (0:E) 1 ⊆
      {z | compression δ c hδ hc hc1 z.1 z.2 ∈ V ∧ e z.2 ∈ O} := by
    rintro ⟨t,x⟩ ⟨_,hx⟩
    exact ⟨hDV (compression_preserves_disk hδ hc hc1 t hx),hlast hx⟩
  obtain ⟨J,S,_hJ,hS,hIJ,hDS,hJS⟩ := generalized_tube_lemma isCompact_univ
    (isCompact_closedBall (0:E) 1) hopen hwhole
  let N : TopologicalSpace.Opens E := ⟨S,hS⟩ ⊓ V
  have hDN : closedBall (0:E) 1 ⊆ N := fun x hx => ⟨hDS hx,hDV hx⟩
  have hNV : N ≤ V := inf_le_right
  have hpath (t : unitInterval) (x : N) : compression δ c hδ hc hc1 t x.val ∈ V :=
    (hJS (show (t,x.val) ∈ J ×ˢ S from ⟨hIJ (mem_univ t),x.property.1⟩)).1
  have heO : MapsTo e N O := by
    intro x hx
    exact (hJS (show ((0:unitInterval),x) ∈ J ×ˢ S from
      ⟨hIJ (mem_univ _),hx.1⟩)).2
  have heN : MapsTo e N U := fun _ hx => hOU (heO hx)
  let G := LashofSourceTransport.pullOpen e N U heN H
  let j : (A × unitInterval) × N → (A × unitInterval) × V :=
    fun z => (z.1,⟨compression δ c hδ hc hc1 z.1.2 z.2.val,hpath z.1.2 z.2⟩)
  have hj : IsOpenEmbedding j := by
    apply IsOpenEmbedding.of_comp j
      (IsOpenEmbedding.id.prodMap V.isOpen.isOpenEmbedding_subtypeVal)
    exact (sourceHomeomorph (A := A) δ c hδ hc hc1).isOpenEmbedding.comp
      (IsOpenEmbedding.id.prodMap N.isOpen.isOpenEmbedding_subtypeVal)
  let Ft := F.reparam (ContinuousMap.fst : C(A × unitInterval,A))
  let K : RegularFamily (A × unitInterval) N Q :=
    { eval := Ft.eval.comp ⟨j,hj.continuous⟩
      regular := Ft.regular.comp hj.isLocalHomeomorph }
  have hK (a : A) (t : unitInterval) (x : N) :
      K.eval ((a,t),x) = F.eval (a,⟨compression δ c hδ hc hc1 t x.val,hpath t x⟩) := rfl
  let W : TopologicalSpace.Opens E := ⟨ball 0 δ,isOpen_ball⟩
  have hδ1 : δ ≤ 1 := by dsimp [δ]; linarith
  have hWN : W ≤ N := by
    intro x hx
    exact hDN (mem_closedBall_zero_iff.mpr ((mem_ball_zero_iff.mp hx).le.trans hδ1))
  have h0W : ({0}:Set E) ⊆ W := by
    intro x hx
    have hx0 : x = 0 := hx
    rw [hx0]
    exact mem_ball_self hδ
  refine ⟨N,hDN,hNV,e,heN,G,K,(fun _ _ => rfl),?_,?_,?_,?_⟩
  · intro a x
    rw [hK]
    apply congrArg (fun y : V => F.eval (a,y))
    exact Subtype.ext (compression_zero δ c hδ hc hc1 x.val)
  · intro a x
    rw [hK]
    exact hagreeO a ⟨e x.val,heO x.property⟩
  · refine ⟨W,h0W,hWN,hWN.trans hNV,?_⟩
    intro p x
    rw [hK]
    apply congrArg (fun y : V => F.eval (p.1,y))
    exact Subtype.ext (compression_fixed δ c hδ hc hc1 p.2
      (mem_ball_zero_iff.mp x.property).le)
  · refine ⟨W,h0W,hWN,?_,?_⟩
    · intro x hx
      have heq : e x = x := compression_fixed δ c hδ hc hc1 1
        (mem_ball_zero_iff.mp hx).le
      rw [← heq]
      exact heN (hWN hx)
    · intro b x
      change H.eval (b,⟨e x.val,heN (hWN x.property)⟩) = _
      apply congrArg (fun y : U => H.eval (b,y))
      exact Subtype.ext (compression_fixed δ c hδ hc hc1 1
        (mem_ball_zero_iff.mp x.property).le)

omit [ProperSpace E] in
/-- The point-to-disk direction needs NO previously given disk family: a real
ambient compression extends the same original point germ. This is the actual
geometric step for surjectivity, separate from mapping-space conclusions. -/
theorem exists_point_germ_disk_extension {B Q : Type*}
    [TopologicalSpace B] [TopologicalSpace Q]
    (U : TopologicalSpace.Opens E) (h0U : (0:E) ∈ U)
    (H : RegularFamily B U Q) :
    ∃ (N : TopologicalSpace.Opens E) (_hDN : closedBall (0:E) 1 ⊆ N)
      (e : E ≃ₜ E) (heN : MapsTo e N U) (G : RegularFamily B N Q),
      (∀ b (x:N), G.eval (b,x) = H.eval (b,⟨e x.val,heN x.property⟩)) ∧
      AgreeNear ({0}:Set E) G.eval H.eval := by
  obtain ⟨ρ,hρ,hρU⟩ := Metric.isOpen_iff.mp U.isOpen 0 h0U
  let ε : ℝ := min (ρ/2) (1/2)
  let δ := ε/2
  have hε : 0 < ε := lt_min (half_pos hρ) (by norm_num)
  have hδ : 0 < δ := half_pos hε
  have hδε : δ < ε := by dsimp [δ]; linarith
  have hε1 : ε < 1 := (min_le_right _ _).trans_lt (by norm_num)
  have hερ : ε < ρ := (min_le_left _ _).trans_lt (by linarith)
  obtain ⟨e,hfix,hmap⟩ := exists_radial_compression (E := E) hδ hδε hε1
  let N : TopologicalSpace.Opens E := ⟨e ⁻¹' U,U.isOpen.preimage e.continuous⟩
  have hDN : closedBall (0:E) 1 ⊆ N :=
    fun _ hx => hρU (ball_subset_ball hερ.le (hmap hx))
  have heN : MapsTo e N U := fun _ hx => hx
  let G := LashofSourceTransport.pullOpen e N U heN H
  let W : TopologicalSpace.Opens E := ⟨ball 0 δ,isOpen_ball⟩
  have hWU : W ≤ U := fun _ hx => hρU
    (ball_subset_ball (hδε.trans hερ).le hx)
  have hWN : W ≤ N := by
    intro x hx
    change e x ∈ U
    rw [hfix x (mem_ball_zero_iff.mp hx).le]
    exact hWU hx
  refine ⟨N,hDN,e,heN,G,(fun _ _ => rfl),W,?_,hWN,hWU,?_⟩
  · intro x hx
    have hx0 : x = 0 := hx
    rw [hx0]
    exact mem_ball_self hδ
  · intro b x
    change H.eval (b,⟨e x.val,heN (hWN x.property)⟩) = _
    apply congrArg (fun y : U => H.eval (b,y))
    exact Subtype.ext (hfix x.val (mem_ball_zero_iff.mp x.property).le)

end LashofDiskPointCompression
