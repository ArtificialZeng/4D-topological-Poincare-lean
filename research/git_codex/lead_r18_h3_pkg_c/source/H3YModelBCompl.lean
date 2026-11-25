import H3YModelBStage
/-! # H3YModelBCompl — Monotonicity propagation & 25-set union `Wfinal_simplyConnected` (MODEL) -/
noncomputable section
set_option autoImplicit false
open Set Function Metric Topology TopologicalSpace
open scoped ContinuousMap unitInterval
namespace Poincare4D.H3Y.Model
open Poincare4D.H3Y
theorem liftOpen_sub_Kcompl {P Q : Set (ℝ × ℝ)}
    (hP2 : ∀ p ∈ P, |p.1| < 2 ∧ |p.2| < 2) (hQ2 : ∀ q ∈ Q, |q.1| < 3 / 8 ∧ |q.2| < 3 / 8)
    (hD : ∀ p ∈ P, ∀ q ∈ Q, ¬(p.2 = 0 ∧ q.2 = 0))
    (hA : ∀ p ∈ P, ∀ q ∈ Q, ¬(p.1 ^ 2 + p.2 ^ 2 = 1 ∧ q.1 = 0))
    (hT : ∀ p ∈ P, ∀ q ∈ Q, ¬(mu (⟨p.1, p.2⟩ - c0) ≤ 1 / 2 ∧ |q.1| ≤ 1 / 8 ∧ |q.2| ≤ 1 / 8)) :
    liftOpen P Q ⊆ Kmodelᶜ := by
  intro x hx hk
  have hxU2 : x.val.1 ∈ U2 := ⟨(hP2 _ hx.2.1).1, (hP2 _ hx.2.1).2, (hQ2 _ hx.2.2).1, (hQ2 _ hx.2.2).2⟩
  rcases hk with (⟨s, hs⟩ | ⟨s, hs⟩) | ht
  · have hm := (mem_modelD_iff _).mp ((dStd_mem_U2_iff hxU2).mp ⟨s, congrArg (fun p : ModelFour => p.val.1) hs⟩)
    exact hD _ hx.2.1 _ hx.2.2 ⟨hm.1, hm.2⟩
  · have hm := (mem_modelA_iff _).mp ((aStd_mem_U2_iff hxU2).mp ⟨s, congrArg (fun p : ModelFour => p.val.1) hs⟩)
    exact hA _ hx.2.1 _ hx.2.2 ⟨hm.1, hm.2⟩
  · exact hT _ hx.2.1 _ hx.2.2 ⟨ht.2.1, ht.2.2.1, ht.2.2.2⟩
theorem BInv_Wtop : BInv Wtop := fun _ _ h hn => (hn h).elim
theorem BInv_union {W1 W2 : Set ModelFour} (h1 : BInv W1) (h2 : BInv W2) : BInv (W1 ∪ W2) :=
  fun p q h hn q' hq' => h.elim (fun ha => Or.inl (h1 p q ha hn q' hq')) (fun hb => Or.inr (h2 p q hb hn q' hq'))
theorem BInv_liftB (P : Set (ℝ × ℝ)) : BInv (liftOpen P Bbox) := fun _ _ h _ _ hq' => ⟨by norm_num [toModelFour0], h.2.1, hq'⟩
theorem X2Mono_Wtop (s : ℝ) : X2Mono Wtop s := fun _ _ h hn => (hn h).elim
theorem X2Mono_union {W1 W2 : Set ModelFour} {s : ℝ} (h1 : X2Mono W1 s) (h2 : X2Mono W2 s) : X2Mono (W1 ∪ W2) s :=
  fun p q h hn hsq u => h.elim (fun ha => Or.inl (h1 p q ha hn hsq u)) (fun hb => Or.inr (h2 p q hb hn hsq u))
theorem X2Mono_of_BInv {W : Set ModelFour} (hB : BInv W) {s : ℝ} (hs : s = 1 ∨ s = -1)
    (hQ : ∀ p q, toModelFour0 (mk4 p q) ∈ W → toModelFour0 (mk4 p q) ∉ Wtop → q ∈ Bbox) : X2Mono W s := by
  intro p q h hn _ u; have hqB := hQ p q h hn
  have h516 : |s * (5 / 16 : ℝ)| < 3 / 8 := by rcases hs with rfl | rfl <;> norm_num
  refine hB p q h hn _ ⟨?_, hqB.2⟩
  calc |(1 - u.val) * q.1 + u.val * (s * (5 / 16))|
      ≤ (1 - u.val) * |q.1| + u.val * |s * (5 / 16)| := by
        simpa [abs_mul, abs_of_nonneg (sub_nonneg.mpr u.property.2), abs_of_nonneg u.property.1] using abs_add_le ((1 - u.val) * q.1) (u.val * (s * (5 / 16)))
    _ < 3 / 8 := convex_lt (sub_nonneg.mpr u.property.2) u.property.1 (by ring) hqB.1 h516
theorem X2Mono_Qx2 (P : Set (ℝ × ℝ)) {lo hi s : ℝ} (hs : s = 1 ∨ s = -1)
    (hlo : s = 1 → 0 ≤ lo ∧ lo < 5 / 16 ∧ hi = 3 / 8) (hhi : s = -1 → lo = -3 / 8 ∧ -5 / 16 < hi ∧ hi ≤ 0) :
    X2Mono (liftOpen P (Qx2 lo hi)) s := fun _ _ h _ _ u => by
  dsimp [liftOpen, toModelFour0, mk4, Qx2] at h ⊢; rcases hs with rfl | rfl
  · obtain ⟨_, hlt, rfl⟩ := hlo rfl
    exact ⟨by norm_num, h.2.1, convex_gt (sub_nonneg.mpr u.property.2) u.property.1 (by ring) h.2.2.1 (by linarith),
      convex_lt (sub_nonneg.mpr u.property.2) u.property.1 (by ring) h.2.2.2.1 (by norm_num), h.2.2.2.2⟩
  · obtain ⟨rfl, hlt, _⟩ := hhi rfl
    exact ⟨by norm_num, h.2.1, convex_gt (sub_nonneg.mpr u.property.2) u.property.1 (by ring) h.2.2.1 (by norm_num),
      convex_lt (sub_nonneg.mpr u.property.2) u.property.1 (by ring) h.2.2.2.1 (by linarith), h.2.2.2.2⟩
theorem X2Mono_Qx2_opp (P : Set (ℝ × ℝ)) {lo hi s : ℝ} (hopp : ∀ q ∈ Qx2 lo hi, s * q.1 ≤ 0) : X2Mono (liftOpen P (Qx2 lo hi)) s :=
  fun _ q h _ hsq _ => (not_lt.mpr (hopp q h.2.2) hsq).elim
theorem X2Mono_Qx3 (P : Set (ℝ × ℝ)) {lo hi s : ℝ} (hs : s = 1 ∨ s = -1) : X2Mono (liftOpen P (Qx3 lo hi)) s := fun _ q h _ _ u => by
  dsimp [liftOpen, toModelFour0, mk4, Qx3] at h ⊢
  have h516 : |s * (5 / 16 : ℝ)| < 3 / 8 := by rcases hs with rfl | rfl <;> norm_num
  refine ⟨by norm_num, h.2.1, ?_, h.2.2.2.1, h.2.2.2.2⟩
  calc |(1 - u.val) * q.1 + u.val * (s * (5 / 16))|
      ≤ (1 - u.val) * |q.1| + u.val * |s * (5 / 16)| := by
        simpa [abs_mul, abs_of_nonneg (sub_nonneg.mpr u.property.2), abs_of_nonneg u.property.1] using abs_add_le ((1 - u.val) * q.1) (u.val * (s * (5 / 16)))
    _ < 3 / 8 := convex_lt (sub_nonneg.mpr u.property.2) u.property.1 (by ring) h.2.2.1 h516
theorem X3Mono_Wtop (s : ℝ) : X3Mono Wtop s := fun _ _ h hn => (hn h).elim
theorem X3Mono_union {W1 W2 : Set ModelFour} {s : ℝ} (h1 : X3Mono W1 s) (h2 : X3Mono W2 s) : X3Mono (W1 ∪ W2) s :=
  fun p q h hn hsq u => h.elim (fun ha => Or.inl (h1 p q ha hn hsq u)) (fun hb => Or.inr (h2 p q hb hn hsq u))
theorem X3Mono_liftB (P : Set (ℝ × ℝ)) {s : ℝ} (hs : s = 1 ∨ s = -1) : X3Mono (liftOpen P Bbox) s := fun _ q h _ _ u => by
  dsimp [liftOpen, toModelFour0, mk4, Bbox] at h ⊢
  have h516 : |s * (5 / 16 : ℝ)| < 3 / 8 := by rcases hs with rfl | rfl <;> norm_num
  refine ⟨by norm_num, h.2.1, h.2.2.1, ?_⟩
  calc |(1 - u.val) * q.2 + u.val * (s * (5 / 16))|
      ≤ (1 - u.val) * |q.2| + u.val * |s * (5 / 16)| := by
        simpa [abs_mul, abs_of_nonneg (sub_nonneg.mpr u.property.2), abs_of_nonneg u.property.1] using abs_add_le ((1 - u.val) * q.2) (u.val * (s * (5 / 16)))
    _ < 3 / 8 := convex_lt (sub_nonneg.mpr u.property.2) u.property.1 (by ring) h.2.2.2 h516
theorem X3Mono_Qx2 (P : Set (ℝ × ℝ)) {lo hi s : ℝ} (hs : s = 1 ∨ s = -1) : X3Mono (liftOpen P (Qx2 lo hi)) s := fun _ q h _ _ u => by
  dsimp [liftOpen, toModelFour0, mk4, Qx2] at h ⊢
  have h516 : |s * (5 / 16 : ℝ)| < 3 / 8 := by rcases hs with rfl | rfl <;> norm_num
  refine ⟨by norm_num, h.2.1, h.2.2.1, h.2.2.2.1, ?_⟩
  calc |(1 - u.val) * q.2 + u.val * (s * (5 / 16))|
      ≤ (1 - u.val) * |q.2| + u.val * |s * (5 / 16)| := by
        simpa [abs_mul, abs_of_nonneg (sub_nonneg.mpr u.property.2), abs_of_nonneg u.property.1] using abs_add_le ((1 - u.val) * q.2) (u.val * (s * (5 / 16)))
    _ < 3 / 8 := convex_lt (sub_nonneg.mpr u.property.2) u.property.1 (by ring) h.2.2.2.2 h516
theorem X3Mono_Qx3 (P : Set (ℝ × ℝ)) {lo hi s : ℝ} (hs : s = 1 ∨ s = -1)
    (hlo : s = 1 → 0 ≤ lo ∧ lo < 5 / 16 ∧ hi = 3 / 8) (hhi : s = -1 → lo = -3 / 8 ∧ -5 / 16 < hi ∧ hi ≤ 0) :
    X3Mono (liftOpen P (Qx3 lo hi)) s := fun _ _ h _ _ u => by
  dsimp [liftOpen, toModelFour0, mk4, Qx3] at h ⊢; rcases hs with rfl | rfl
  · obtain ⟨_, hlt, rfl⟩ := hlo rfl
    exact ⟨by norm_num, h.2.1, h.2.2.1, convex_gt (sub_nonneg.mpr u.property.2) u.property.1 (by ring) h.2.2.2.1 (by linarith),
      convex_lt (sub_nonneg.mpr u.property.2) u.property.1 (by ring) h.2.2.2.2 (by norm_num)⟩
  · obtain ⟨rfl, hlt, _⟩ := hhi rfl
    exact ⟨by norm_num, h.2.1, h.2.2.1, convex_gt (sub_nonneg.mpr u.property.2) u.property.1 (by ring) h.2.2.2.1 (by norm_num),
      convex_lt (sub_nonneg.mpr u.property.2) u.property.1 (by ring) h.2.2.2.2 (by linarith)⟩
theorem X3Mono_Qx3_opp (P : Set (ℝ × ℝ)) {lo hi s : ℝ} (hopp : ∀ q ∈ Qx3 lo hi, s * q.2 ≤ 0) : X3Mono (liftOpen P (Qx3 lo hi)) s :=
  fun _ q h _ hsq _ => (not_lt.mpr (hopp q h.2.2) hsq).elim
theorem X3Mono_Qquad (P : Set (ℝ × ℝ)) {s2 s3 s : ℝ} (hs : s = 1 ∨ s = -1) (hs3 : s3 = 1 ∨ s3 = -1) :
    X3Mono (liftOpen P (Qquad s2 s3)) s := fun _ q h _ hsq u => by
  dsimp [liftOpen, toModelFour0, mk4, Qquad] at h ⊢; rcases hs with rfl | rfl <;> rcases hs3 with rfl | rfl
  · have hp : 0 < (1 - u.val) * q.2 + u.val * (1 * (5 / 16)) :=
      convex_gt (sub_nonneg.mpr u.property.2) u.property.1 (by ring) (by linarith [h.2.2.2.2.1]) (by norm_num)
    refine ⟨by norm_num, h.2.1, h.2.2.1, h.2.2.2.1, by linarith, ?_⟩
    rw [abs_of_pos hp]; exact convex_lt (sub_nonneg.mpr u.property.2) u.property.1 (by ring) (abs_lt.mp h.2.2.2.2.2).2 (by norm_num)
  · linarith [h.2.2.2.2.1, hsq]
  · linarith [h.2.2.2.2.1, hsq]
  · have hn : (1 - u.val) * q.2 + u.val * (-1 * (5 / 16)) < 0 :=
      convex_lt (sub_nonneg.mpr u.property.2) u.property.1 (by ring) (by linarith [h.2.2.2.2.1]) (by norm_num)
    refine ⟨by norm_num, h.2.1, h.2.2.1, h.2.2.2.1, by linarith, ?_⟩
    rw [abs_of_neg hn]
    linarith [convex_gt (sub_nonneg.mpr u.property.2) u.property.1 (by ring) (abs_lt.mp h.2.2.2.2.2).1 (by norm_num : -(3 / 8 : ℝ) < -1 * (5 / 16))]
def Pshad (rot : Bool) (s : ℝ) : Set (ℝ × ℝ) :=
  ((if rot then mulIHomeo else Homeomorph.refl ℂ).trans (psi.trans cToR2)) '' complexHalfAnnulus s
theorem Pshad_props (rot : Bool) {s : ℝ} (hs : s = 1 ∨ s = -1) :
    IsOpen (Pshad rot s) ∧ Nonempty (ContractibleSet (Pshad rot s)) ∧
    ∀ p ∈ Pshad rot s, 0 < p.2 ∧ p.1 ^ 2 + p.2 ^ 2 < 1 ∧ 1 / 2 < mu (⟨p.1, p.2⟩ - c0) := by
  let e := (if rot then mulIHomeo else Homeomorph.refl ℂ).trans (psi.trans cToR2)
  refine ⟨e.isOpenMap _ (isOpen_complexHalfAnnulus s), ⟨contractible_homeo_image e (contractible_complexHalfAnnulus hs)⟩, ?_⟩
  rintro p ⟨z, hz, rfl⟩
  have hnorm : ‖(if rot then mulIHomeo else Homeomorph.refl ℂ) z‖ = ‖z‖ := by cases rot <;> simp [mulIHomeo]
  have hmu : mu (⟨(e z).1, (e z).2⟩ - c0) = ‖z‖ / (2 * r0) := by
    change mu (psiFun ((if rot then mulIHomeo else Homeomorph.refl ℂ) z) - c0) = ‖z‖ / (2 * r0); rw [psiFun_mu, hnorm]
  have hmu_gt : 1 / 2 < mu (⟨(e z).1, (e z).2⟩ - c0) := by rw [hmu]; exact (lt_div_iff₀ (by positivity [r0_pos])).mpr (by linarith [hz.1])
  have hmu_lt : mu (⟨(e z).1, (e z).2⟩ - c0) < 1 := by rw [hmu]; exact (div_lt_one (by positivity [r0_pos])).mpr hz.2.1
  have hhd := (mu_lt_iff_halfDisk (⟨(e z).1, (e z).2⟩ - c0)).mp hmu_lt; rw [sub_add_cancel] at hhd; exact ⟨hhd.1, hhd.2, hmu_gt⟩
theorem mu_half_pair {a b : ℝ} (h : mu (⟨a, b⟩ - c0) ≤ 1 / 2) : 1 / 4 ≤ b ∧ a ^ 2 + b ^ 2 ≤ 9 / 16 := mu_le_half_bounds h
def WA : Set ModelFour := Wtop ∪ liftOpen P_ni Bbox ∪ liftOpen (halfAnnulus (-1) 1) Bbox ∪ liftOpen (halfAnnulus 1 1) Bbox ∪
  liftOpen (Pshad false 1) Bbox ∪ liftOpen (Pshad false (-1)) Bbox ∪ liftOpen (Pshad true 1) Bbox ∪ liftOpen (Pshad true (-1)) Bbox
def WB : Set ModelFour := WA ∪ liftOpen P_dp (Qx2 (1 / 8) (3 / 8)) ∪ liftOpen P_dp (Qx2 (-3 / 8) (-1 / 8)) ∪
  liftOpen P_dp (Qx3 (1 / 8) (3 / 8)) ∪ liftOpen P_dp (Qx3 (-3 / 8) (-1 / 8))
def WC : Set ModelFour := WB ∪ liftOpen (halfAnnulus 1 (3 / 4)) (Qx2 0 (3 / 8)) ∪ liftOpen (halfAnnulus 1 (3 / 4)) (Qx2 (-3 / 8) 0) ∪
  liftOpen (halfAnnulus (-1) (3 / 4)) (Qx2 0 (3 / 8)) ∪ liftOpen (halfAnnulus (-1) (3 / 4)) (Qx2 (-3 / 8) 0)
def WD : Set ModelFour := WC ∪ liftOpen P_ci (Qx3 0 (3 / 8)) ∪ liftOpen P_ci (Qx3 (-3 / 8) 0) ∪
  liftOpen P_cr (Qx3 0 (3 / 8)) ∪ liftOpen P_cr (Qx3 (-3 / 8) 0) ∪ liftOpen P_cl (Qx3 0 (3 / 8)) ∪ liftOpen P_cl (Qx3 (-3 / 8) 0)
def Wfinal : Set ModelFour := WD ∪ liftOpen P_ca (Qquad 1 1) ∪ liftOpen P_ca (Qquad (-1) 1) ∪
  liftOpen P_ca (Qquad 1 (-1)) ∪ liftOpen P_ca (Qquad (-1) (-1))
theorem hSubA1 : liftOpen P_ni Bbox ⊆ Kmodelᶜ := liftOpen_sub_Kcompl (fun _ h => ⟨h.1, h.2.1⟩) (fun _ h => h)
  (fun _ hp _ _ h => by linarith [hp.2.2.2.1, h.1]) (fun _ hp _ _ h => by linarith [hp.2.2.2.2, h.1]) (fun _ hp _ _ h => by linarith [hp.2.2.2.1, (mu_half_pair h.1).1])
theorem hSubA2 : liftOpen (halfAnnulus (-1) 1) Bbox ⊆ Kmodelᶜ := liftOpen_sub_Kcompl (fun _ h => ⟨h.1, h.2.1⟩) (fun _ h => h)
  (fun _ hp _ _ h => by linarith [hp.2.2.1, h.1]) (fun _ hp _ _ h => by linarith [hp.2.2.2, h.1]) (fun _ hp _ _ h => by linarith [hp.2.2.1, (mu_half_pair h.1).1])
theorem hSubA3 : liftOpen (halfAnnulus 1 1) Bbox ⊆ Kmodelᶜ := liftOpen_sub_Kcompl (fun _ h => ⟨h.1, h.2.1⟩) (fun _ h => h)
  (fun _ hp _ _ h => by linarith [hp.2.2.1, h.1]) (fun _ hp _ _ h => by linarith [hp.2.2.2, h.1]) (fun _ hp _ _ h => by linarith [hp.2.2.2, (mu_half_pair h.1).2])
theorem hSubShad (rot : Bool) {s : ℝ} (hs : s = 1 ∨ s = -1) : liftOpen (Pshad rot s) Bbox ⊆ Kmodelᶜ :=
  have hp := (Pshad_props rot hs).2.2
  liftOpen_sub_Kcompl (fun p h => ⟨abs_lt.mpr ⟨by nlinarith [(hp p h).2.1], by nlinarith [(hp p h).2.1]⟩, abs_lt.mpr ⟨by nlinarith [(hp p h).2.1], by nlinarith [(hp p h).2.1]⟩⟩)
    (fun _ h => h) (fun p h _ _ hd => by linarith [(hp p h).1, hd.1]) (fun p h _ _ ha => by linarith [(hp p h).2.1, ha.1]) (fun p h _ _ ht => by linarith [(hp p h).2.2, ht.1])
theorem hSubB {Q : Set (ℝ × ℝ)} (hQ2 : ∀ q ∈ Q, |q.1| < 3 / 8 ∧ |q.2| < 3 / 8) (hQt : ∀ q ∈ Q, 1 / 8 < |q.1| ∨ 1 / 8 < |q.2|) : liftOpen P_dp Q ⊆ Kmodelᶜ :=
  liftOpen_sub_Kcompl (fun _ h => ⟨h.1, h.2.1⟩) hQ2 (fun _ hp _ _ h => by linarith [hp.2.2.1, h.1]) (fun _ hp _ _ h => by linarith [hp.2.2.2.2, h.1])
    (fun _ _ q hq h => by rcases hQt q hq with h1 | h2 <;> linarith [h.2.1, h.2.2])
theorem hSubC {s lo hi : ℝ} (hs : s = 1 ∨ s = -1) (hq : ∀ q ∈ Qx2 lo hi, |q.1| < 3 / 8 ∧ q.1 ≠ 0) : liftOpen (halfAnnulus s (3 / 4)) (Qx2 lo hi) ⊆ Kmodelᶜ :=
  liftOpen_sub_Kcompl (fun _ h => ⟨h.1, h.2.1⟩) (fun q h => ⟨(hq q h).1, h.2.2⟩) (fun _ hp _ _ h => by rcases hs with rfl | rfl <;> linarith [hp.2.2.1, h.1])
    (fun _ _ q h hA => (hq q h).2 hA.2) (fun _ hp _ _ ht => by have hb := (mu_half_pair ht.1).2; linarith [hp.2.2.2])
theorem hSubQ {s2 s3 : ℝ} (h2 : s2 = 1 ∨ s2 = -1) (h3 : s3 = 1 ∨ s3 = -1) : liftOpen P_ca (Qquad s2 s3) ⊆ Kmodelᶜ :=
  liftOpen_sub_Kcompl (fun _ h => ⟨abs_lt.mpr ⟨h.1, h.2.1⟩, abs_lt.mpr ⟨h.2.2.1, by linarith [h.2.2.2]⟩⟩) (fun _ h => ⟨h.2.1, h.2.2.2⟩)
    (fun _ _ q h hd => by rcases h3 with rfl | rfl <;> linarith [h.2.2.1, hd.2]) (fun _ _ q h ha => by rcases h2 with rfl | rfl <;> linarith [h.1, ha.2])
    (fun _ hp _ _ ht => by linarith [hp.2.2.2, (mu_half_pair ht.1).1])
private theorem WA_props : IsOpen WA ∧ SimplyConnectedSet WA ∧ Wtop ⊆ WA ∧ X2Mono WA 1 ∧ X2Mono WA (-1) ∧ X3Mono WA 1 ∧ X3Mono WA (-1) := by
  have h1s := step_B isOpen_Wtop Wtop_simplyConnected subset_rfl BInv_Wtop (openHD (-2) 0)
    (contractible_of_convex (convex_halfDisk (-2) 0) (by dsimp [P_ni]; norm_num : ((0 : ℝ), (-1 / 2 : ℝ)) ∈ P_ni)) hSubA1
  have h1o := isOpen_Wtop.union (isOpen_liftOpen (openHD (-2) 0) isOpen_Bbox); have h1b := BInv_union BInv_Wtop (BInv_liftB P_ni)
  have h2s := step_B h1o h1s subset_union_left h1b (isOpen_halfAnnulus (-1) 1) (contractible_halfAnnulus (Or.inr rfl) one_pos le_rfl) hSubA2
  have h2o := h1o.union (isOpen_liftOpen (isOpen_halfAnnulus (-1) 1) isOpen_Bbox); have h2b := BInv_union h1b (BInv_liftB (halfAnnulus (-1) 1))
  have h3s := step_B h2o h2s (subset_union_left.trans subset_union_left) h2b (isOpen_halfAnnulus 1 1) (contractible_halfAnnulus (Or.inl rfl) one_pos le_rfl) hSubA3
  have h3o := h2o.union (isOpen_liftOpen (isOpen_halfAnnulus 1 1) isOpen_Bbox); have h3b := BInv_union h2b (BInv_liftB (halfAnnulus 1 1))
  have h4s := step_B h3o h3s (fun _ h => Or.inl (Or.inl (Or.inl h))) h3b (Pshad_props false (Or.inl rfl)).1 (Pshad_props false (Or.inl rfl)).2.1.some (hSubShad false (Or.inl rfl))
  have h4o := h3o.union (isOpen_liftOpen (Pshad_props false (Or.inl rfl)).1 isOpen_Bbox); have h4b := BInv_union h3b (BInv_liftB (Pshad false 1))
  have h5s := step_B h4o h4s (fun _ h => Or.inl (Or.inl (Or.inl (Or.inl h)))) h4b (Pshad_props false (Or.inr rfl)).1 (Pshad_props false (Or.inr rfl)).2.1.some (hSubShad false (Or.inr rfl))
  have h5o := h4o.union (isOpen_liftOpen (Pshad_props false (Or.inr rfl)).1 isOpen_Bbox); have h5b := BInv_union h4b (BInv_liftB (Pshad false (-1)))
  have h6s := step_B h5o h5s (fun _ h => Or.inl (Or.inl (Or.inl (Or.inl (Or.inl h))))) h5b (Pshad_props true (Or.inl rfl)).1 (Pshad_props true (Or.inl rfl)).2.1.some (hSubShad true (Or.inl rfl))
  have h6o := h5o.union (isOpen_liftOpen (Pshad_props true (Or.inl rfl)).1 isOpen_Bbox); have h6b := BInv_union h5b (BInv_liftB (Pshad true 1))
  have h7s := step_B h6o h6s (fun _ h => Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl h)))))) h6b (Pshad_props true (Or.inr rfl)).1 (Pshad_props true (Or.inr rfl)).2.1.some (hSubShad true (Or.inr rfl))
  have h7o := h6o.union (isOpen_liftOpen (Pshad_props true (Or.inr rfl)).1 isOpen_Bbox); have h7b := BInv_union h6b (BInv_liftB (Pshad true (-1)))
  have hinB : ∀ p q, toModelFour0 (mk4 p q) ∈ WA → toModelFour0 (mk4 p q) ∉ Wtop → q ∈ Bbox := by
    intro p q h hn; rcases h with ((((((h0 | h1) | h2) | h3) | h4) | h5) | h6) | h7
    · exact (hn h0).elim
    · exact h1.2.2
    · exact h2.2.2
    · exact h3.2.2
    · exact h4.2.2
    · exact h5.2.2
    · exact h6.2.2
    · exact h7.2.2
  have hx3 : ∀ s, (s = 1 ∨ s = -1) → X3Mono WA s := fun s hs =>
    X3Mono_union (X3Mono_union (X3Mono_union (X3Mono_union (X3Mono_union (X3Mono_union (X3Mono_union (X3Mono_Wtop s) (X3Mono_liftB P_ni hs))
      (X3Mono_liftB (halfAnnulus (-1) 1) hs)) (X3Mono_liftB (halfAnnulus 1 1) hs)) (X3Mono_liftB (Pshad false 1) hs))
      (X3Mono_liftB (Pshad false (-1)) hs)) (X3Mono_liftB (Pshad true 1) hs)) (X3Mono_liftB (Pshad true (-1)) hs)
  exact ⟨h7o, h7s, fun _ h => Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl h)))))),
    X2Mono_of_BInv h7b (Or.inl rfl) hinB, X2Mono_of_BInv h7b (Or.inr rfl) hinB, hx3 1 (Or.inl rfl), hx3 (-1) (Or.inr rfl)⟩
private theorem WC_props : IsOpen WC ∧ SimplyConnectedSet WC ∧ Wtop ⊆ WC ∧ X3Mono WC 1 ∧ X3Mono WC (-1) := by
  obtain ⟨hAo, hAsc, hAt, hAx2p, hAx2m, hAx3p, hAx3m⟩ := WA_props
  have hCP_dp := contractible_of_convex (convex_halfDisk 0 2) (by dsimp [P_dp]; norm_num : ((0 : ℝ), (1 / 2 : ℝ)) ∈ P_dp)
  have hB1s := step_x2 (Or.inl rfl) hAo hAsc hAt hAx2p (openHD 0 2) (openQx2 (1 / 8) (3 / 8)) hCP_dp (convQx2 (1 / 8) (3 / 8))
    (fun q h => by linarith [h.1]) (by dsimp [Qx2]; norm_num : ((1 : ℝ) * (5 / 16), (0 : ℝ)) ∈ Qx2 (1 / 8) (3 / 8)) (fun q h => ⟨by norm_num, by norm_num, h.2.2⟩)
    (hSubB (fun q h => ⟨abs_lt.mpr ⟨by linarith [h.1], h.2.1⟩, h.2.2⟩) (fun q h => Or.inl (by rw [abs_of_pos (by linarith [h.1])]; exact h.1)))
  have hB1o := hAo.union (isOpen_liftOpen (openHD 0 2) (openQx2 (1 / 8) (3 / 8)))
  have hB2s := step_x2 (Or.inr rfl) hB1o hB1s (hAt.trans subset_union_left)
    (X2Mono_union hAx2m (X2Mono_Qx2_opp P_dp (lo := 1 / 8) (hi := 3 / 8) (fun q h => by linarith [h.1])))
    (openHD 0 2) (openQx2 (-3 / 8) (-1 / 8)) hCP_dp (convQx2 (-3 / 8) (-1 / 8))
    (fun q h => by linarith [h.2.1]) (by dsimp [Qx2]; norm_num : ((-1 : ℝ) * (5 / 16), (0 : ℝ)) ∈ Qx2 (-3 / 8) (-1 / 8)) (fun q h => ⟨by norm_num, by norm_num, h.2.2⟩)
    (hSubB (fun q h => ⟨abs_lt.mpr ⟨by linarith [h.1], by linarith [h.2.1]⟩, h.2.2⟩) (fun q h => Or.inl (by rw [abs_of_neg (by linarith [h.2.1])]; linarith [h.2.1])))
  have hB2o := hB1o.union (isOpen_liftOpen (openHD 0 2) (openQx2 (-3 / 8) (-1 / 8)))
  have hB2x3p := X3Mono_union (X3Mono_union hAx3p (X3Mono_Qx2 P_dp (lo := 1 / 8) (hi := 3 / 8) (Or.inl rfl))) (X3Mono_Qx2 P_dp (lo := -3 / 8) (hi := -1 / 8) (Or.inl rfl))
  have hB2x3m := X3Mono_union (X3Mono_union hAx3m (X3Mono_Qx2 P_dp (lo := 1 / 8) (hi := 3 / 8) (Or.inr rfl))) (X3Mono_Qx2 P_dp (lo := -3 / 8) (hi := -1 / 8) (Or.inr rfl))
  have hB3s := step_x3 (Or.inl rfl) hB2o hB2s (hAt.trans (subset_union_left.trans subset_union_left)) hB2x3p (openHD 0 2) (openQx3 (1 / 8) (3 / 8)) hCP_dp (convQx3 (1 / 8) (3 / 8))
    (fun q h => by linarith [h.2.1]) (by dsimp [Qx3]; norm_num : ((0 : ℝ), (1 : ℝ) * (5 / 16)) ∈ Qx3 (1 / 8) (3 / 8)) (fun q h => ⟨h.1, by norm_num, by norm_num⟩)
    (hSubB (fun q h => ⟨h.1, abs_lt.mpr ⟨by linarith [h.2.1], h.2.2⟩⟩) (fun q h => Or.inr (by rw [abs_of_pos (by linarith [h.2.1])]; exact h.2.1)))
  have hB3o := hB2o.union (isOpen_liftOpen (openHD 0 2) (openQx3 (1 / 8) (3 / 8)))
  have hBs := step_x3 (Or.inr rfl) hB3o hB3s (hAt.trans (subset_union_left.trans (subset_union_left.trans subset_union_left)))
    (X3Mono_union hB2x3m (X3Mono_Qx3_opp P_dp (lo := 1 / 8) (hi := 3 / 8) (fun q h => by linarith [h.2.1])))
    (openHD 0 2) (openQx3 (-3 / 8) (-1 / 8)) hCP_dp (convQx3 (-3 / 8) (-1 / 8))
    (fun q h => by linarith [h.2.2]) (by dsimp [Qx3]; norm_num : ((0 : ℝ), (-1 : ℝ) * (5 / 16)) ∈ Qx3 (-3 / 8) (-1 / 8)) (fun q h => ⟨h.1, by norm_num, by norm_num⟩)
    (hSubB (fun q h => ⟨h.1, abs_lt.mpr ⟨by linarith [h.2.1], by linarith [h.2.2]⟩⟩) (fun q h => Or.inr (by rw [abs_of_neg (by linarith [h.2.2])]; linarith [h.2.2])))
  have hBo := hB3o.union (isOpen_liftOpen (openHD 0 2) (openQx3 (-3 / 8) (-1 / 8)))
  have hBt : Wtop ⊆ WB := hAt.trans (fun _ h => Or.inl (Or.inl (Or.inl (Or.inl h))))
  have hBx2p : X2Mono WB 1 := X2Mono_union (X2Mono_union (X2Mono_union (X2Mono_union hAx2p
    (X2Mono_Qx2 P_dp (lo := 1 / 8) (hi := 3 / 8) (Or.inl rfl) (fun _ => ⟨by norm_num, by norm_num, rfl⟩) (fun h => by norm_num at h)))
    (X2Mono_Qx2_opp P_dp (lo := -3 / 8) (hi := -1 / 8) (fun q h => by linarith [h.2.1]))) (X2Mono_Qx3 P_dp (lo := 1 / 8) (hi := 3 / 8) (Or.inl rfl))) (X2Mono_Qx3 P_dp (lo := -3 / 8) (hi := -1 / 8) (Or.inl rfl))
  have hBx2m : X2Mono WB (-1) := X2Mono_union (X2Mono_union (X2Mono_union (X2Mono_union hAx2m
    (X2Mono_Qx2_opp P_dp (lo := 1 / 8) (hi := 3 / 8) (fun q h => by linarith [h.1])))
    (X2Mono_Qx2 P_dp (lo := -3 / 8) (hi := -1 / 8) (Or.inr rfl) (fun h => by norm_num at h) (fun _ => ⟨rfl, by norm_num, by norm_num⟩))) (X2Mono_Qx3 P_dp (lo := 1 / 8) (hi := 3 / 8) (Or.inr rfl))) (X2Mono_Qx3 P_dp (lo := -3 / 8) (hi := -1 / 8) (Or.inr rfl))
  have hBx3p : X3Mono WB 1 := X3Mono_union (X3Mono_union hB2x3p
    (X3Mono_Qx3 P_dp (lo := 1 / 8) (hi := 3 / 8) (Or.inl rfl) (fun _ => ⟨by norm_num, by norm_num, rfl⟩) (fun h => by norm_num at h))) (X3Mono_Qx3_opp P_dp (lo := -3 / 8) (hi := -1 / 8) (fun q h => by linarith [h.2.2]))
  have hBx3m : X3Mono WB (-1) := X3Mono_union (X3Mono_union hB2x3m (X3Mono_Qx3_opp P_dp (lo := 1 / 8) (hi := 3 / 8) (fun q h => by linarith [h.2.1])))
    (X3Mono_Qx3 P_dp (lo := -3 / 8) (hi := -1 / 8) (Or.inr rfl) (fun h => by norm_num at h) (fun _ => ⟨rfl, by norm_num, by norm_num⟩))
  have hCP_ap := contractible_halfAnnulus (Or.inl rfl) (by norm_num : (0 : ℝ) < 3 / 4) (by norm_num)
  have hCP_am := contractible_halfAnnulus (Or.inr rfl) (by norm_num : (0 : ℝ) < 3 / 4) (by norm_num)
  have hC1s := step_x2 (Or.inl rfl) hBo hBs hBt hBx2p (isOpen_halfAnnulus 1 (3 / 4)) (openQx2 0 (3 / 8)) hCP_ap (convQx2 0 (3 / 8))
    (fun q h => by linarith [h.1]) (by dsimp [Qx2]; norm_num : ((1 : ℝ) * (5 / 16), (0 : ℝ)) ∈ Qx2 0 (3 / 8)) (fun q h => ⟨by norm_num, by norm_num, h.2.2⟩)
    (hSubC (lo := 0) (hi := 3 / 8) (Or.inl rfl) (fun q h => ⟨abs_lt.mpr ⟨by linarith [h.1], h.2.1⟩, by linarith [h.1]⟩))
  have hC1o := hBo.union (isOpen_liftOpen (isOpen_halfAnnulus 1 (3 / 4)) (openQx2 0 (3 / 8)))
  have hC2s := step_x2 (Or.inr rfl) hC1o hC1s (hBt.trans subset_union_left)
    (X2Mono_union hBx2m (X2Mono_Qx2_opp (halfAnnulus 1 (3 / 4)) (lo := 0) (hi := 3 / 8) (fun q h => by linarith [h.1])))
    (isOpen_halfAnnulus 1 (3 / 4)) (openQx2 (-3 / 8) 0) hCP_ap (convQx2 (-3 / 8) 0)
    (fun q h => by linarith [h.2.1]) (by dsimp [Qx2]; norm_num : ((-1 : ℝ) * (5 / 16), (0 : ℝ)) ∈ Qx2 (-3 / 8) 0) (fun q h => ⟨by norm_num, by norm_num, h.2.2⟩)
    (hSubC (lo := -3 / 8) (hi := 0) (Or.inl rfl) (fun q h => ⟨abs_lt.mpr ⟨by linarith [h.1], by linarith [h.2.1]⟩, by linarith [h.2.1]⟩))
  have hC2o := hC1o.union (isOpen_liftOpen (isOpen_halfAnnulus 1 (3 / 4)) (openQx2 (-3 / 8) 0))
  have hC3s := step_x2 (Or.inl rfl) hC2o hC2s (hBt.trans (subset_union_left.trans subset_union_left))
    (X2Mono_union (X2Mono_union hBx2p (X2Mono_Qx2 (halfAnnulus 1 (3 / 4)) (lo := 0) (hi := 3 / 8) (Or.inl rfl) (fun _ => ⟨le_rfl, by norm_num, rfl⟩) (fun h => by norm_num at h)))
      (X2Mono_Qx2_opp (halfAnnulus 1 (3 / 4)) (lo := -3 / 8) (hi := 0) (fun q h => by linarith [h.2.1])))
    (isOpen_halfAnnulus (-1) (3 / 4)) (openQx2 0 (3 / 8)) hCP_am (convQx2 0 (3 / 8))
    (fun q h => by linarith [h.1]) (by dsimp [Qx2]; norm_num : ((1 : ℝ) * (5 / 16), (0 : ℝ)) ∈ Qx2 0 (3 / 8)) (fun q h => ⟨by norm_num, by norm_num, h.2.2⟩)
    (hSubC (lo := 0) (hi := 3 / 8) (Or.inr rfl) (fun q h => ⟨abs_lt.mpr ⟨by linarith [h.1], h.2.1⟩, by linarith [h.1]⟩))
  have hC3o := hC2o.union (isOpen_liftOpen (isOpen_halfAnnulus (-1) (3 / 4)) (openQx2 0 (3 / 8)))
  have hCs := step_x2 (Or.inr rfl) hC3o hC3s (hBt.trans (subset_union_left.trans (subset_union_left.trans subset_union_left)))
    (X2Mono_union (X2Mono_union (X2Mono_union hBx2m (X2Mono_Qx2_opp (halfAnnulus 1 (3 / 4)) (lo := 0) (hi := 3 / 8) (fun q h => by linarith [h.1])))
      (X2Mono_Qx2 (halfAnnulus 1 (3 / 4)) (lo := -3 / 8) (hi := 0) (Or.inr rfl) (fun h => by norm_num at h) (fun _ => ⟨rfl, by norm_num, le_rfl⟩)))
      (X2Mono_Qx2_opp (halfAnnulus (-1) (3 / 4)) (lo := 0) (hi := 3 / 8) (fun q h => by linarith [h.1])))
    (isOpen_halfAnnulus (-1) (3 / 4)) (openQx2 (-3 / 8) 0) hCP_am (convQx2 (-3 / 8) 0)
    (fun q h => by linarith [h.2.1]) (by dsimp [Qx2]; norm_num : ((-1 : ℝ) * (5 / 16), (0 : ℝ)) ∈ Qx2 (-3 / 8) 0) (fun q h => ⟨by norm_num, by norm_num, h.2.2⟩)
    (hSubC (lo := -3 / 8) (hi := 0) (Or.inr rfl) (fun q h => ⟨abs_lt.mpr ⟨by linarith [h.1], by linarith [h.2.1]⟩, by linarith [h.2.1]⟩))
  exact ⟨hC3o.union (isOpen_liftOpen (isOpen_halfAnnulus (-1) (3 / 4)) (openQx2 (-3 / 8) 0)), hCs, hBt.trans (fun _ h => Or.inl (Or.inl (Or.inl (Or.inl h)))),
    X3Mono_union (X3Mono_union (X3Mono_union (X3Mono_union hBx3p (X3Mono_Qx2 (halfAnnulus 1 (3 / 4)) (lo := 0) (hi := 3 / 8) (Or.inl rfl))) (X3Mono_Qx2 (halfAnnulus 1 (3 / 4)) (lo := -3 / 8) (hi := 0) (Or.inl rfl)))
      (X3Mono_Qx2 (halfAnnulus (-1) (3 / 4)) (lo := 0) (hi := 3 / 8) (Or.inl rfl))) (X3Mono_Qx2 (halfAnnulus (-1) (3 / 4)) (lo := -3 / 8) (hi := 0) (Or.inl rfl)),
    X3Mono_union (X3Mono_union (X3Mono_union (X3Mono_union hBx3m (X3Mono_Qx2 (halfAnnulus 1 (3 / 4)) (lo := 0) (hi := 3 / 8) (Or.inr rfl))) (X3Mono_Qx2 (halfAnnulus 1 (3 / 4)) (lo := -3 / 8) (hi := 0) (Or.inr rfl)))
      (X3Mono_Qx2 (halfAnnulus (-1) (3 / 4)) (lo := 0) (hi := 3 / 8) (Or.inr rfl))) (X3Mono_Qx2 (halfAnnulus (-1) (3 / 4)) (lo := -3 / 8) (hi := 0) (Or.inr rfl))⟩
theorem Wfinal_simplyConnected : SimplyConnectedSet Wfinal := by
  obtain ⟨hCo, hCsc, hCt, hCx3p, hCx3m⟩ := WC_props
  have addD3p (W : Set ModelFour) (hWo : IsOpen W) (hWsc : SimplyConnectedSet W) (hWt : Wtop ⊆ W)
      (hM3p : X3Mono W 1) (hM3m : X3Mono W (-1)) (P : Set (ℝ × ℝ)) (hPo : IsOpen P) (CP : ContractibleSet P)
      (hP2 : ∀ p ∈ P, |p.1| < 2 ∧ |p.2| < 2 ∧ p.2 < 1 / 4) (hA : ∀ p ∈ P, p.1 ^ 2 + p.2 ^ 2 ≠ 1) :
      IsOpen (W ∪ liftOpen P (Qx3 0 (3 / 8)) ∪ liftOpen P (Qx3 (-3 / 8) 0)) ∧ SimplyConnectedSet (W ∪ liftOpen P (Qx3 0 (3 / 8)) ∪ liftOpen P (Qx3 (-3 / 8) 0)) ∧
      Wtop ⊆ W ∪ liftOpen P (Qx3 0 (3 / 8)) ∪ liftOpen P (Qx3 (-3 / 8) 0) ∧
      X3Mono (W ∪ liftOpen P (Qx3 0 (3 / 8)) ∪ liftOpen P (Qx3 (-3 / 8) 0)) 1 ∧ X3Mono (W ∪ liftOpen P (Qx3 0 (3 / 8)) ∪ liftOpen P (Qx3 (-3 / 8) 0)) (-1) := by
    have hsp := liftOpen_sub_Kcompl (P := P) (Q := Qx3 0 (3 / 8)) (fun p h => ⟨(hP2 p h).1, (hP2 p h).2.1⟩) (fun q h => ⟨h.1, abs_lt.mpr ⟨by linarith [h.2.1], h.2.2⟩⟩)
      (fun _ _ q h hd => by linarith [h.2.1, hd.2]) (fun p hp _ _ ha => hA p hp ha.1) (fun p hp _ _ ht => by linarith [(hP2 p hp).2.2, (mu_half_pair ht.1).1])
    have hsm := liftOpen_sub_Kcompl (P := P) (Q := Qx3 (-3 / 8) 0) (fun p h => ⟨(hP2 p h).1, (hP2 p h).2.1⟩) (fun q h => ⟨h.1, abs_lt.mpr ⟨by linarith [h.2.1], by linarith [h.2.2]⟩⟩)
      (fun _ _ q h hd => by linarith [h.2.2, hd.2]) (fun p hp _ _ ha => hA p hp ha.1) (fun p hp _ _ ht => by linarith [(hP2 p hp).2.2, (mu_half_pair ht.1).1])
    have h1 := step_x3 (Or.inl rfl) hWo hWsc hWt hM3p hPo (openQx3 0 (3 / 8)) CP (convQx3 0 (3 / 8))
      (fun q h => by linarith [h.2.1]) (by dsimp [Qx3]; norm_num : ((0 : ℝ), (1 : ℝ) * (5 / 16)) ∈ Qx3 0 (3 / 8)) (fun q h => ⟨h.1, by norm_num, by norm_num⟩) hsp
    have h1o := hWo.union (isOpen_liftOpen hPo (openQx3 0 (3 / 8)))
    have h2 := step_x3 (Or.inr rfl) h1o h1 (hWt.trans subset_union_left)
      (X3Mono_union hM3m (X3Mono_Qx3_opp P (lo := 0) (hi := 3 / 8) (fun q h => by linarith [h.2.1]))) hPo (openQx3 (-3 / 8) 0) CP (convQx3 (-3 / 8) 0)
      (fun q h => by linarith [h.2.2]) (by dsimp [Qx3]; norm_num : ((0 : ℝ), (-1 : ℝ) * (5 / 16)) ∈ Qx3 (-3 / 8) 0) (fun q h => ⟨h.1, by norm_num, by norm_num⟩) hsm
    exact ⟨h1o.union (isOpen_liftOpen hPo (openQx3 (-3 / 8) 0)), h2, hWt.trans (subset_union_left.trans subset_union_left),
      X3Mono_union (X3Mono_union hM3p (X3Mono_Qx3 P (lo := 0) (hi := 3 / 8) (Or.inl rfl) (fun _ => ⟨le_rfl, by norm_num, rfl⟩) (fun h => by norm_num at h))) (X3Mono_Qx3_opp P (lo := -3 / 8) (hi := 0) (fun q h => by linarith [h.2.2])),
      X3Mono_union (X3Mono_union hM3m (X3Mono_Qx3_opp P (lo := 0) (hi := 3 / 8) (fun q h => by linarith [h.2.1]))) (X3Mono_Qx3 P (lo := -3 / 8) (hi := 0) (Or.inr rfl) (fun h => by norm_num at h) (fun _ => ⟨rfl, by norm_num, le_rfl⟩))⟩
  obtain ⟨hD1o, hD1sc, hD1t, hD1p, hD1m⟩ := addD3p WC hCo hCsc hCt hCx3p hCx3m P_ci (openHD (-2) (1 / 4))
    (contractible_of_convex (convex_halfDisk (-2) (1 / 4)) (by dsimp [P_ci]; norm_num : ((0 : ℝ), (0 : ℝ)) ∈ P_ci)) (fun _ h => ⟨h.1, h.2.1, h.2.2.2.1⟩) (fun _ h => ne_of_lt h.2.2.2.2)
  obtain ⟨hD2o, hD2sc, hD2t, hD2p, hD2m⟩ := addD3p _ hD1o hD1sc hD1t hD1p hD1m P_cr (openRect 1 2 (-2) (1 / 4))
    (contractible_of_convex (convex_Ioo_prod (a1 := 1) (b1 := 2) (a2 := -2) (b2 := 1 / 4)) (by dsimp [P_cr]; norm_num : ((3 / 2 : ℝ), (0 : ℝ)) ∈ P_cr))
    (fun _ h => ⟨abs_lt.mpr ⟨by linarith [h.1], h.2.1⟩, abs_lt.mpr ⟨h.2.2.1, by linarith [h.2.2.2]⟩, h.2.2.2⟩) (fun _ h => ne_of_gt (by nlinarith [h.1]))
  obtain ⟨hD3o, hD3sc, hD3t, hD3p, hD3m⟩ := addD3p _ hD2o hD2sc hD2t hD2p hD2m P_cl (openRect (-2) (-1) (-2) (1 / 4))
    (contractible_of_convex (convex_Ioo_prod (a1 := -2) (b1 := -1) (a2 := -2) (b2 := 1 / 4)) (by dsimp [P_cl]; norm_num : ((-3 / 2 : ℝ), (0 : ℝ)) ∈ P_cl))
    (fun _ h => ⟨abs_lt.mpr ⟨by linarith [h.1], by linarith [h.2.1]⟩, abs_lt.mpr ⟨h.2.2.1, by linarith [h.2.2.2]⟩, h.2.2.2⟩) (fun _ h => ne_of_gt (by nlinarith [h.2.1]))
  have hCP_ca := contractible_of_convex (convex_Ioo_prod (a1 := -2) (b1 := 2) (a2 := -2) (b2 := 1 / 4)) (by dsimp [P_ca]; norm_num : ((0 : ℝ), (0 : ℝ)) ∈ P_ca)
  have hQ1 := step_x3 (Or.inl rfl) hD3o hD3sc hD3t hD3p (openRect (-2) 2 (-2) (1 / 4)) (openQq 1 1) hCP_ca
    (convQq (Or.inl rfl) (Or.inl rfl)) (fun _ h => h.2.2.1) (by dsimp [Qquad]; norm_num : ((5 / 16 : ℝ), (1 : ℝ) * (5 / 16)) ∈ Qquad 1 1) (fun q h => ⟨h.1, h.2.1, by norm_num, by norm_num⟩) (hSubQ (Or.inl rfl) (Or.inl rfl))
  have hQ1o := hD3o.union (isOpen_liftOpen (openRect (-2) 2 (-2) (1 / 4)) (openQq 1 1))
  have hQ2 := step_x3 (Or.inl rfl) hQ1o hQ1 (hD3t.trans subset_union_left) (X3Mono_union hD3p (X3Mono_Qquad P_ca (s2 := 1) (s3 := 1) (Or.inl rfl) (Or.inl rfl)))
    (openRect (-2) 2 (-2) (1 / 4)) (openQq (-1) 1) hCP_ca (convQq (Or.inr rfl) (Or.inl rfl)) (fun _ h => h.2.2.1)
    (by dsimp [Qquad]; norm_num : ((-5 / 16 : ℝ), (1 : ℝ) * (5 / 16)) ∈ Qquad (-1) 1) (fun q h => ⟨h.1, h.2.1, by norm_num, by norm_num⟩) (hSubQ (Or.inr rfl) (Or.inl rfl))
  have hQ2o := hQ1o.union (isOpen_liftOpen (openRect (-2) 2 (-2) (1 / 4)) (openQq (-1) 1))
  have hQ3 := step_x3 (Or.inr rfl) hQ2o hQ2 (hD3t.trans (subset_union_left.trans subset_union_left))
    (X3Mono_union (X3Mono_union hD3m (X3Mono_Qquad P_ca (s2 := 1) (s3 := 1) (Or.inr rfl) (Or.inl rfl))) (X3Mono_Qquad P_ca (s2 := -1) (s3 := 1) (Or.inr rfl) (Or.inl rfl)))
    (openRect (-2) 2 (-2) (1 / 4)) (openQq 1 (-1)) hCP_ca (convQq (Or.inl rfl) (Or.inr rfl)) (fun _ h => h.2.2.1)
    (by dsimp [Qquad]; norm_num : ((5 / 16 : ℝ), (-1 : ℝ) * (5 / 16)) ∈ Qquad 1 (-1)) (fun q h => ⟨h.1, h.2.1, by norm_num, by norm_num⟩) (hSubQ (Or.inl rfl) (Or.inr rfl))
  have hQ3o := hQ2o.union (isOpen_liftOpen (openRect (-2) 2 (-2) (1 / 4)) (openQq 1 (-1)))
  exact step_x3 (Or.inr rfl) hQ3o hQ3 (hD3t.trans (subset_union_left.trans (subset_union_left.trans subset_union_left)))
    (X3Mono_union (X3Mono_union (X3Mono_union hD3m (X3Mono_Qquad P_ca (s2 := 1) (s3 := 1) (Or.inr rfl) (Or.inl rfl)))
      (X3Mono_Qquad P_ca (s2 := -1) (s3 := 1) (Or.inr rfl) (Or.inl rfl))) (X3Mono_Qquad P_ca (s2 := 1) (s3 := -1) (Or.inr rfl) (Or.inr rfl)))
    (openRect (-2) 2 (-2) (1 / 4)) (openQq (-1) (-1)) hCP_ca (convQq (Or.inr rfl) (Or.inr rfl)) (fun _ h => h.2.2.1)
    (by dsimp [Qquad]; norm_num : ((-5 / 16 : ℝ), (-1 : ℝ) * (5 / 16)) ∈ Qquad (-1) (-1)) (fun q h => ⟨h.1, h.2.1, by norm_num, by norm_num⟩) (hSubQ (Or.inr rfl) (Or.inr rfl))
end Poincare4D.H3Y.Model
