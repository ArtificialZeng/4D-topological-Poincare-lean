import Pair4Faces
noncomputable section
set_option autoImplicit false
open Set Function Topology TopologicalSpace
namespace Poincare4D.TriadContractR4.OnePair4
open DifferentialGeometry.Topology CompactTriadInterface TriadContractR3

def tailVector (s : Sphere2) : V2 := WithLp.toLp 2 ![s.val 1,s.val 2]

theorem sphere_tail_sq (s : Sphere2) : (s.val 0)^2 + ‖tailVector s‖^2 = 1 := by
  have hn : ‖s.val‖ = 1 := by simpa only [Metric.mem_sphere,dist_zero_right] using s.property
  have hs := EuclideanSpace.real_norm_sq_eq s.val
  rw [hn] at hs
  rw [EuclideanSpace.real_norm_sq_eq]
  simp [tailVector,Fin.sum_univ_succ] at *
  nlinarith

theorem tailVector_le (s : Sphere2) : ‖tailVector s‖ ≤ 1 := by
  have hs := sphere_tail_sq s
  nlinarith [norm_nonneg (tailVector s)]

def tailDisk (s : Sphere2) : Disk 2 := ⟨tailVector s,by
  simpa only [Metric.mem_closedBall,dist_zero_right] using tailVector_le s⟩

theorem tailDisk_continuous : Continuous tailDisk := by
  apply Continuous.subtype_mk
  apply (EuclideanSpace.equiv (Fin 2) ℝ).symm.continuous.comp
  apply continuous_pi_iff.mpr
  intro i; fin_cases i <;> dsimp [tailVector] <;> fun_prop

def R : ℝ := Real.sqrt (3/4 : ℝ)
theorem R_pos : 0 < R := Real.sqrt_pos.mpr (by norm_num)
theorem R_sq : R^2 = (3/4 : ℝ) := Real.sq_sqrt (by norm_num)

def oldScale (s : Sphere2) : ℝ := Real.sqrt (1 - (3/4 : ℝ)*‖tailVector s‖^2)

theorem oldScale_sq (s : Sphere2) : oldScale s ^ 2 = 1 - (3/4 : ℝ)*‖tailVector s‖^2 := by
  apply Real.sq_sqrt
  have hn := tailVector_le s
  nlinarith [norm_nonneg (tailVector s)]

theorem oldScale_ge (s : Sphere2) : (1/2 : ℝ) ≤ oldScale s := by
  have hs := oldScale_sq s
  have hn := tailVector_le s
  have hz : 0 ≤ oldScale s := Real.sqrt_nonneg _
  nlinarith [norm_nonneg (tailVector s)]

def southVector (q : Sphere2 × Disk 2) : V5 :=
  join23 (R • (tailDisk q.1).val) (oldScale q.1 • (cap q.2).val)

theorem southVector_norm (q : Sphere2 × Disk 2) : ‖southVector q‖ = 1 := by
  have hc : ‖(cap q.2).val‖ = 1 := capVector_norm q.2
  have hs := oldScale_sq q.1
  have hz : 0 ≤ oldScale q.1 := le_trans (by norm_num) (oldScale_ge q.1)
  have h : ‖southVector q‖^2 = 1 := by
    rw [southVector,join23_norm_sq]
    simp only [norm_smul,Real.norm_eq_abs,abs_of_pos R_pos,abs_of_nonneg hz,hc,mul_one]
    change (R * ‖tailVector q.1‖)^2 + oldScale q.1 ^ 2 = 1
    nlinarith [R_sq]
  nlinarith [norm_nonneg (southVector q)]

def southPoint (q : Sphere2 × Disk 2) : A :=
  (⟨southVector q,by simpa only [Sphere4,Metric.mem_sphere,dist_zero_right] using southVector_norm q⟩,1)

theorem oldScale_continuous : Continuous oldScale := by
  unfold oldScale
  have ht : Continuous (fun s : Sphere2 => (tailDisk s).val) :=
    continuous_subtype_val.comp tailDisk_continuous
  fun_prop

theorem southPoint_continuous : Continuous southPoint := by
  apply Continuous.prodMk _ continuous_const
  apply Continuous.subtype_mk
  change Continuous ((fun q : V2 × V3 => join23 q.1 q.2) ∘
    fun q : Sphere2 × Disk 2 => (R • (tailDisk q.1).val,oldScale q.1 • (cap q.2).val))
  have ht : Continuous (fun q : Sphere2 × Disk 2 => (tailDisk q.1).val) :=
    continuous_subtype_val.comp (tailDisk_continuous.comp continuous_fst)
  have hc : Continuous (fun q : Sphere2 × Disk 2 => (cap q.2).val) :=
    continuous_subtype_val.comp (cap_continuous.comp continuous_snd)
  have hl : Continuous (fun q : Sphere2 × Disk 2 => R • (tailDisk q.1).val) :=
    (show Continuous (fun _ : Sphere2 × Disk 2 => R) from continuous_const).smul ht
  have hr : Continuous (fun q : Sphere2 × Disk 2 => oldScale q.1 • (cap q.2).val) :=
    (oldScale_continuous.comp continuous_fst).smul hc
  exact join23_continuous.comp (hl.prodMk hr)

def northTube (q : Sphere2 × Disk 2) : B := cellTwo (0,(tailDisk q.1,sphereDisk (cap q.2)))
def southTube (q : Sphere2 × Disk 2) : B := oldTwo (southPoint q)

theorem northTube_continuous : Continuous northTube := by
  apply cellTwo.continuous.comp
  apply Continuous.prodMk continuous_const
  apply Continuous.prodMk (tailDisk_continuous.comp continuous_fst)
  exact (continuous_subtype_val.comp (cap_continuous.comp continuous_snd)).subtype_mk _

theorem southTube_continuous : Continuous southTube := oldTwo.continuous.comp southPoint_continuous

theorem tube_seam (q : Sphere2 × Disk 2) (h : q.1.val 0 = 0) : northTube q = southTube q := by
  have ht : ‖tailVector q.1‖ = 1 := by
    have hs := sphere_tail_sq q.1
    rw [h] at hs
    nlinarith [norm_nonneg (tailVector q.1)]
  let f : Fin 1 × Foot 2 := (0,⟨(tailDisk q.1,sphereDisk (cap q.2)),ht⟩)
  have ha : alphaTwo f = southPoint q := by
    apply Prod.ext
    · apply Subtype.ext
      change join23 (scale2 (sphereDisk (cap q.2)) • (tailDisk q.1).val)
        ((1/2 : ℝ) • (cap q.2).val) = southVector q
      have hc : ‖(sphereDisk (cap q.2)).val‖ = 1 := capVector_norm q.2
      have hscale : scale2 (sphereDisk (cap q.2)) = R := by
        dsimp [scale2,R]; rw [hc]; norm_num
      have hsouth : oldScale q.1 = (1/2 : ℝ) := by
        have hs := oldScale_sq q.1
        have hp := oldScale_ge q.1
        rw [ht] at hs
        nlinarith
      rw [hscale]
      simp only [southVector,hsouth]
    · rfl
  exact (two_seam f).trans (congrArg oldTwo ha)

def threeTubeFun (q : Sphere2 × Disk 2) : B :=
  if 0 ≤ q.1.val 0 then northTube q else southTube q

theorem threeTubeFun_continuous : Continuous threeTubeFun := by
  apply northTube_continuous.if_le southTube_continuous continuous_const (by fun_prop)
  intro q h
  exact tube_seam q h.symm

theorem northTube_upper (q : Sphere2 × Disk 2) : northTube q ∈ middleUpper := by
  apply Or.inr
  refine ⟨(0,(tailDisk q.1,sphereDisk (cap q.2))),?_,rfl⟩
  exact capVector_norm q.2

theorem southPoint_retained (q : Sphere2 × Disk 2) : southPoint q ∈ retainedTwo := by
  rw [retainedTwo_eq]
  refine ⟨rfl,?_⟩
  change (1/2 : ℝ) ≤ ‖right23 (southVector q)‖
  rw [southVector,right23_join,norm_smul]
  have hc : ‖(cap q.2).val‖ = 1 := capVector_norm q.2
  rw [Real.norm_eq_abs,abs_of_nonneg (le_trans (by norm_num) (oldScale_ge q.1)),hc,mul_one]
  exact oldScale_ge q.1

theorem threeTubeFun_upper (q : Sphere2 × Disk 2) : threeTubeFun q ∈ middleUpper := by
  unfold threeTubeFun
  split
  · exact northTube_upper q
  · exact Or.inl ⟨southPoint q,southPoint_retained q,rfl⟩

def threeTube : C(Sphere2 × Disk 2,middleFaces.upper) :=
  ⟨fun q => ⟨threeTubeFun q,threeTubeFun_upper q⟩,threeTubeFun_continuous.subtype_mk _⟩

theorem sphere_eq_tail_nonneg {s t : Sphere2} (hs : 0 ≤ s.val 0) (ht : 0 ≤ t.val 0)
    (h : tailVector s = tailVector t) : s = t := by
  have hsq : (s.val 0)^2 = (t.val 0)^2 := by
    have h1 := sphere_tail_sq s
    have h2 := sphere_tail_sq t
    rw [h] at h1
    linarith
  have hzero : s.val 0 = t.val 0 := (sq_eq_sq₀ hs ht).mp hsq
  apply Subtype.ext
  ext i
  fin_cases i
  · exact hzero
  · exact congrArg (fun v : V2 => v 0) h
  · exact congrArg (fun v : V2 => v 1) h

theorem sphere_eq_tail_nonpos {s t : Sphere2} (hs : s.val 0 ≤ 0) (ht : t.val 0 ≤ 0)
    (h : tailVector s = tailVector t) : s = t := by
  have hsq : (-s.val 0)^2 = (-t.val 0)^2 := by
    have h1 := sphere_tail_sq s
    have h2 := sphere_tail_sq t
    rw [h] at h1
    nlinarith
  have hzero : s.val 0 = t.val 0 := by
    have he := (sq_eq_sq₀ (neg_nonneg.mpr hs) (neg_nonneg.mpr ht)).mp hsq
    linarith
  apply Subtype.ext
  ext i
  fin_cases i
  · exact hzero
  · exact congrArg (fun v : V2 => v 0) h
  · exact congrArg (fun v : V2 => v 1) h

theorem northTube_injective_on {q r : Sphere2 × Disk 2}
    (hq : 0 ≤ q.1.val 0) (hr : 0 ≤ r.1.val 0) (h : northTube q = northTube r) : q = r := by
  have hc := cellTwo_injective h
  have ht := congrArg (fun c : Fin 1 × Handle 2 => c.2.1.val) hc
  have hb := congrArg (fun c : Fin 1 × Handle 2 => c.2.2.val) hc
  exact Prod.ext (sphere_eq_tail_nonneg hq hr ht) (cap_injective (Subtype.ext hb))

theorem southTube_tail {q r : Sphere2 × Disk 2} (h : southTube q = southTube r) :
    tailVector q.1 = tailVector r.1 := by
  have hv := congrArg (fun a : A => a.1.val) (oldTwo_injective h)
  have ht := (join23_injective hv).1
  ext i
  have hi := congrArg (fun v : V2 => v i) ht
  change R * tailVector q.1 i = R * tailVector r.1 i at hi
  exact mul_left_cancel₀ (ne_of_gt R_pos) hi

theorem southTube_cap {q r : Sphere2 × Disk 2} (h : southTube q = southTube r) : cap q.2 = cap r.2 := by
  have hv := congrArg (fun a : A => a.1.val) (oldTwo_injective h)
  have ht := (join23_injective hv).2
  have he : oldScale q.1 = oldScale r.1 := by unfold oldScale; rw [southTube_tail h]
  apply Subtype.ext
  ext i
  have hi := congrArg (fun v : V3 => v i) ht
  change oldScale q.1 * (cap q.2).val i = oldScale r.1 * (cap r.2).val i at hi
  rw [← he] at hi
  exact mul_left_cancel₀ (by have hp := oldScale_ge q.1; linarith) hi

theorem southTube_injective_on {q r : Sphere2 × Disk 2}
    (hq : q.1.val 0 ≤ 0) (hr : r.1.val 0 ≤ 0) (h : southTube q = southTube r) : q = r :=
  Prod.ext (sphere_eq_tail_nonpos hq hr (southTube_tail h)) (cap_injective (southTube_cap h))

theorem north_south_injective {q r : Sphere2 × Disk 2} (h : northTube q = southTube r) : q = r := by
  obtain ⟨f,hf,ha⟩ := (adjunction_cell_eq_lower_iff footTwoInclusion alphaTwo
    alphaTwo_injective (0,(tailDisk q.1,sphereDisk (cap q.2))) (southPoint r)).mp h
  have hnorm : ‖tailVector q.1‖ = 1 := by
    have he := congrArg (fun c : Fin 1 × Handle 2 => c.2.1.val) hf
    have hp : ‖f.2.val.1.val‖ = 1 := f.2.property
    change f.2.val.1.val = tailVector q.1 at he
    rw [← he]; exact hp
  let f0 : Fin 1 × Foot 2 := (0,⟨(tailDisk q.1,sphereDisk (cap q.2)),hnorm⟩)
  have hf0 : f = f0 := footTwoInclusion_embedding.injective hf
  rw [hf0] at ha
  have hv := congrArg (fun a : A => a.1.val) ha
  have hc : ‖(sphereDisk (cap q.2)).val‖ = 1 := capVector_norm q.2
  have hscale : scale2 (sphereDisk (cap q.2)) = R := by dsimp [scale2,R]; rw [hc]; norm_num
  change join23 (scale2 (sphereDisk (cap q.2)) • tailVector q.1) ((1/2 : ℝ) • (cap q.2).val) =
    join23 (R • tailVector r.1) (oldScale r.1 • (cap r.2).val) at hv
  rw [hscale] at hv
  obtain ⟨hu,hv⟩ := join23_injective hv
  have htail : tailVector q.1 = tailVector r.1 := by
    ext i
    have hi := congrArg (fun v : V2 => v i) hu
    change R * tailVector q.1 i = R * tailVector r.1 i at hi
    exact mul_left_cancel₀ (ne_of_gt R_pos) hi
  have hrnorm : ‖tailVector r.1‖ = 1 := by rw [← htail]; exact hnorm
  have hqzero : q.1.val 0 = 0 := by have hs := sphere_tail_sq q.1; rw [hnorm] at hs; nlinarith
  have hrzero : r.1.val 0 = 0 := by have hs := sphere_tail_sq r.1; rw [hrnorm] at hs; nlinarith
  have hrs : oldScale r.1 = (1/2 : ℝ) := by
    have hs := oldScale_sq r.1
    have hp := oldScale_ge r.1
    rw [hrnorm] at hs
    nlinarith
  have hcap : cap q.2 = cap r.2 := by
    apply Subtype.ext
    ext i
    have hi := congrArg (fun v : V3 => v i) hv
    change (1/2 : ℝ) * (cap q.2).val i = oldScale r.1 * (cap r.2).val i at hi
    rw [hrs] at hi
    linarith
  exact Prod.ext (sphere_eq_tail_nonneg (by rw [hqzero]) (by rw [hrzero]) htail) (cap_injective hcap)

theorem threeTubeFun_injective : Injective threeTubeFun := by
  intro q r h
  by_cases hq : 0 ≤ q.1.val 0 <;> by_cases hr : 0 ≤ r.1.val 0
  · simp only [threeTubeFun,if_pos hq,if_pos hr] at h
    exact northTube_injective_on hq hr h
  · simp only [threeTubeFun,if_pos hq,if_neg hr] at h
    exact north_south_injective h
  · simp only [threeTubeFun,if_neg hq,if_pos hr] at h
    exact (north_south_injective h.symm).symm
  · simp only [threeTubeFun,if_neg hq,if_neg hr] at h
    exact southTube_injective_on (le_of_lt (lt_of_not_ge hq)) (le_of_lt (lt_of_not_ge hr)) h

theorem threeTube_embedding : IsClosedEmbedding threeTube :=
  threeTube.continuous.isClosedEmbedding (fun q r h => threeTubeFun_injective (congrArg Subtype.val h))

def foot3Sphere (q : Foot 3) : Sphere2 := ⟨q.val.1.val,by
  have hq : ‖q.val.1.val‖ = 1 := q.property
  simpa only [Metric.mem_sphere,dist_zero_right] using hq⟩

theorem foot3Sphere_continuous : Continuous foot3Sphere :=
  (continuous_subtype_val.comp (continuous_fst.comp continuous_subtype_val)).subtype_mk _

/-- Literal 3-foot attachment; its image is in the same raw middle face. -/
def alphaThree : C(Fin 1 × Foot 3,B) :=
  ⟨fun q => threeTubeFun (foot3Sphere q.2,q.2.val.2),
    threeTubeFun_continuous.comp
      ((foot3Sphere_continuous.comp continuous_snd).prodMk
        (continuous_snd.comp (continuous_subtype_val.comp continuous_snd)))⟩

theorem alphaThree_injective : Injective alphaThree := by
  intro q r h
  have he := threeTubeFun_injective h
  have hfirst : q.2.val.1 = r.2.val.1 :=
    Subtype.ext (congrArg (fun p : Sphere2 × Disk 2 => p.1.val) he)
  have hsecond : q.2.val.2 = r.2.val.2 := congrArg (fun p : Sphere2 × Disk 2 => p.2) he
  exact Prod.ext (Subsingleton.elim _ _) (Subtype.ext (Prod.ext hfirst hsecond))

theorem alphaThree_embedding : IsClosedEmbedding alphaThree :=
  alphaThree.continuous.isClosedEmbedding alphaThree_injective

theorem alphaThree_upper (q : Fin 1 × Foot 3) : alphaThree q ∈ middleFaces.upper :=
  threeTubeFun_upper _

def footThreeInclusion (q : Fin 1 × Foot 3) : Fin 1 × Handle 3 := (q.1,q.2.val)

theorem footThreeInclusion_embedding : IsClosedEmbedding footThreeInclusion := by
  apply Continuous.isClosedEmbedding
  · exact continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd)
  · intro q r h
    refine Prod.ext (Subsingleton.elim _ _) ?_
    exact Subtype.ext (congrArg Prod.snd h)

/-- Literal second adjunction. No smooth structure is asserted here. -/
abbrev X := AdjunctionSpace footThreeInclusion alphaThree

instance : CompactSpace X := inferInstance
instance : T2Space X := quotient_hausdorff footThreeInclusion alphaThree
  footThreeInclusion_embedding alphaThree_embedding

def oldThree : C(B,X) :=
  ⟨adjunctionLower alphaThree,continuous_adjunctionLower footThreeInclusion alphaThree⟩
def cellThree : C(Fin 1 × Handle 3,X) :=
  ⟨adjunctionCell footThreeInclusion alphaThree,continuous_adjunctionCell footThreeInclusion alphaThree⟩

theorem oldThree_embedding : IsClosedEmbedding oldThree :=
  oldThree.continuous.isClosedEmbedding
    (lower_injective footThreeInclusion alphaThree footThreeInclusion_embedding.injective)

theorem cellThree_embedding : IsClosedEmbedding cellThree :=
  cellThree.continuous.isClosedEmbedding
    (cell_injective footThreeInclusion alphaThree alphaThree_injective)

theorem three_seam (q : Fin 1 × Foot 3) : cellThree (q.1,q.2.val) = oldThree (alphaThree q) :=
  adjunction_coherence footThreeInclusion alphaThree q

end Poincare4D.TriadContractR4.OnePair4
