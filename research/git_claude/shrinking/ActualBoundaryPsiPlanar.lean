import DifferentialGeometry.Topology.Homeomorph.JordanDiskMove
import DifferentialGeometry.Topology.Homeomorph.PlanarSphereExtension
import DifferentialGeometry.Topology.Homeomorph.JordanAnnulus
import DifferentialGeometry.Topology.PlanarJordan.DiskUnion
import DifferentialGeometry.Topology.ClosedBallImage

/-!
# E1.3c, planar part: straightening two disjoint closed Jordan disks to round disks

Same task. Library tools only:
* `Homeomorph.exists_image_closed_region_eqOn_compl` (disk move inside a connected open set);
* `exists_supported_homeomorph_sphere_or_reflection` (a circle homeomorphism, up to one reflection, is the boundary of
  a norm-preserving homeomorphism supported in `ball 0 2`);
* the Jordan annulus theorem, for the connectedness of a disk minus a closed Jordan disk.

`exists_straighten_two`: two disjoint embedded closed disks in `ball 0 R` are moved, by ONE plane homeomorphism that is
the identity off `ball 0 R`, onto two prescribed disjoint round disks, with the boundary parametrizations becoming the
standard ones up to one reflection each.
-/

noncomputable section
set_option autoImplicit false

open Set Metric Topology Schoenflies
open DifferentialGeometry.Topology DifferentialGeometry.Topology.PlanarJordan

namespace Poincare4D.PlanarStraighten

/-! ### Round disks -/

/-- The affine map `w ↦ c + r • w`. -/
def affine (c : Plane) {r : ℝ} (hr : 0 < r) : Plane ≃ₜ Plane :=
  (Homeomorph.smulOfNeZero r hr.ne').trans (Homeomorph.addLeft c)

theorem affine_apply (c : Plane) {r : ℝ} (hr : 0 < r) (w : Plane) : affine c hr w = c + r • w := rfl

theorem affine_symm_apply (c : Plane) {r : ℝ} (hr : 0 < r) (z : Plane) :
    (affine c hr).symm z = r⁻¹ • (z - c) := by
  apply (affine c hr).injective
  rw [Homeomorph.apply_symm_apply, affine_apply, smul_smul, mul_inv_cancel₀ hr.ne', one_smul, add_sub_cancel]

theorem norm_affine_symm (c : Plane) {r : ℝ} (hr : 0 < r) (z : Plane) :
    ‖(affine c hr).symm z‖ = ‖z - c‖ / r := by
  rw [affine_symm_apply, norm_smul, norm_inv, Real.norm_of_nonneg hr.le, inv_mul_eq_div]

theorem affine_symm_mem_closedBall_iff (c : Plane) {r : ℝ} (hr : 0 < r) (z : Plane) (s : ℝ) :
    (affine c hr).symm z ∈ closedBall (0 : Plane) s ↔ z ∈ closedBall c (r * s) := by
  rw [mem_closedBall_zero_iff, norm_affine_symm, mem_closedBall, dist_eq_norm, div_le_iff₀ hr, mul_comm]

theorem affine_image_closedBall (c : Plane) {r : ℝ} (hr : 0 < r) (s : ℝ) :
    affine c hr '' closedBall (0 : Plane) s = closedBall c (r * s) := by
  ext z
  rw [(affine c hr).image_eq_preimage_symm, mem_preimage, affine_symm_mem_closedBall_iff]

/-- The round closed disk as a homeomorphic copy of the unit disk. -/
def ballHomeo (c : Plane) {r : ℝ} (hr : 0 < r) : closedBall c r ≃ₜ closedBall (0 : Plane) 1 :=
  ((affine c hr).symm.image (closedBall c r)).trans (Homeomorph.setCongr (by
    rw [(affine c hr).symm.image_eq_preimage_symm, Homeomorph.symm_symm]
    ext w
    rw [mem_preimage, affine_apply, mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul,
      Real.norm_of_nonneg hr.le, mem_closedBall_zero_iff]
    constructor
    · intro h; exact (mul_le_iff_le_one_right hr).1 h
    · intro h; exact (mul_le_iff_le_one_right hr).2 h))

theorem isJordanCurve_sphere (c : Plane) {r : ℝ} (hr : 0 < r) : IsJordanCurve (sphere c r) := by
  have h := isJordanCurve_frontier_of_homeomorphClosedBall (ballHomeo c hr)
  rwa [frontier_closedBall c hr.ne'] at h

theorem closure_inside_sphere (c : Plane) {r : ℝ} (hr : 0 < r) : closure (inside (sphere c r)) = closedBall c r := by
  have h := closure_inside_frontier_eq_of_homeomorphClosedBall (ballHomeo c hr)
  rwa [frontier_closedBall c hr.ne'] at h

theorem inside_sphere (c : Plane) {r : ℝ} (hr : 0 < r) : inside (sphere c r) = ball c r := by
  have h := interior_eq_inside_frontier_of_homeomorphClosedBall (ballHomeo c hr)
  rw [frontier_closedBall c hr.ne', interior_closedBall c hr.ne'] at h
  exact h.symm

/-! ### Embedded closed disks -/

theorem compactSpace_unitBall : CompactSpace (closedBall (0 : Plane) 1) :=
  isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)

variable {ι : closedBall (0 : Plane) 1 → Plane}

/-- An embedded closed disk as a homeomorphic copy of the unit disk. -/
def diskHomeo (hι : Continuous ι) (hinj : Function.Injective ι) : range ι ≃ₜ closedBall (0 : Plane) 1 :=
  haveI := compactSpace_unitBall
  ((hι.isClosedEmbedding hinj).isEmbedding.toHomeomorph).symm

theorem closedBallParam_diskHomeo (hι : Continuous ι) (hinj : Function.Injective ι) :
    closedBallParam (diskHomeo hι hinj) = ι := rfl

theorem isJordanCurve_frontier_range (hι : Continuous ι) (hinj : Function.Injective ι) :
    IsJordanCurve (frontier (range ι)) :=
  isJordanCurve_frontier_of_homeomorphClosedBall (diskHomeo hι hinj)

theorem closure_inside_frontier_range (hι : Continuous ι) (hinj : Function.Injective ι) :
    closure (inside (frontier (range ι))) = range ι :=
  closure_inside_frontier_eq_of_homeomorphClosedBall (diskHomeo hι hinj)

theorem frontier_range (hι : Continuous ι) (hinj : Function.Injective ι) :
    frontier (range ι) = ι '' ((Subtype.val : closedBall (0 : Plane) 1 → Plane) ⁻¹' sphere 0 1) := by
  rw [frontier_eq_image_sphere_of_homeomorphClosedBall (diskHomeo hι hinj), closedBallParam_diskHomeo]

/-! ### A disk minus a closed Jordan disk is connected -/

theorem isPreconnected_ball_sdiff {K : Set Plane} (φ : K ≃ₜ closedBall (0 : Plane) 1) {R : ℝ} (hR : 0 < R)
    (hK : K ⊆ ball 0 R) : IsPreconnected (ball (0 : Plane) R \ K) := by
  have hC := isJordanCurve_frontier_of_homeomorphClosedBall φ
  have hD := isJordanCurve_sphere (0 : Plane) hR
  have hclC := closure_inside_frontier_eq_of_homeomorphClosedBall φ
  have hintC := interior_eq_inside_frontier_of_homeomorphClosedBall φ
  have hKc : IsClosed K := (isCompact_of_homeomorphClosedBall φ).isClosed
  have hnest : closure (inside (frontier K)) ⊆ inside (sphere (0 : Plane) R) := by
    rw [hclC, inside_sphere 0 hR]; exact hK
  obtain ⟨P, hP0, hP1⟩ := Homeomorph.exists_homeomorph_jordan_annulus hC hD hnest
  let g : ℝ × loopCircle → Plane := fun p => (P (Set.projIcc 0 1 zero_le_one p.1, p.2) : Plane)
  have hg : Continuous g := continuous_subtype_val.comp
    (P.continuous.comp ((continuous_projIcc.comp continuous_fst).prodMk continuous_snd))
  have hfrK : frontier K ⊆ K := hKc.frontier_subset
  have himage : g '' (Ioo 0 1 ×ˢ univ) = ball (0 : Plane) R \ K := by
    ext x
    constructor
    · rintro ⟨⟨t, θ⟩, ⟨ht, -⟩, rfl⟩
      set s := Set.projIcc 0 1 zero_le_one t with hs
      have hst : (s : ℝ) = t := by rw [hs, Set.projIcc_of_mem _ (Ioo_subset_Icc_self ht)]
      obtain ⟨hcb₀, hni₀⟩ := (P (s, θ)).2
      have hcb : (P (s, θ) : Plane) ∈ closedBall (0 : Plane) R := by
        rw [← closure_inside_sphere 0 hR]; exact hcb₀
      have hni : (P (s, θ) : Plane) ∉ interior K := by
        rw [hintC]; exact hni₀
      refine ⟨?_, ?_⟩
      · rw [mem_ball_zero_iff]
        rcases (mem_closedBall_zero_iff.1 hcb).lt_or_eq with hlt | heq
        · exact hlt
        · exfalso
          have hx : (P (s, θ) : Plane) ∈ sphere (0 : Plane) R := mem_sphere_zero_iff_norm.2 heq
          obtain ⟨θ', hθ'⟩ := (Set.ext_iff.1 hP1 _).2 hx
          have hs1 : s = 1 := (congrArg Prod.fst (P.injective (Subtype.ext hθ'))).symm
          have h1 : (s : ℝ) = 1 := by rw [hs1]; rfl
          rw [hst] at h1
          exact (ne_of_lt ht.2) h1
      · intro hxK
        have hxf : (P (s, θ) : Plane) ∈ frontier K := ⟨subset_closure hxK, hni⟩
        obtain ⟨θ', hθ'⟩ := (Set.ext_iff.1 hP0 _).2 hxf
        have hs0 : s = 0 := (congrArg Prod.fst (P.injective (Subtype.ext hθ'))).symm
        have h0 : (s : ℝ) = 0 := by rw [hs0]; rfl
        rw [hst] at h0
        exact (ne_of_gt ht.1) h0
    · rintro ⟨hxb, hxK⟩
      have hxA : x ∈ closure (inside (sphere (0 : Plane) R)) \ inside (frontier K) := by
        rw [closure_inside_sphere 0 hR, ← hintC]
        exact ⟨ball_subset_closedBall hxb, fun h => hxK (interior_subset h)⟩
      set p := P.symm ⟨x, hxA⟩ with hp
      have hPp : (P p : Plane) = x := by rw [hp, Homeomorph.apply_symm_apply]
      have hp0 : (p.1 : ℝ) ≠ 0 := by
        intro h0
        have hp1 : p.1 = 0 := Subtype.ext h0
        apply hxK
        apply hfrK
        rw [← hP0, ← hPp]
        exact ⟨p.2, by rw [← hp1]⟩
      have hp1 : (p.1 : ℝ) ≠ 1 := by
        intro h1
        have hp1 : p.1 = 1 := Subtype.ext h1
        have hxs : x ∈ sphere (0 : Plane) R := by
          rw [← hP1, ← hPp]
          exact ⟨p.2, by rw [← hp1]⟩
        rw [mem_sphere_zero_iff_norm] at hxs
        rw [mem_ball_zero_iff] at hxb
        exact (ne_of_lt hxb) hxs
      refine ⟨((p.1 : ℝ), p.2), ⟨⟨lt_of_le_of_ne p.1.2.1 (Ne.symm hp0), lt_of_le_of_ne p.1.2.2 hp1⟩, mem_univ _⟩, ?_⟩
      change (P (Set.projIcc 0 1 zero_le_one (p.1 : ℝ), p.2) : Plane) = x
      rw [Set.projIcc_val]
      exact hPp
  rw [← himage]
  exact (isPreconnected_Ioo.prod isPreconnected_univ).image g hg.continuousOn

/-! ### One hole -/

theorem planarReflection_involutive (v : Plane) : planarReflection (planarReflection v) = v := by
  change Complex.orthonormalBasisOneI.repr (Complex.conjLIE (Complex.orthonormalBasisOneI.repr.symm
    (Complex.orthonormalBasisOneI.repr (Complex.conjLIE (Complex.orthonormalBasisOneI.repr.symm v))))) = v
  rw [LinearIsometryEquiv.symm_apply_apply, Complex.conjLIE_apply, Complex.conjLIE_apply, Complex.conj_conj,
    LinearIsometryEquiv.apply_symm_apply]

theorem involutive_of_cases {L : Plane ≃ₗᵢ[ℝ] Plane}
    (hL : L = LinearIsometryEquiv.refl ℝ _ ∨ L = planarReflection) (v : Plane) : L (L v) = v := by
  rcases hL with rfl | rfl
  · rfl
  · exact planarReflection_involutive v

theorem compactSpace_unitSphere : CompactSpace (sphere (0 : Plane) 1) :=
  isCompact_iff_compactSpace.mp (isCompact_sphere _ _)

/-- **Straightening one embedded closed disk** inside a connected open set `U`: a plane homeomorphism, the identity
off `U`, moves it onto the round disk `closedBall c r` (whose double lies in `U`), and its boundary parametrization
becomes `c + r • L x` with `L` the identity or the reflection. -/
theorem exists_straighten (hι : Continuous ι) (hinj : Function.Injective ι) {U : Set Plane} (hU : IsOpen U)
    (hUc : IsPreconnected U) (hιU : range ι ⊆ U) (c : Plane) {r : ℝ} (hr : 0 < r)
    (hcU : closedBall c (2 * r) ⊆ U) :
    ∃ G : Plane ≃ₜ Plane, EqOn G id Uᶜ ∧ G '' range ι = closedBall c r ∧
      ∃ L : Plane ≃ₗᵢ[ℝ] Plane, (L = LinearIsometryEquiv.refl ℝ _ ∨ L = planarReflection) ∧
        ∀ x : closedBall (0 : Plane) 1, ‖(x : Plane)‖ = 1 → G (ι x) = c + r • L x := by
  have hJC := isJordanCurve_frontier_range hι hinj
  have hJD := isJordanCurve_sphere c hr
  obtain ⟨e, he, hefix⟩ := Homeomorph.exists_image_closed_region_eqOn_compl hJC hJD hU hUc
    (by rw [closure_inside_frontier_range hι hinj]; exact hιU)
    (by rw [closure_inside_sphere c hr]
        exact (closedBall_subset_closedBall (by linarith)).trans hcU)
  rw [closure_inside_frontier_range hι hinj, closure_inside_sphere c hr] at he
  have hfront : e '' frontier (range ι) = sphere c r := by
    rw [e.image_frontier, he, frontier_closedBall c hr.ne']
  have hS : ∀ x : sphere (0 : Plane) 1, (x : Plane) ∈ closedBall (0 : Plane) 1 :=
    fun x => sphere_subset_closedBall x.2
  have hbd : ∀ x : closedBall (0 : Plane) 1, ‖(x : Plane)‖ = 1 → e (ι x) ∈ sphere c r := by
    intro x hx
    rw [← hfront, frontier_range hι hinj]
    exact ⟨ι x, ⟨x, mem_sphere_zero_iff_norm.2 hx, rfl⟩, rfl⟩
  let ψf : sphere (0 : Plane) 1 → sphere (0 : Plane) 1 := fun x =>
    ⟨(affine c hr).symm (e (ι ⟨x, hS x⟩)), by
      have h := hbd ⟨x, hS x⟩ (mem_sphere_zero_iff_norm.1 x.2)
      rw [mem_sphere, dist_eq_norm] at h
      rw [mem_sphere_zero_iff_norm, norm_affine_symm, h, div_self hr.ne']⟩
  have hψc : Continuous ψf := by
    apply Continuous.subtype_mk
    exact (affine c hr).symm.continuous.comp (e.continuous.comp (hι.comp
      (continuous_subtype_val.subtype_mk _)))
  have hψi : Function.Injective ψf := by
    intro x y hxy
    have h1 := congrArg Subtype.val hxy
    have h2 := e.injective ((affine c hr).symm.injective h1)
    exact Subtype.ext (congrArg (fun w : closedBall (0 : Plane) 1 => (w : Plane)) (hinj h2))
  have hψs : Function.Surjective ψf := by
    intro y
    have hz : affine c hr y ∈ sphere c r := by
      rw [mem_sphere, dist_eq_norm, affine_apply, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hr.le,
        mem_sphere_zero_iff_norm.1 y.2, mul_one]
    rw [← hfront, frontier_range hι hinj] at hz
    obtain ⟨_, ⟨x, hx, rfl⟩, hxe⟩ := hz
    refine ⟨⟨x, hx⟩, Subtype.ext ?_⟩
    change (affine c hr).symm (e (ι x)) = y
    rw [hxe, Homeomorph.symm_apply_apply]
  have := compactSpace_unitSphere
  let ψ : sphere (0 : Plane) 1 ≃ₜ sphere (0 : Plane) 1 :=
    hψc.homeoOfEquivCompactToT2 (f := Equiv.ofBijective ψf ⟨hψi, hψs⟩)
  obtain ⟨L, hL, g, hgn, hgψ, hgfix⟩ := exists_supported_homeomorph_sphere_or_reflection ψ
  let A := affine c hr
  refine ⟨e.trans (A.symm.trans (g.symm.trans A)), ?_, ?_, L, hL, ?_⟩
  · intro z hz
    have hez : e z = z := hefix hz
    have hzc : z ∉ closedBall c (2 * r) := fun h => hz (hcU h)
    have hfar : A.symm z ∉ ball (0 : Plane) 2 := by
      intro hb
      apply hzc
      have := (affine_symm_mem_closedBall_iff c hr z 2).1 (ball_subset_closedBall hb)
      rwa [mul_comm] at this
    have hg : g (A.symm z) = A.symm z := hgfix hfar
    change A (g.symm (A.symm (e z))) = z
    rw [hez, ← hg, Homeomorph.symm_apply_apply, Homeomorph.apply_symm_apply]
  · have hA1 : A.symm '' closedBall c r = closedBall (0 : Plane) 1 := by
      ext w
      rw [A.symm.image_eq_preimage_symm, Homeomorph.symm_symm, mem_preimage, affine_apply, mem_closedBall,
        dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hr.le, mem_closedBall_zero_iff]
      exact mul_le_iff_le_one_right hr
    have hg1 : g.symm '' closedBall (0 : Plane) 1 = closedBall (0 : Plane) 1 := by
      ext w
      rw [g.symm.image_eq_preimage_symm, Homeomorph.symm_symm, mem_preimage, mem_closedBall_zero_iff,
        mem_closedBall_zero_iff, hgn]
    change (fun z => A (g.symm (A.symm (e z)))) '' range ι = closedBall c r
    rw [show (fun z => A (g.symm (A.symm (e z)))) = A ∘ g.symm ∘ A.symm ∘ e from rfl, image_comp, image_comp,
      image_comp, he, hA1, hg1, affine_image_closedBall, mul_one]
  · intro x hx
    have hxS : (x : Plane) ∈ sphere (0 : Plane) 1 := mem_sphere_zero_iff_norm.2 hx
    have hLS : L x ∈ sphere (0 : Plane) 1 := by
      rw [mem_sphere_zero_iff_norm, L.norm_map]; exact hx
    have hψx : ((ψ ⟨x, hxS⟩ : sphere (0 : Plane) 1) : Plane) = A.symm (e (ι x)) := rfl
    have key := hgψ ⟨L x, hLS⟩
    have hLL : (⟨L (L x), by rw [mem_sphere_zero_iff_norm, L.norm_map, L.norm_map]; exact hx⟩ :
        sphere (0 : Plane) 1) = ⟨x, hxS⟩ := Subtype.ext (involutive_of_cases hL x)
    change g (L x) = ψ ⟨L (L x), _⟩ at key
    rw [hLL, hψx] at key
    change A (g.symm (A.symm (e (ι x)))) = c + r • L x
    rw [← key, Homeomorph.symm_apply_apply, affine_apply]

/-! ### Two holes -/

/-- **Straightening two disjoint embedded closed disks** inside `ball 0 R` onto two round disks, by ONE plane
homeomorphism that is the identity off `ball 0 R`. Each boundary parametrization becomes standard up to one
reflection. -/
theorem exists_straighten_two {ι₁ ι₂ : closedBall (0 : Plane) 1 → Plane} (hι₁ : Continuous ι₁)
    (hinj₁ : Function.Injective ι₁) (hι₂ : Continuous ι₂) (hinj₂ : Function.Injective ι₂) {R : ℝ} (hR : 0 < R)
    (h₁ : range ι₁ ⊆ ball 0 R) (h₂ : range ι₂ ⊆ ball 0 R) (hdisj : Disjoint (range ι₁) (range ι₂))
    (c₁ c₂ : Plane) {r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (hr₂ : 0 < r₂)
    (hc₁ : closedBall c₁ (2 * r₁) ⊆ ball 0 R) (hc₂ : closedBall c₂ (2 * r₂) ⊆ ball 0 R)
    (hsep₁ : Disjoint (closedBall c₁ (2 * r₁)) (range ι₂))
    (hsep : Disjoint (closedBall c₁ (2 * r₁)) (closedBall c₂ (2 * r₂))) :
    ∃ G : Plane ≃ₜ Plane, EqOn G id (ball 0 R)ᶜ ∧ G '' range ι₁ = closedBall c₁ r₁ ∧
      G '' range ι₂ = closedBall c₂ r₂ ∧
      ∃ L₁ L₂ : Plane ≃ₗᵢ[ℝ] Plane, (L₁ = LinearIsometryEquiv.refl ℝ _ ∨ L₁ = planarReflection) ∧
        (L₂ = LinearIsometryEquiv.refl ℝ _ ∨ L₂ = planarReflection) ∧
        (∀ x : closedBall (0 : Plane) 1, ‖(x : Plane)‖ = 1 → G (ι₁ x) = c₁ + r₁ • L₁ x) ∧
        (∀ x : closedBall (0 : Plane) 1, ‖(x : Plane)‖ = 1 → G (ι₂ x) = c₂ + r₂ • L₂ x) := by
  have := compactSpace_unitBall
  have hcl₂ : IsClosed (range ι₂) := (isCompact_range hι₂).isClosed
  -- the first hole, avoiding the second
  have hU₁ : IsOpen (ball (0 : Plane) R \ range ι₂) := isOpen_ball.sdiff hcl₂
  have hU₁c := isPreconnected_ball_sdiff (diskHomeo hι₂ hinj₂) hR h₂
  have hι₁U : range ι₁ ⊆ ball (0 : Plane) R \ range ι₂ := fun z hz => ⟨h₁ hz, disjoint_left.1 hdisj hz⟩
  have hc₁U : closedBall c₁ (2 * r₁) ⊆ ball (0 : Plane) R \ range ι₂ :=
    fun z hz => ⟨hc₁ hz, disjoint_left.1 hsep₁ hz⟩
  obtain ⟨G₁, hG₁fix, hG₁img, L₁, hL₁, hG₁bd⟩ := exists_straighten hι₁ hinj₁ hU₁ hU₁c hι₁U c₁ hr₁ hc₁U
  have hG₁ι₂ : ∀ z ∈ range ι₂, G₁ z = z := fun z hz => hG₁fix (fun h => h.2 hz)
  -- the second hole, avoiding the double of the first round disk
  have hU₂ : IsOpen (ball (0 : Plane) R \ closedBall c₁ (2 * r₁)) := isOpen_ball.sdiff isClosed_closedBall
  have hU₂c := isPreconnected_ball_sdiff (ballHomeo c₁ (by positivity : (0 : ℝ) < 2 * r₁)) hR hc₁
  have hι₂U : range ι₂ ⊆ ball (0 : Plane) R \ closedBall c₁ (2 * r₁) :=
    fun z hz => ⟨h₂ hz, disjoint_right.1 hsep₁ hz⟩
  have hc₂U : closedBall c₂ (2 * r₂) ⊆ ball (0 : Plane) R \ closedBall c₁ (2 * r₁) :=
    fun z hz => ⟨hc₂ hz, disjoint_right.1 hsep hz⟩
  obtain ⟨G₂, hG₂fix, hG₂img, L₂, hL₂, hG₂bd⟩ := exists_straighten hι₂ hinj₂ hU₂ hU₂c hι₂U c₂ hr₂ hc₂U
  have hG₂c₁ : ∀ z ∈ closedBall c₁ (2 * r₁), G₂ z = z := fun z hz => hG₂fix (fun h => h.2 hz)
  have hsmall : closedBall c₁ r₁ ⊆ closedBall c₁ (2 * r₁) := closedBall_subset_closedBall (by linarith)
  refine ⟨G₁.trans G₂, ?_, ?_, ?_, L₁, L₂, hL₁, hL₂, ?_, ?_⟩
  · intro z hz
    have h1 : G₁ z = z := hG₁fix (fun h => hz h.1)
    have h2 : G₂ z = z := hG₂fix (fun h => hz h.1)
    change G₂ (G₁ z) = z
    rw [h1, h2]
  · change (G₂ ∘ G₁) '' range ι₁ = _
    rw [image_comp, hG₁img]
    exact (EqOn.image_eq_self (fun z hz => hG₂c₁ z (hsmall hz)))
  · change (G₂ ∘ G₁) '' range ι₂ = _
    rw [image_comp, EqOn.image_eq_self hG₁ι₂, hG₂img]
  · intro x hx
    change G₂ (G₁ (ι₁ x)) = _
    rw [hG₁bd x hx]
    apply hG₂c₁
    apply hsmall
    rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hr₁.le, L₁.norm_map, hx,
      mul_one]
  · intro x hx
    change G₂ (G₁ (ι₂ x)) = _
    rw [hG₁ι₂ _ (mem_range_self x), hG₂bd x hx]

end Poincare4D.PlanarStraighten
