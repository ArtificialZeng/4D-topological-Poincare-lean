import ActualBoundaryPsiPantsBuild
import Poincare4D.Freedman.Casson.FiniteCancellation.OuterMatchedStrip

/-!
# E1.4′: the exact image of the planar pants map

Root acknowledgement `c5b2646c7` asks for the exact image of the chosen `Λ` before any ψ assembly. For the
straightening pants map of E1.3c (receipt 57) this file proves

  `Straight.surjOn_keptPage : SurjOn S.toFun refPants (keptPage s)`,

hence `S.toFun '' refPants = keptPage s` and a homeomorphism `refPants ≃ₜ keptPage s`.

* `capPt_ne_keptLower`: an interior cap point of the capped compression is never a kept point. The attaching relation
  only identifies cap CIRCLE points with kept points.
* `norm_Φ_keptLower_le`: a kept point ON the Seifert page sits in `‖Φ‖ ≤ 3`. Beyond radius 3 the library compression
  model is the outer annulus with parameter `< 1`, and that is off the page (`outerAnnulus_mem_surfaceSet_iff`).
* `page_not_mem_openTube`: a kept page point avoids the open `ρ`-tube, because the page points of that tube are
  exactly the strip points `|x| < ρ`.
* The preimage is explicit: `q = (8/3) · rep⁻¹ (G (rep (Φ p)))`. It avoids both open holes, because a point of an open
  straightened disk comes from an interior cap point (`Straight.not_lt_tgtR`).

Not claimed: E2, the gluing, ψ.
-/

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096

namespace Poincare4D.ActualBoundaryPsi

open Set Metric Topology unitInterval
open DifferentialGeometry.Topology
open Poincare4D.CoreFramedTubeBridge
open GeneratorCompression
open Poincare4D.PlanarOrient (rep)

section PantsSurj

local notation "E2" => Schoenflies.Plane

variable {s : Bool}

/-- **Interior cap points are not kept points**: the attaching relation of the capped compression only identifies cap
circle points with kept points. -/
theorem capPt_ne_keptLower {b : Bool} {d : GeneratorRadiusChange.HandleDisk} (hd : ‖(d : ℂ)‖ < 1) (k : Kept s) :
    capPt s b d ≠ keptLower s k := by
  intro h
  let P : CapSource ⊕ Kept s → Prop := fun x => Sum.elim (fun c : CapSource => ‖(c.2 : ℂ)‖ = 1) (fun _ => True) x
  have hP : ∀ x y, adjunctionRel capAttach (keptAt s) x y → P x = P y := by
    rintro x y ⟨a, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ <;> simp [P, capAttach]
  have h2 := congrArg (Quot.lift P hP) h
  have h3 : (‖(d : ℂ)‖ = 1) = True := h2
  exact hd.ne (of_eq_true h3)

/-- **A kept point on the Seifert page lies in `‖Φ‖ ≤ 3`.** Beyond radius 3 the compression model is the outer
annulus with parameter `< 1`, which is off the page. -/
theorem norm_Φ_keptLower_le (k : Kept s)
    (hk : (((k : GlobalPlumbingBoundaryDefs.BoundarySpace s) : GlobalSelfPlumbing.Space s)) ∈
      GeneratorSeifertSurface.surfaceSet s) :
    ‖(Φ s (keptLower s k) : ℂ)‖ ≤ 3 := by
  by_contra hgt
  rw [not_le] at hgt
  set z : ℂ := (Φ s (keptLower s k) : ℂ) with hz
  have hz4 : ‖z‖ ≤ 4 := mem_closedBall_zero_iff.1 (Φ s (keptLower s k)).2
  have hzpos : 0 < ‖z‖ := by linarith
  let u : GeneratorOutsideSurface.OuterCircle :=
    ⟨(3 / ‖z‖) • z, mem_sphere_zero_iff_norm.mpr (by
      rw [norm_smul, Real.norm_of_nonneg (div_nonneg (by norm_num) hzpos.le), div_mul_cancel₀ _ hzpos.ne'])⟩
  let t : unitInterval := ⟨4 - ‖z‖, by constructor <;> linarith⟩
  have hpl : GeneratorCompressionDiskRecognition.outerPlane (u, t) = z := by
    change ((4 - (4 - ‖z‖)) / 3) • ((3 / ‖z‖) • z) = z
    rw [smul_smul]
    have hs : ((4 - (4 - ‖z‖)) / 3) * (3 / ‖z‖) = 1 := by field_simp; ring
    rw [hs, one_smul]
  have hΦo : (Φ s (keptLower s (GeneratorCompressionSphere.outerKeptAnnulus s (rho_protected s) (u, t))) : ℂ) = z := by
    rw [Φ_val, ← hpl]
    exact GeneratorWholeCompressionDisk.diskPlane_originalPieces s (rho_pos s) (rho_lt_pi s) (rho_protected s)
      (rho_le_ribbon s) (Sum.inr (Sum.inr (u, t)))
  have heq : keptLower s k = keptLower s (GeneratorCompressionSphere.outerKeptAnnulus s (rho_protected s) (u, t)) :=
    (Φ s).injective (Subtype.ext (by rw [hΦo]))
  have hk' := injective_keptLower heq
  have hmem : (GeneratorSeifertSurface.outerAnnulus s (u, t) : GlobalSelfPlumbing.Space s) ∈
      GeneratorSeifertSurface.surfaceSet s := by
    rw [hk'] at hk
    exact hk
  have ht := (CassonNormalProduct.outerAnnulus_mem_surfaceSet_iff s (u, t)).1 hmem
  have h1 : (t : ℝ) = 1 := congrArg Subtype.val ht
  change 4 - ‖z‖ = 1 at h1
  linarith

/-- **A kept page point avoids the open `ρ`-tube**: the page points of that tube are exactly the strip points
`|x| < ρ`. -/
theorem page_not_mem_openTube {p : Page s} (hp : p ∈ keptPage s) :
    (p : GlobalPlumbingBoundaryDefs.BoundarySpace s) ∉ range (openTube s (rho_protected s)) := by
  rintro ⟨y, hy⟩
  have hw : ‖(y.2 : ℂ)‖ < rho s := mem_ball_zero_iff.1 y.2.2
  have hwr : ‖(y.2 : ℂ)‖ ≤ rhoTwo s := by unfold rhoTwo; linarith [rho_pos s]
  have hwP : (y.2 : ℂ) ∈ closedBall (0 : ℂ) (ExplicitPeriodicTube.radius s) := by
    rw [mem_closedBall_zero_iff]; exact hwr.trans (rhoTwo_le_periodic s)
  have htube : (ExplicitPeriodicTube.tube s (y.1, ⟨(y.2 : ℂ), hwP⟩) : GlobalPlumbingBoundaryDefs.BoundarySpace s) =
      (p : GlobalPlumbingBoundaryDefs.BoundarySpace s) := by
    rw [← hy]; rfl
  have him : (y.2 : ℂ).im = 0 := by
    apply (tube_mem_surfaceSet_iff_two s y.1 ⟨(y.2 : ℂ), hwP⟩ hwr).1
    change ((ExplicitPeriodicTube.tube s (y.1, ⟨(y.2 : ℂ), hwP⟩) : GlobalPlumbingBoundaryDefs.BoundarySpace s) :
      GlobalSelfPlumbing.Space s) ∈ _
    rw [htube]; exact p.2
  have hre : |(y.2 : ℂ).re| < rho s := (Complex.abs_re_le_norm _).trans_lt hw
  let x : Strip s := ⟨(y.2 : ℂ).re, by constructor <;> (unfold rhoTwo; linarith [abs_lt.1 hre, rho_pos s])⟩
  have hw' : ((x : ℝ) : ℂ) = (y.2 : ℂ) := Complex.ext (by simp [x]) (by simp [x, him])
  have hx : pageChart s (y.1, x) = p := by
    apply Subtype.ext
    rw [pageChart_val, ← htube]
    congr 2
    exact Subtype.ext hw'
  have h1 := hp (y.1, x) hx
  change rho s ≤ |(y.2 : ℂ).re| at h1
  linarith

/-- The kept-surface point of a kept page point. -/
def keptOfPage (p : Page s) (hp : p ∈ keptPage s) : Kept s :=
  ⟨(p : GlobalPlumbingBoundaryDefs.BoundarySpace s), Or.inl p.2, page_not_mem_openTube hp⟩

/-- A point of an open straightened round disk comes from an interior point of the straightened cell. -/
theorem exists_interior_of_lt {G : E2 ≃ₜ E2} {ι : closedBall (0 : E2) 1 → E2} {c : E2} {L : E2 ≃ₗᵢ[ℝ] E2}
    (himg : G '' range ι = closedBall c tgtR)
    (hbd : ∀ x : closedBall (0 : E2) 1, ‖(x : E2)‖ = 1 → G (ι x) = c + tgtR • L x)
    {y : E2} (hy : ‖G y - c‖ < tgtR) : ∃ x : closedBall (0 : E2) 1, ‖(x : E2)‖ < 1 ∧ ι x = y := by
  have hmem : G y ∈ G '' range ι := by rw [himg]; exact mem_closedBall_iff_norm.2 hy.le
  obtain ⟨_, ⟨x, rfl⟩, hx⟩ := hmem
  refine ⟨x, ?_, G.injective hx⟩
  rcases (mem_closedBall_zero_iff.1 x.2).lt_or_eq with h1 | h1
  · exact h1
  · exfalso
    rw [← hx, hbd x h1, add_sub_cancel_left, norm_smul, LinearIsometryEquiv.norm_map, h1, mul_one,
      Real.norm_of_nonneg (by norm_num [tgtR])] at hy
    exact lt_irrefl _ hy

theorem Straight.norm_G_le (S : Straight s) {v : E2} (hv : ‖v‖ ≤ 3) : ‖S.G v‖ ≤ 3 := by
  by_contra h
  rw [not_le] at h
  have hG : S.G (S.G v) = S.G v := S.fix (fun hb => by rw [mem_ball_zero_iff] at hb; linarith)
  have h2 := S.G.injective hG
  rw [h2] at h
  linarith

/-- **No kept point is straightened into an open target disk.** -/
theorem Straight.not_lt_tgtR (S : Straight s) (b : Bool) (k : Kept s) :
    ¬ ‖S.G (rep (Φ s (keptLower s k) : ℂ)) - rep (tgtC b : ℂ)‖ < tgtR := by
  intro hlt
  have hex : ∃ x : closedBall (0 : E2) 1, ‖(x : E2)‖ < 1 ∧ ιE s b x = rep (Φ s (keptLower s k) : ℂ) := by
    cases b
    · exact exists_interior_of_lt S.imgA S.bdA hlt
    · exact exists_interior_of_lt S.imgB S.bdB hlt
  obtain ⟨x, hxlt, hιx⟩ := hex
  have hΦ : (Φ s (capPt s b (toHandle x)) : ℂ) = (Φ s (keptLower s k) : ℂ) := rep.injective hιx
  have heq : capPt s b (toHandle x) = keptLower s k := (Φ s).injective (Subtype.ext hΦ)
  refine capPt_ne_keptLower ?_ k heq
  change ‖rep.symm (x : E2)‖ < 1
  rw [LinearIsometryEquiv.norm_map]
  exact hxlt

/-- **E1.4′ (root request `c5b2646c7`): the straightening pants map is onto the kept page.** The preimage of a kept
page point `p` is `(8/3) · rep⁻¹ (G (rep (Φ p)))`. -/
theorem Straight.surjOn_keptPage (S : Straight s) : Set.SurjOn S.toFun refPants (keptPage s) := by
  intro p hp
  let k : Kept s := keptOfPage p hp
  have hv3 : ‖(Φ s (keptLower s k) : ℂ)‖ ≤ 3 := norm_Φ_keptLower_le k p.2
  set v : ℂ := (Φ s (keptLower s k) : ℂ) with hv
  set q : ℂ := (8 / 3 : ℝ) • rep.symm (S.G (rep v)) with hqdef
  have hGv : ‖S.G (rep v)‖ ≤ 3 := S.norm_G_le (by rw [LinearIsometryEquiv.norm_map]; exact hv3)
  have h38 : (3 / 8 : ℝ) • q = rep.symm (S.G (rep v)) := by
    rw [hqdef, smul_smul]; norm_num
  have hz : zPt S.G q = v := by
    unfold zPt
    rw [h38, LinearIsometryEquiv.apply_symm_apply, Homeomorph.symm_apply_apply, LinearIsometryEquiv.symm_apply_apply]
  have hq8 : ‖q‖ ≤ 8 := by
    rw [hqdef, norm_smul, LinearIsometryEquiv.norm_map, Real.norm_of_nonneg (by norm_num)]
    linarith
  have hhole : ∀ b : Bool, ¬ ‖(3 / 8 : ℝ) • q - ((tgtC b : ℝ) : ℂ)‖ < tgtR := by
    intro b hlt
    apply S.not_lt_tgtR b k
    have he : S.G (rep v) - rep ((tgtC b : ℝ) : ℂ) = rep ((3 / 8 : ℝ) • q - ((tgtC b : ℝ) : ℂ)) := by
      rw [map_sub, h38, LinearIsometryEquiv.apply_symm_apply]
    rw [he, LinearIsometryEquiv.norm_map]
    exact hlt
  have hq : q ∈ refPants := by
    refine ⟨mem_closedBall_zero_iff.2 hq8, ?_⟩
    rintro (h | h)
    · apply hhole false
      have h1 : (3 / 8 : ℝ) • q - ((tgtC false : ℝ) : ℂ) = (3 / 8 : ℝ) • (q - 1) := by
        simp only [tgtC, Bool.false_eq_true, ↓reduceIte]
        rw [smul_sub, Complex.real_smul, Complex.real_smul]; push_cast; ring
      rw [mem_ball, dist_eq_norm] at h
      rw [h1, norm_smul, Real.norm_of_nonneg (by norm_num)]
      norm_num [tgtR]
      linarith
    · apply hhole true
      have h1 : (3 / 8 : ℝ) • q - ((tgtC true : ℝ) : ℂ) = (3 / 8 : ℝ) • (q + 1) := by
        simp only [tgtC, ↓reduceIte]
        rw [smul_add, Complex.real_smul, Complex.real_smul]; push_cast; ring
      rw [mem_ball, dist_eq_norm, sub_neg_eq_add] at h
      rw [h1, norm_smul, Real.norm_of_nonneg (by norm_num)]
      norm_num [tgtR]
      linarith
  refine ⟨q, hq, ?_⟩
  have hk : S.kept hq = k := by
    apply injective_keptLower
    rw [S.keptLower_kept hq]
    apply (Φ s).injective
    apply Subtype.ext
    rw [Φ_pPt S.fix, hz]
  rw [S.toFun_of_mem hq]
  apply Subtype.ext
  change ((S.kept hq : Kept s) : GlobalPlumbingBoundaryDefs.BoundarySpace s) =
    (p : GlobalPlumbingBoundaryDefs.BoundarySpace s)
  rw [hk]
  rfl

/-- **The exact image of the straightening pants map** is the kept page. -/
theorem Straight.image_refPants (S : Straight s) : S.toFun '' refPants = keptPage s :=
  Subset.antisymm (image_subset_iff.2 (fun q hq => S.mem_kept q hq)) S.surjOn_keptPage

theorem Straight.bijOn (S : Straight s) : BijOn S.toFun refPants (keptPage s) :=
  ⟨fun q hq => S.mem_kept q hq, S.injOn, S.surjOn_keptPage⟩

theorem isCompact_refPants : IsCompact refPants :=
  (isCompact_closedBall _ _).diff (isOpen_ball.union isOpen_ball)

/-- **The straightening pants map is a homeomorphism** of the reference pants onto the kept page. -/
def Straight.pantsHomeo (S : Straight s) : refPants ≃ₜ keptPage s :=
  haveI : CompactSpace refPants := isCompact_iff_compactSpace.1 isCompact_refPants
  (S.continuousOn.mapsToRestrict S.bijOn.mapsTo).homeoOfEquivCompactToT2 (f := S.bijOn.equiv S.toFun)

theorem Straight.pantsHomeo_apply (S : Straight s) (q : refPants) :
    ((S.pantsHomeo q : keptPage s) : Page s) = S.toFun q := rfl

end PantsSurj

end Poincare4D.ActualBoundaryPsi
