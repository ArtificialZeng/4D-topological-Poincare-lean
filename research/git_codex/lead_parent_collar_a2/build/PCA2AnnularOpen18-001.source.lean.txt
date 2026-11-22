import PCA2EmbMain
import PCA2CoreReduce10

noncomputable section
set_option autoImplicit false
open Set Topology
namespace Poincare4D.ParentCollarLead.PCA2
open ThreeStageSmoothAtlas
open GlobalSelfPlumbing (normalRadius)

private theorem radius_lower_all_depth (d σ : ℝ) :
    normalRadius - d ≤ collarRadius1 d σ ∧ normalRadius - d ≤ collarRadius2 d σ := by
  have hs := (sqrt_sum_bounds σ d).1
  constructor
  · unfold collarRadius1; linarith [neg_abs_le σ]
  · unfold collarRadius2; linarith [le_abs_self σ]

/-- The ambient inverse cannot return positive input depth on the closed normal half-space. -/
theorem cone_normal_ambient_lower (negative j : Bool) (lam : ℝ → ℝ) (η : ℝ)
    (q : ℂ × ℂ) : normalRadius + q.1.im ≤ (jPolarR2 negative j lam η q).1.im := by
  let σ := (collarBase negative (regDepth lam (-q.1.im) q.2)
    (AffineMap.lineMap (BoundaryPeriodicLocal.leftParameter negative)
      (BoundaryPeriodicLocal.rightParameter negative) (2*q.1.re), q.2.re)).1
  obtain ⟨h1,h2⟩ := radius_lower_all_depth (-q.1.im) σ
  have hl : normalRadius + q.1.im ≤ (jLocalR negative j lam q).1.im := by
    cases j
    · change normalRadius + q.1.im ≤ collarRadius2 (-q.1.im) σ
      simpa only [sub_neg_eq_add] using h2
    · change normalRadius + q.1.im ≤ collarRadius1 (-q.1.im) σ
      simpa only [sub_neg_eq_add] using h1
  have hw := (jWeightR_bounds j lam q).2
  have hn : (jPolarR2 negative j lam η q).1.im =
      (1 - jWeightR j lam q) * (jLocalR negative j lam q).1.im +
        jWeightR j lam q * (normalRadius + q.1.im) := by
    simp [jPolarR2, jLocalR2, jOut]
    ring
  rw [hn]
  nlinarith only [mul_nonneg (sub_nonneg.mpr hw) (sub_nonneg.mpr hl)]

private def annularOpen {n : ℕ} {sign : Fin n → Bool} {k : Fin n} {ε₀ : ℝ}
    (T : PreparedTube sign k ε₀) (j : Bool) : Set (ℂ × ℂ) :=
  {x | |x.1.im| < T.coordinates.ε ∧
    (ExplicitFiniteGeneratorTubes.radius sign k < ‖x.2‖ ∧
      ‖x.2‖ < ExplicitFiniteGeneratorTubes.radius sign k + T.coordinates.ε) ∧
    (0 < jSide j*(x.1.re-jTau j) ∧ jSide j*(x.1.re-jTau j) < T.coordinates.η)}

private theorem isOpen_annularOpen {n : ℕ} {sign : Fin n → Bool} {k : Fin n} {ε₀ : ℝ}
    (T : PreparedTube sign k ε₀) (j : Bool) : IsOpen (annularOpen T j) := by
  have him := Complex.continuous_im.comp (continuous_fst : Continuous (Prod.fst : ℂ × ℂ → ℂ))
  have hre := Complex.continuous_re.comp (continuous_fst : Continuous (Prod.fst : ℂ × ℂ → ℂ))
  have hs : Continuous (fun x : ℂ × ℂ => jSide j*(x.1.re-jTau j)) :=
    continuous_const.mul (hre.sub continuous_const)
  have hnorm := continuous_norm.comp (continuous_snd : Continuous (Prod.snd : ℂ × ℂ → ℂ))
  exact (isOpen_lt him.abs continuous_const).inter
    (((isOpen_lt continuous_const hnorm).inter (isOpen_lt hnorm continuous_const)).inter
      ((isOpen_lt continuous_const hs).inter (isOpen_lt hs continuous_const)))

/-- An actual annular cone point, including the face at zero depth, has an open block
neighborhood consisting entirely of images of parent-side points in its strict cone branch. -/
theorem annular_cone_open_image {n : ℕ} {sign : Fin n → Bool} {k : Fin n} {ε₀ : ℝ}
    (T : PreparedTube sign k ε₀) (N : ℕ) (j : Bool) (r : ℂ × ℂ)
    (hr : ParentCond T r) (ha : ExplicitFiniteGeneratorTubes.radius sign k < ‖r.2‖)
    (hpos : 0 < jSide j*(r.1.re-jTau j))
    (hsmall : jSide j*(r.1.re-jTau j) < T.coordinates.η) :
    ∃ S : Set (ℂ × ℂ), r ∈ S ∧ IsOpen (pieceMap T.coordinates N '' S) ∧
      ∀ x ∈ S, ParentCond T x ∧ ExplicitFiniteGeneratorTubes.radius sign k < ‖x.2‖ ∧
        (0 < jSide j*(x.1.re-jTau j) ∧ jSide j*(x.1.re-jTau j) < T.coordinates.η) := by
  let f := jPolarR2 (sign k) j T.coordinates.lam T.coordinates.η
  have hrnc : ¬CoreCond sign k r := fun h => (not_le.mpr ha) h.2
  have hbox := parent_cone_box T j r hr hrnc hpos.le hsmall
  obtain ⟨e,he,hef⟩ := uniform_junction_ambient_local T.small.data j r hbox hr.2
  let U := e.source ∩ annularOpen T j
  let S : Set (ℂ × ℂ) := {x | x ∈ U ∧ x.1.im ≤ 0}
  let W : Set (PolarHalf (sign k)) := Subtype.val ⁻¹' (e '' U)
  let B := fun y : PolarHalf (sign k) => cdisk sign (k,j) (polarDisk sign (k,j) y)
  have hW : IsOpen W := (e.isOpen_image_source_inter (isOpen_annularOpen T j)).preimage continuous_subtype_val
  have hS (x : ℂ × ℂ) (hx : x ∈ S) :
      ParentCond T x ∧ ExplicitFiniteGeneratorTubes.radius sign k < ‖x.2‖ ∧
        (0 < jSide j*(x.1.re-jTau j) ∧ jSide j*(x.1.re-jTau j) < T.coordinates.η) := by
    rcases hx with ⟨⟨_,h1,⟨h2,h3⟩,h4⟩,h5⟩
    exact ⟨⟨⟨h1,h3,Or.inl h5⟩,h5⟩,h2,h4⟩
  have hp (x : ℂ × ℂ) (hx : x ∈ S) : f x ∈ PolarHalf (sign k) := by
    obtain ⟨hx1,_,hx2,hx3⟩ := hS x hx
    exact ⟨cone_angles_produced T j x hx1 hx2.le hx3,
      le_trans (le_abs_self _) (cone_polar_bounds T.small T.small.eta_bound j x hx1 hx2.le hx3).2.2⟩
  have hformula (x : ℂ × ℂ) (hx : x ∈ S) :
      pieceMap T.coordinates N x = B ⟨f x,hp x hx⟩ := by
    obtain ⟨hx1,hx2,hx3,hx4⟩ := hS x hx
    obtain ⟨_,h⟩ := pieceMap_cone_formula T.coordinates N j x hx1
      (parent_noncore_depth T.coordinates x hx1 (fun h => (not_le.mpr hx2) h.2)) hx3.le hx4
    exact h
  have himage : pieceMap T.coordinates N '' S = B '' W := by
    ext b
    constructor
    · rintro ⟨x,hx,rfl⟩
      refine ⟨⟨f x,hp x hx⟩,⟨x,hx.1,hef x⟩,(hformula x hx).symm⟩
    · rintro ⟨y,⟨x,hx,hxy⟩,rfl⟩
      have hfy : f x = y.val := (hef x).symm.trans hxy
      have hn : normalRadius+x.1.im ≤ (f x).1.im := cone_normal_ambient_lower _ _ _ _ _
      rw [hfy] at hn
      have hx0 : x.1.im ≤ 0 := by linarith only [hn,y.2.2]
      have hxS : x ∈ S := ⟨hx,hx0⟩
      exact ⟨x,hxS,(hformula x hxS).trans (congrArg B (Subtype.ext hfy))⟩
  refine ⟨S,⟨⟨he,hr.1.1,⟨ha,hr.1.2.1⟩,hpos,hsmall⟩,hr.2⟩,?_,hS⟩
  rw [himage]
  exact (isOpenEmbedding_polarBlock sign (k,j)).isOpenMap W hW

end Poincare4D.ParentCollarLead.PCA2
