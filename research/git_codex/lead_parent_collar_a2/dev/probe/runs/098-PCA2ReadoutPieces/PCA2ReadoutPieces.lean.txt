import PCA2ReadoutAngles

/-! Inverses of pinned formulas, without selecting a preimage of the global pieceMap. -/
noncomputable section
set_option autoImplicit false
open Set Topology
namespace Poincare4D.ParentCollarLead.PCA2
open ThreeStageSmoothAtlas
open GlobalSelfPlumbing (normalRadius portRadius Ambient)

def fromCollar (p : (ℝ × ℂ) × ℝ) : ℂ × ℂ := (⟨p.1.1,-p.2⟩,p.1.2)

theorem fromCollar_toCollar (q : ℂ × ℂ) : fromCollar (toCollar q) = q := by
  apply Prod.ext <;> simp [fromCollar,toCollar]

def localPolarReadout (negative : Bool) (x : Ambient) : ℝ × ℝ × ℝ × ℝ :=
  let r := collarRadialInv ‖x.1‖ ‖x.2‖
  (r.2,r.1,argAt (localArgCenter negative) x.1,argAt (localArgCenter negative) x.2)

def localAmbientReadout (negative : Bool) (lam : ℝ → ℝ) (x : Ambient) : ℂ × ℂ :=
  fromCollar (cornerQ negative lam (localPolarReadout negative x))

theorem localPolarReadout_left {n : ℕ} {sign : Fin n → Bool} {k : Fin n}
    (C : PieceParameters sign k) (q : ℂ × ℂ)
    (hq : q ∈ parentSide (ExplicitFiniteGeneratorTubes.radius sign k) C.ε) :
    localPolarReadout (sign k) (collarRealR (sign k) C.lam (toCollar q)) =
      collarCoordR (sign k) C.lam (toCollar q) := by
  let c := collarCoordR (sign k) C.lam (toCollar q)
  have hD : 0 ≤ -q.1.im := neg_nonneg.mpr hq.2
  have hκ : 0 ≤ C.κ := (profile_nonneg C.profile 0).trans (C.profile.2.2.2.2 0)
  have hDlt : -q.1.im < normalRadius := by
    have hh := (neg_le_abs q.1.im).trans_lt hq.1.1
    norm_num [normalRadius]
    linarith [C.fits,C.η_small]
  obtain ⟨h1,h2,_,_,_⟩ := collarRadius_bounds hD c.2.1
  have hr1 : 0 < collarRadius1 c.1 c.2.1 := (sub_pos.mpr hDlt).trans_le h1
  have hr2 : 0 < collarRadius2 c.1 c.2.1 := (sub_pos.mpr hDlt).trans_le h2
  obtain ⟨hw1,hw2⟩ := actual_local_phase_windows C q hq
  have hn1 : ‖(collarRealR (sign k) C.lam (toCollar q)).1‖ = collarRadius1 c.1 c.2.1 := by
    simp only [collarRealR,norm_smul,Real.norm_eq_abs,Circle.norm_coe,mul_one]
    exact abs_of_pos hr1
  have hn2 : ‖(collarRealR (sign k) C.lam (toCollar q)).2‖ = collarRadius2 c.1 c.2.1 := by
    simp only [collarRealR,norm_smul,Real.norm_eq_abs,Circle.norm_coe,mul_one]
    exact abs_of_pos hr2
  have ha1 : argAt (localArgCenter (sign k)) (collarRealR (sign k) C.lam (toCollar q)).1 = c.2.2.1 :=
    argAt_polar hr1 hw1
  have ha2 : argAt (localArgCenter (sign k)) (collarRealR (sign k) C.lam (toCollar q)).2 = c.2.2.2 :=
    argAt_polar hr2 hw2
  unfold localPolarReadout
  rw [hn1,hn2,collarRadialInv_radius,ha1,ha2]

theorem localAmbientReadout_left {n : ℕ} {sign : Fin n → Bool} {k : Fin n}
    (C : PieceParameters sign k) (q : ℂ × ℂ)
    (hq : q ∈ parentSide (ExplicitFiniteGeneratorTubes.radius sign k) C.ε) :
    localAmbientReadout (sign k) C.lam (collarRealR (sign k) C.lam (toCollar q)) = q := by
  unfold localAmbientReadout
  rw [localPolarReadout_left C q hq]
  have hp : toCollar q ∈ slab (1/16) :=
    (Complex.abs_im_le_norm q.2).trans_lt (hq.1.2.1.trans_le C.small)
  rw [cornerQ_left (sign k) C.lam (by norm_num : (0 : ℝ) ≤ 1/4)
    (by norm_num : (1/4 : ℝ)*(1+16*(1/16)) < 1) C.profile.2.2.2.1 (toCollar q) hp]
  exact fromCollar_toCollar q

/-- Injection of the actual local piece, with its full extended transverse disk and both signs. -/
theorem same_local_inj {n : ℕ} {sign : Fin n → Bool} {k : Fin n}
    (C : PieceParameters sign k) (N : ℕ) (q q' : ℂ × ℂ)
    (hq : q ∈ parentSide (ExplicitFiniteGeneratorTubes.radius sign k) C.ε)
    (hq' : q' ∈ parentSide (ExplicitFiniteGeneratorTubes.radius sign k) C.ε)
    (hd : 0 < regDepth C.lam (-q.1.im) q.2) (hd' : 0 < regDepth C.lam (-q'.1.im) q'.2)
    (hlo : C.η ≤ q.1.re) (hhi : q.1.re ≤ 1/2-C.η)
    (hlo' : C.η ≤ q'.1.re) (hhi' : q'.1.re ≤ 1/2-C.η)
    (heq : pieceMap C N q = pieceMap C N q') : q = q' := by
  obtain ⟨h,he⟩ := pieceMap_local_formula C N q hq hd hlo hhi
  obtain ⟨h',he'⟩ := pieceMap_local_formula C N q' hq' hd' hlo' hhi'
  have hs := (FiniteKinkPlumbing.isClosedEmbedding_localInclusion sign k).injective
    (he.symm.trans (heq.trans he'))
  have hr := congrArg (fun p : GlobalSelfPlumbing.LocalPatch (sign k) =>
    ((KinkyPlumbing.closedPlumbingHomeomorph (sign k) (by norm_num : normalRadius ≤ portRadius)) p : Ambient)) hs
  simp only [Homeomorph.apply_symm_apply] at hr
  change collarRealR (sign k) C.lam (toCollar q) = collarRealR (sign k) C.lam (toCollar q') at hr
  have hh := congrArg (localAmbientReadout (sign k) C.lam) hr
  simpa only [localAmbientReadout_left C q hq,localAmbientReadout_left C q' hq'] using hh

/-- Only the certified parent polar box is inverted; this is not an inverse chosen for pieceMap. -/
def conePolarReadout {n : ℕ} {sign : Fin n → Bool} {k : Fin n} {ε₀ : ℝ}
    (T : PreparedTube sign k ε₀) (j : Bool) : (ℂ × ℂ) → ℂ × ℂ :=
  Function.invFunOn (jPolarR2 (sign k) j T.coordinates.lam T.coordinates.η)
    (jBoxR2 j (ExplicitFiniteGeneratorTubes.radius sign k) T.ρ T.coordinates.η ∩ {q | q.1.im ≤ 0})

theorem conePolarReadout_left {n : ℕ} {sign : Fin n → Bool} {k : Fin n} {ε₀ : ℝ}
    (T : PreparedTube sign k ε₀) (j : Bool) (q : ℂ × ℂ)
    (hq : q ∈ jBoxR2 j (ExplicitFiniteGeneratorTubes.radius sign k) T.ρ T.coordinates.η)
    (hp : q.1.im ≤ 0) :
    conePolarReadout T j (jPolarR2 (sign k) j T.coordinates.lam T.coordinates.η q) = q :=
  (T.small.data.good j).2.1.leftInvOn_invFunOn ⟨hq,hp⟩

def coneAmbientReadout {n : ℕ} {sign : Fin n → Bool} {k : Fin n} {ε₀ : ℝ}
    (T : PreparedTube sign k ε₀) (j : Bool) (p : Ambient) : ℂ × ℂ :=
  phaseReduce (conePolarReadout T j (jDiskInv (sign k) (FiniteKinkPorts.center (k,j)) p))

theorem coneAmbientReadout_left {n : ℕ} {sign : Fin n → Bool} {k : Fin n} {ε₀ : ℝ}
    (T : PreparedTube sign k ε₀) (j : Bool) (q : ℂ × ℂ)
    (hq : q ∈ parentSide (ExplicitFiniteGeneratorTubes.radius sign k) T.coordinates.ε)
    (hc : ¬(q.1.im = 0 ∧ ‖q.2‖ ≤ ExplicitFiniteGeneratorTubes.radius sign k))
    (hlo : 0 ≤ jSide j*(q.1.re-jTau j)) (hhi : jSide j*(q.1.re-jTau j) < T.coordinates.η) :
    coneAmbientReadout T j (jDisk (sign k) (FiniteKinkPorts.center (k,j))
      (jPolarR2 (sign k) j T.coordinates.lam T.coordinates.η q)) = phaseReduce q := by
  unfold coneAmbientReadout
  rw [jDiskInv_jDisk (sign k) _ (cone_angles_produced T j q hq hlo hhi)]
  rw [conePolarReadout_left T j q (parent_cone_box T j q hq hc hlo hhi) hq.2]

end Poincare4D.ParentCollarLead.PCA2
