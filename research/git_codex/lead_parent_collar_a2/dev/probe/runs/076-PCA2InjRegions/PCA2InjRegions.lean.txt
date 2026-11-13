import PCA2SmallChoice

/-! Exact disjoint port regions and the obstruction to using whole chart ranges as ordered regions. -/
noncomputable section
set_option autoImplicit false
open Set Metric
namespace Poincare4D.ParentCollarLead
namespace PCA2
open ThreeStageSmoothAtlas
open GlobalSelfPlumbing (normalRadius portRadius Ambient)

/-- The two complete port-disk regions of one patch are disjoint in the block. -/
theorem cdisk_left_ne_right {n : ℕ} (sign : Fin n → Bool) (k : Fin n)
    (p : cReg (k,false)) (p' : cReg (k,true)) : cdisk sign (k,false) p ≠ cdisk sign (k,true) p' := by
  intro heq
  by_cases hp : portRadius ≤ dist (p : Ambient).1 (FiniteKinkPorts.center (k,false))
  · rw [cdisk_out sign (k,false) p hp] at heq
    by_cases hp' : portRadius ≤ dist (p' : Ambient).1 (FiniteKinkPorts.center (k,true))
    · rw [cdisk_out sign (k,true) p' hp'] at heq
      have hs := (FiniteKinkPlumbing.isClosedEmbedding_outsideInclusion sign).injective heq
      have hb := congrArg (fun o : FiniteKinkPorts.Outside n => (o.1 : ℂ)) hs
      have hc : dist (FiniteKinkPorts.center (k,false)) (FiniteKinkPorts.center (k,true)) = 2 := by
        rw [center_eq, center_eq]
        have he : (FiniteKinkGeneratorTubes.blockCenter k+jShift false)-
            (FiniteKinkGeneratorTubes.blockCenter k+jShift true) = (2 : ℂ) := by simp [jShift]; ring
        rw [dist_eq_norm, he]
        norm_num
      have htri := dist_triangle (FiniteKinkPorts.center (k,false)) (p : Ambient).1 (FiniteKinkPorts.center (k,true))
      dsimp only at hb
      rw [hc, dist_comm (FiniteKinkPorts.center (k,false))] at htri
      have hB : dist (p : Ambient).1 (FiniteKinkPorts.center (k,true)) < 1/2 := by rw [hb]; exact p'.2.2.1
      linarith only [htri,p.2.2.1,hB]
    · exact cdisk_in_ne_lower sign (k,true) p' (lt_of_not_ge hp') _ heq.symm
  · by_cases hp' : portRadius ≤ dist (p' : Ambient).1 (FiniteKinkPorts.center (k,true))
    · rw [cdisk_out sign (k,true) p' hp'] at heq
      exact cdisk_in_ne_lower sign (k,false) p (lt_of_not_ge hp) _ heq
    · rw [cdisk_le sign (k,false) p (lt_of_not_ge hp).le,
        cdisk_le sign (k,true) p' (lt_of_not_ge hp').le] at heq
      have hs := (FiniteKinkPlumbing.isClosedEmbedding_localInclusion sign k).injective heq
      have hr := congrArg (fun x => KinkyPlumbing.closedRealization (sign k)
        (by norm_num : normalRadius ≤ portRadius) x) hs
      rw [realization_symm, realization_symm] at hr
      have hn := congrArg (fun x : Ambient => ‖x.1‖) hr
      have hL : ‖(patchCoord sign (k,false) (p : Ambient)).1‖ =
          dist (p : Ambient).1 (FiniteKinkPorts.center (k,false)) := by
        simp [patchCoord, portMap, dist_eq_norm]
      have hR : ‖(patchCoord sign (k,true) (p' : Ambient)).1‖ = ‖(p' : Ambient).2‖ := by
        simp [patchCoord, portMap, KinkyPlumbing.signedSwap_apply, norm_planeTwist]
      rw [hL,hR] at hn
      exact (not_lt.mpr p'.2.2.2) (hn ▸ p.2.1)

/-- The full cReg image overlaps the local chart range strictly inside the port face.
Thus cReg versus the whole local patch cannot be the ordered regions needed for injection. -/
theorem cReg_overlaps_local {n : ℕ} (sign : Fin n → Bool) (k : Fin n) (j : Bool) :
    ∃ p : cReg (k,j), dist (p : Ambient).1 (FiniteKinkPorts.center (k,j)) = 3/16 ∧
      cdisk sign (k,j) p ∈ range (FiniteKinkPlumbing.localInclusion sign k) := by
  let y : ℂ × ℂ := (⟨3/16,1/16⟩,0)
  have hm : jDisk (sign k) (FiniteKinkPorts.center (k,j)) y ∈ cReg (k,j) :=
    disk_mem_of_polar (sign k) j k y (by norm_num [y,normalRadius]) (by norm_num [y]) (by norm_num [y,normalRadius])
  let p : cReg (k,j) := ⟨_,hm⟩
  have hd : dist (p : Ambient).1 (FiniteKinkPorts.center (k,j)) = 3/16 := by
    simp [p, y, jDisk, dist_eq_norm, norm_smul, Real.norm_eq_abs, norm_expI]
  have he := cdisk_le sign (k,j) p (by rw [hd]; norm_num [portRadius])
  exact ⟨p,hd,⟨_,he.symm⟩⟩

/-- The full cReg image also overlaps the outside chart range away from the port face. -/
theorem cReg_overlaps_outside {n : ℕ} (sign : Fin n → Bool) (k : Fin n) (j : Bool) :
    ∃ p : cReg (k,j), dist (p : Ambient).1 (FiniteKinkPorts.center (k,j)) = 3/8 ∧
      cdisk sign (k,j) p ∈ range (FiniteKinkPlumbing.outsideInclusion sign) := by
  let y : ℂ × ℂ := (⟨3/8,1/16⟩,0)
  have hm : jDisk (sign k) (FiniteKinkPorts.center (k,j)) y ∈ cReg (k,j) :=
    disk_mem_of_polar (sign k) j k y (by norm_num [y,normalRadius]) (by norm_num [y]) (by norm_num [y,normalRadius])
  let p : cReg (k,j) := ⟨_,hm⟩
  have hd : dist (p : Ambient).1 (FiniteKinkPorts.center (k,j)) = 3/8 := by
    simp [p, y, jDisk, dist_eq_norm, norm_smul, Real.norm_eq_abs, norm_expI]
  have he := cdisk_out sign (k,j) p (by rw [hd]; norm_num [portRadius])
  exact ⟨p,hd,⟨_,he.symm⟩⟩

end PCA2
end Poincare4D.ParentCollarLead
