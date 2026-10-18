import CapFreeBoundary
import BidiskMeridianFilling

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace Poincare4D.CassonCapFreeBoundary
open Set Metric Topology Function
open CassonDesignRealization.ArbitraryFinite CassonDesignRealization.ArbitraryTree
open GlobalSelfPlumbing

private theorem exists_scaled_bidisk_filling {R r : ℝ} (hR : 0 < R) (hr : 0 < r)
    (F : C(closedBall (0 : ℂ) R,closedBall (0 : ℂ) R × closedBall (0 : ℂ) r))
    (G : C(UnitDisk,closedBall (0 : ℂ) R × closedBall (0 : ℂ) r))
    (hFb : ∀ z : sphere (0 : ℂ) R,
      F ⟨z,sphere_subset_closedBall z.property⟩ =
        (⟨z,sphere_subset_closedBall z.property⟩,⟨0,by simp [hr.le]⟩))
    (hFi : ∀ z, ‖((F z).2 : ℂ)‖ < r)
    (hGi : ∀ w, ‖((G w).1 : ℂ)‖ < R)
    (hGb : ∀ w : sphere (0 : ℂ) 1,
      ‖((G ⟨w,sphere_subset_closedBall w.property⟩).2 : ℂ)‖ = r)
    (hd : Disjoint (range F) (range G)) :
    ∃ Δ : C(UnitDisk,ball (0 : ℂ) R × sphere (0 : ℂ) r),
      ∀ w : sphere (0 : ℂ) 1,
        (((Δ ⟨w,sphere_subset_closedBall w.property⟩).1 : ℂ),
          ((Δ ⟨w,sphere_subset_closedBall w.property⟩).2 : ℂ)) =
        (((G ⟨w,sphere_subset_closedBall w.property⟩).1 : ℂ),
          ((G ⟨w,sphere_subset_closedBall w.property⟩).2 : ℂ)) := by
  let e := (BoundaryTubeMarking.diskScale R 1 hR zero_lt_one).prodCongr
    (BoundaryTubeMarking.diskScale r 1 hr zero_lt_one)
  let b := BoundaryTubeMarking.diskScale 1 R zero_lt_one hR
  let f : C(UnitDisk,UnitDisk × UnitDisk) :=
    (⟨e,e.continuous⟩ : C(_,_)).comp (F.comp (⟨b,b.continuous⟩ : C(_,_)))
  let g : C(UnitDisk,UnitDisk × UnitDisk) := (⟨e,e.continuous⟩ : C(_,_)).comp G
  have hfb (z : sphere (0 : ℂ) 1) :
      f ⟨z,sphere_subset_closedBall z.property⟩ =
        (⟨z,sphere_subset_closedBall z.property⟩,⟨0,by simp⟩) := by
    let zR : sphere (0 : ℂ) R := ⟨R • (z : ℂ),by
      rw [mem_sphere_zero_iff_norm,norm_smul,Real.norm_eq_abs,abs_of_pos hR,
        norm_eq_of_mem_sphere z,mul_one]⟩
    have hh := hFb zR
    change e (F (b ⟨z,sphere_subset_closedBall z.property⟩)) = _
    have hb : b ⟨z,sphere_subset_closedBall z.property⟩ =
        ⟨zR,sphere_subset_closedBall zR.property⟩ := by
      apply Subtype.ext
      change (R/1) • (z : ℂ) = R • (z : ℂ)
      rw [div_one]
    rw [hb,hh]
    apply Prod.ext <;> apply Subtype.ext
    · change (1/R) • (R • (z : ℂ)) = _
      rw [smul_smul,one_div,inv_mul_cancel₀ hR.ne',one_smul]
    · change (1/r) • (0 : ℂ) = 0
      exact smul_zero _
  have hfi (z : UnitDisk) : ‖((f z).2 : ℂ)‖ < 1 := by
    change ‖(1/r) • ((F (b z)).2 : ℂ)‖ < 1
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (div_pos zero_lt_one hr)]
    simpa only [one_div,div_eq_mul_inv,mul_comm,mul_one] using (div_lt_one hr).mpr (hFi (b z))
  have hgi (z : UnitDisk) : ‖((g z).1 : ℂ)‖ < 1 := by
    change ‖(1/R) • ((G z).1 : ℂ)‖ < 1
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (div_pos zero_lt_one hR)]
    simpa only [one_div,div_eq_mul_inv,mul_comm,mul_one] using (div_lt_one hR).mpr (hGi z)
  have hgb (z : sphere (0 : ℂ) 1) :
      ‖((g ⟨z,sphere_subset_closedBall z.property⟩).2 : ℂ)‖ = 1 := by
    change ‖(1/r) • ((G ⟨z,sphere_subset_closedBall z.property⟩).2 : ℂ)‖ = 1
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (div_pos zero_lt_one hr),hGb,
      one_div,inv_mul_cancel₀ hr.ne']
  have hdis : Disjoint (range f) (range g) := by
    rw [disjoint_left]
    rintro _ ⟨a,rfl⟩ ⟨b',hb'⟩
    have he : G b' = F (b a) := e.injective hb'
    exact disjoint_left.mp hd ⟨b a,rfl⟩ ⟨b',he⟩
  obtain ⟨d,hd⟩ := exists_bidisk_meridian_filling f g hfb hfi hgi hgb hdis
  have hbase (z : UnitDisk) : R • ((d z).1 : ℂ) ∈ ball (0 : ℂ) R := by
    rw [mem_ball_zero_iff,norm_smul,Real.norm_eq_abs,abs_of_pos hR]
    simpa only [mul_one] using (mul_lt_mul_of_pos_left
      (mem_ball_zero_iff.mp (d z).1.property) hR)
  have hnormal (z : UnitDisk) : r • ((d z).2 : ℂ) ∈ sphere (0 : ℂ) r := by
    rw [mem_sphere_zero_iff_norm,norm_smul,Real.norm_eq_abs,abs_of_pos hr,
      mem_sphere_zero_iff_norm.mp (d z).2.property,mul_one]
  let Δ : C(UnitDisk,ball (0 : ℂ) R × sphere (0 : ℂ) r) :=
    ⟨fun z => (⟨R • ((d z).1 : ℂ),hbase z⟩,
      ⟨r • ((d z).2 : ℂ),hnormal z⟩),
      (((continuous_subtype_val.comp d.continuous.fst).const_smul R).subtype_mk hbase).prodMk
        (((continuous_subtype_val.comp d.continuous.snd).const_smul r).subtype_mk hnormal)⟩
  refine ⟨Δ,?_⟩
  intro z
  have hh := hd z
  have hh1 := congrArg Prod.fst hh
  have hh2 := congrArg Prod.snd hh
  change ((d ⟨z,sphere_subset_closedBall z.property⟩).1 : ℂ) =
    ((g ⟨z,sphere_subset_closedBall z.property⟩).1 : ℂ) at hh1
  change ((d ⟨z,sphere_subset_closedBall z.property⟩).2 : ℂ) =
    ((g ⟨z,sphere_subset_closedBall z.property⟩).2 : ℂ) at hh2
  apply Prod.ext
  · change R • ((d ⟨z,sphere_subset_closedBall z.property⟩).1 : ℂ) = _
    rw [hh1]
    change R • ((1/R) • ((G ⟨z,sphere_subset_closedBall z.property⟩).1 : ℂ)) = _
    rw [smul_smul,one_div,mul_inv_cancel₀ hR.ne',one_smul]
  · change r • ((d ⟨z,sphere_subset_closedBall z.property⟩).2 : ℂ) = _
    rw [hh2]
    change r • ((1/r) • ((G ⟨z,sphere_subset_closedBall z.property⟩).2 : ℂ)) = _
    rw [smul_smul,one_div,mul_inv_cancel₀ hr.ne',one_smul]

/-- The SAME actual cap meridian has an actual continuous filling in the
ORIGINAL open free boundary solid torus. Neither a filling nor a winding-zero
or Whitehead certificate is an input. -/
theorem exists_actual_cap_meridian_filling {n : ℕ} (sign : Fin n → Bool)
    (k : Fin n) (q : ℕ) :
    ∃ Δ : C(UnitDisk,OpenFreeFace n),
      ∀ θ : sphere (0 : ℂ) 1,
        freeFaceInclusion n (Δ ⟨θ,sphere_subset_closedBall θ.property⟩) =
          capCoCore sign k q ⟨θ,sphere_subset_closedBall θ.property⟩ := by
  obtain ⟨F,hFb,hFi,hd⟩ := exists_separated_parent_disk sign k q
  have hGb (w : sphere (0 : ℂ) 1) :
      ‖((capCoCore sign k q ⟨w,sphere_subset_closedBall w.property⟩).2 : ℂ)‖ = normalRadius := by
    apply (cap_free_boundary_iff sign k q _).mpr
    change ‖normalRadius • (w : ℂ)‖ = normalRadius
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (by norm_num [normalRadius] : 0 < normalRadius),
      norm_eq_of_mem_sphere w,mul_one]
  obtain ⟨Δ,hΔ⟩ := exists_scaled_bidisk_filling (FiniteKinkPorts.outerRadius_pos n)
    (by norm_num [normalRadius] : 0 < normalRadius) F (capCoCore sign k q) hFb hFi
    (fun z => cap_first_norm_lt sign k q _) hGb hd
  refine ⟨Δ,?_⟩
  intro θ
  have hh := hΔ θ
  exact Prod.ext (Subtype.ext (congrArg Prod.fst hh)) (Subtype.ext (congrArg Prod.snd hh))

/-- Nonempty single-kink calibration, for BOTH actual signs. -/
theorem exists_single_kink_meridian_filling (negative : Bool) :
    ∃ Δ : C(UnitDisk,OpenFreeFace 1),
      ∀ θ : sphere (0 : ℂ) 1,
        freeFaceInclusion 1 (Δ ⟨θ,sphere_subset_closedBall θ.property⟩) =
          capCoCore (fun _ : Fin 1 => negative) 0 0 ⟨θ,sphere_subset_closedBall θ.property⟩ :=
  exists_actual_cap_meridian_filling (fun _ : Fin 1 => negative) 0 0

end Poincare4D.CassonCapFreeBoundary
