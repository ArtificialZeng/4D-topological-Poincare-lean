# CX-RETAINED-COLLAR-HALFSPACE

Exact original-data interfaces:

```lean
theorem exists_original_bottom_retained_halfspace_tube
    (R : OriginalRealization U) (m : ℕ) {D : Set P} {p q : P}
    (T : RegularArcTube D p q) (hD : IsOpen D)
    (h0 : R.bottom_function (T.center 0) = R.inputs.level m)
    (h1 : R.bottom_function (T.center 1) = R.inputs.level m)
    (hanchor0 : bottom (U : Set P) (T.center 0) ∈ retainedSet R m)
    (hanchor1 : bottom (U : Set P) (T.center 1) ∈ retainedSet R m)
    (hcore : ∀ t ∈ Ioo (0 : ℝ) 1,
      bottom (U : Set P) (T.center t) ∉ retainedSet R m)
    (hd0 : deriv (fun t => R.bottom_function (T.center t)) 0 < 0)
    (hd1 : 0 < deriv (fun t => R.bottom_function (T.center t)) 1) :
    ∃ C : CollaredNeatTube T R.bottom_function (R.inputs.level m)
        {x : P | bottom (U : Set P) x ∈ retainedSet R m},
      Nonempty (RetainedHalfspaceChart C R.function (bottom (U : Set P))) ∧
      ∀ v : Metric.closedBall (0 : Fin 3 → ℝ) C.neat.radius,
        bottom (U : Set P) (C.neat.map (⟨0,by constructor <;> norm_num⟩,v)) ∈
          frontier (retainedSet R m) ∧
        bottom (U : Set P) (C.neat.map (⟨1,by constructor <;> norm_num⟩,v)) ∈
          frontier (retainedSet R m) 

theorem exists_original_top_retained_halfspace_tube
    (R : OriginalRealization U) (m : ℕ) {D : Set U} {p q : U}
    (T : RegularArcTube D p q) (hD : IsOpen D)
    (h0 : R.top_function (T.center 0) = R.inputs.level m)
    (h1 : R.top_function (T.center 1) = R.inputs.level m)
    (hanchor0 : top (U : Set P) (T.center 0) ∈ retainedSet R m)
    (hanchor1 : top (U : Set P) (T.center 1) ∈ retainedSet R m)
    (hcore : ∀ t ∈ Ioo (0 : ℝ) 1,
      top (U : Set P) (T.center t) ∉ retainedSet R m)
    (hd0 : deriv (fun t => R.top_function (T.center t)) 0 < 0)
    (hd1 : 0 < deriv (fun t => R.top_function (T.center t)) 1) :
    ∃ C : CollaredNeatTube T R.top_function (R.inputs.level m)
        {x : U | top (U : Set P) x ∈ retainedSet R m},
      Nonempty (RetainedHalfspaceChart C R.function (top (U : Set P))) ∧
      ∀ v : Metric.closedBall (0 : Fin 3 → ℝ) C.neat.radius,
        top (U : Set P) (C.neat.map (⟨0,by constructor <;> norm_num⟩,v)) ∈
          frontier (retainedSet R m) ∧
        top (U : Set P) (C.neat.map (⟨1,by constructor <;> norm_num⟩,v)) ∈
          frontier (retainedSet R m) 
```

Source: Freedman1982 pp440-441, actual physical-end relative1handle attaching geometry. This node supplies whole source-safe boundary halfspaces, not relative trace/cancellation.
