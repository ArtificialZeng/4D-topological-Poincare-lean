import R4DStatements
theorem t1 {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    (f : C(X,Y)) (g : C(Y,Z)) (x : X) (p : FundamentalGroup X x) :
    FundamentalGroup.map (g.comp f) x p = FundamentalGroup.map g (f x) (FundamentalGroup.map f x p) := by
  obtain ⟨p⟩ := p
  first
  | exact congrArg CategoryTheory.End.mk (Path.Homotopic.Quotient.map_comp (p := p) (f := f) (g := g))
  | (apply CategoryTheory.End.ext; exact Path.Homotopic.Quotient.map_comp (p := p) (f := f) (g := g))
  | (trace_state; fail)
