import Target

private theorem conjugate_labels {G : Type} [Group G] [Finite G] {X : Set G}
    (z : X → G)
    (hGen : ∀ a ∈ X, ∀ x : X, ∃ y : X, (y : G) = a * x * a⁻¹ ∧ z y = z x)
    (a : G) (ha : a ∈ Subgroup.closure X) :
    ∀ x : X, ∃ y : X, (y : G) = a * x * a⁻¹ ∧ z y = z x := by
  classical
  let Stable (g : G) := ∀ x : X, ∃ y : X, (y : G) = g * x * g⁻¹ ∧ z y = z x
  change Stable a
  refine Subgroup.closure_induction (p := fun g _ => Stable g) ?_ ?_ ?_ ?_ ha
  · exact hGen
  · exact fun x => ⟨x, by simp, rfl⟩
  · intro g h _ _ hg hh x
    obtain ⟨y, hy, hzy⟩ := hh x
    obtain ⟨w, hw, hzw⟩ := hg y
    refine ⟨w, ?_, hzw.trans hzy⟩
    rw [hw, hy]
    group
  · intro g _ hg
    choose f hf hfz using hg
    have hfInj : Function.Injective f := by
      intro x y hxy
      have h : (f x : G) = (f y : G) := congrArg Subtype.val hxy
      rw [hf x, hf y] at h
      exact Subtype.ext (mul_left_cancel (mul_right_cancel h))
    intro x
    obtain ⟨y, hy⟩ := Finite.surjective_of_injective hfInj x
    have h := hf y
    have hz := hfz y
    rw [hy] at h hz
    refine ⟨y, ?_, hz.symm⟩
    calc
      (y : G) = g⁻¹ * (g * y * g⁻¹) * g := by group
      _ = _ := by rw [← h, inv_inv]

/-- The central labels and good involutions in Ma and Zhang's bijection. -/
theorem wishpool_solution : wishpool_target_prop := by
  intro G _ _ X _ hClosed
  let Good := {r : X → X // IsGoodInvolutionOn X r}
  let Label := {z : X → G // IsCentralLabel X z}
  let toLabel : Good → Label := fun r => ⟨fun x => (r.val x : G) * x, by
    have hCenter : ∀ x : X, (r.val x : G) * x ∈ centerOfGenerated X := by
      intro x
      refine ⟨(Subgroup.closure X).mul_mem (Subgroup.subset_closure (r.val x).property)
        (Subgroup.subset_closure x.property), ?_⟩
      intro h hh
      have hSubset : X ⊆ Subgroup.centralizer ({(r.val x : G) * x} : Set G) := by
        intro y hy
        let w : X := ⟨x * y * (x : G)⁻¹, hClosed x x.property y hy⟩
        have hInv := r.property.2.2 x w
        change (r.val x : G) * (x * y * (x : G)⁻¹) * (r.val x : G)⁻¹ =
          (x : G)⁻¹ * (x * y * (x : G)⁻¹) * x at hInv
        have hConj : ((r.val x : G) * x) * y * ((r.val x : G) * x)⁻¹ = y := by
          calc
            _ = (r.val x : G) * (x * y * (x : G)⁻¹) * (r.val x : G)⁻¹ := by group
            _ = _ := hInv.trans (by group)
        apply Subgroup.mem_centralizer_singleton_iff.mpr
        calc
          y * ((r.val x : G) * x) =
              (((r.val x : G) * x) * y * ((r.val x : G) * x)⁻¹) *
                ((r.val x : G) * x) := by rw [hConj]
          _ = _ := by group
      exact (Subgroup.mem_centralizer_singleton_iff.mp ((Subgroup.closure_le _).mpr hSubset hh)).symm
    refine ⟨hCenter, ?_, ?_, ?_⟩
    · intro x y
      rintro ⟨a, ha, hy⟩
      let z : X → G := fun v => (r.val v : G) * v
      have hGen : ∀ a ∈ X, ∀ x : X, ∃ y : X, (y : G) = a * x * a⁻¹ ∧ z y = z x := by
        intro a ha x
        let y : X := ⟨a * x * a⁻¹, hClosed a ha x x.property⟩
        have hComm := (hCenter x).2 a (Subgroup.subset_closure ha)
        have hMap := r.property.2.1 ⟨a, ha⟩ x y rfl
        refine ⟨y, rfl, ?_⟩
        change (r.val y : G) * (a * x * a⁻¹) = z x
        calc
          _ = (a * (r.val x : G) * a⁻¹) * (a * x * a⁻¹) := by rw [hMap]
          _ = a * z x * a⁻¹ := by dsimp [z]; group
          _ = z x := by rw [← hComm]; simp [z]
      obtain ⟨w, hw, hzw⟩ := conjugate_labels z hGen a ha x
      have heq : w = y := Subtype.ext (hw.trans hy.symm)
      exact hzw.symm.trans (congrArg z heq)
    · intro x
      simpa only [mul_inv_cancel_right] using (r.val x).property
    · intro x w hw
      have heq : w = r.val x := Subtype.ext (by simpa using hw)
      subst w
      change (r.val (r.val x) : G) * (r.val x : G) = (r.val x : G) * (x : G)
      rw [r.property.1 x]
      apply mul_right_cancel (b := (x : G))
      simpa only [mul_assoc] using
        ((hCenter x).2 x (Subgroup.subset_closure x.property)).symm⟩
  let toGood : Label → Good := fun z => ⟨fun x => ⟨z.val x * (x : G)⁻¹, z.property.2.2.1 x⟩, by
    let r : X → X := fun x => ⟨z.val x * (x : G)⁻¹, z.property.2.2.1 x⟩
    have hLabel : ∀ x, z.val (r x) = z.val x := fun x => z.property.2.2.2 x (r x) rfl
    have hCenter : ∀ x (y : X), z.val x * (y : G) = (y : G) * z.val x :=
      fun x y => (z.property.1 x).2 y (Subgroup.subset_closure y.property)
    change IsGoodInvolutionOn X r
    refine ⟨?_, ?_, ?_⟩
    · intro x
      apply Subtype.ext
      change z.val (r x) * (z.val x * (x : G)⁻¹)⁻¹ = (x : G)
      rw [hLabel, mul_inv_rev, inv_inv, ← mul_assoc, hCenter x x]
      group
    · intro x y w hw
      have hConst := z.property.2.1 y w ⟨x, Subgroup.subset_closure x.property, hw⟩
      change z.val w * (w : G)⁻¹ = x * (z.val y * (y : G)⁻¹) * (x : G)⁻¹
      rw [← hConst, hw]
      calc
        _ = (z.val y * x) * (y : G)⁻¹ * (x : G)⁻¹ := by group
        _ = _ := by rw [hCenter y x]; group
    · intro x y
      change (z.val x * (x : G)⁻¹) * y * (z.val x * (x : G)⁻¹)⁻¹ = (x : G)⁻¹ * y * x
      have hxInv : z.val x * (x : G)⁻¹ = (x : G)⁻¹ * z.val x := (Commute.inv_right (hCenter x x))
      calc
        _ = ((x : G)⁻¹ * z.val x) * y * ((x : G)⁻¹ * z.val x)⁻¹ := by rw [hxInv]
        _ = (x : G)⁻¹ * (z.val x * y) * (z.val x)⁻¹ * x := by group
        _ = _ := by rw [hCenter x y]; group⟩
  refine ⟨{ toFun := toLabel, invFun := toGood, left_inv := ?_, right_inv := ?_ }, ?_⟩
  · intro r
    apply Subtype.ext
    funext x
    apply Subtype.ext
    change (r.val x : G) * x * (x : G)⁻¹ = (r.val x : G)
    group
  · intro z
    apply Subtype.ext
    funext x
    change z.val x * (x : G)⁻¹ * x = z.val x
    group
  · intro r x
    change (r.val x : G) = (r.val x : G) * x * (x : G)⁻¹
    group
