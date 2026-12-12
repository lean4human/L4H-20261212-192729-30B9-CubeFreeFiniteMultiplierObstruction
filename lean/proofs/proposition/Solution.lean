import Target

private noncomputable def selected {m : ℕ} (A : Finset (ZMod m)) (z : ZMod m) : ℕ := by
  classical
  exact if z ∈ A then 1 else 0

private theorem selected_le_one {m : ℕ} (A : Finset (ZMod m)) (z : ZMod m) :
    selected A z ≤ 1 := by
  classical
  by_cases hz : z ∈ A <;> simp [selected, hz]

private theorem selected_eq_one {m : ℕ} {A : Finset (ZMod m)} {z : ZMod m} :
    selected A z = 1 ↔ z ∈ A := by
  classical
  by_cases hz : z ∈ A <;> simp [selected, hz]

private theorem good_sum {m : ℕ} {A : Finset (ZMod m)} {z : ZMod m}
    (h : CubeGoodTriple A z) :
    selected A z + selected A (2 * z) + selected A (3 * z) = 2 := by
  classical
  by_cases h₁ : z ∈ A <;> by_cases h₂ : 2 * z ∈ A <;> by_cases h₃ : 3 * z ∈ A <;>
    simp_all [CubeGoodTriple, selected]

private theorem cube_excluded {m : ℕ} {A : Finset (ZMod m)}
    (hfree : ProjectiveCubeFree A) (x : ZMod m) (a b c : ℕ) :
    ¬ (selected A ((a : ZMod m) * x) = 1 ∧ selected A ((b : ZMod m) * x) = 1 ∧
       selected A ((c : ZMod m) * x) = 1 ∧ selected A (((a + b : ℕ) : ZMod m) * x) = 1 ∧
       selected A (((a + c : ℕ) : ZMod m) * x) = 1 ∧
       selected A (((b + c : ℕ) : ZMod m) * x) = 1 ∧
       selected A (((a + b + c : ℕ) : ZMod m) * x) = 1) := by
  simp only [selected_eq_one, Nat.cast_add, add_mul]
  intro hh
  exact hfree ⟨_, _, _, hh⟩

private def base_multipliers : Finset ℕ := {1, 2, 3, 4, 5, 7, 9}

private theorem two_selected {a b : ℕ} (eq : a + b = 2) (ha : a ≤ 1) (hb : b ≤ 1) :
    a = 1 ∧ b = 1 := by omega

private theorem core_obstruction (f : ℕ → ℕ) (hf : ∀ j, f j ≤ 1)
    (good : ∀ b ∈ base_multipliers, f b + f (2 * b) + f (3 * b) = 2)
    (avoid : ∀ a b c, ¬ (f a = 1 ∧ f b = 1 ∧ f c = 1 ∧ f (a+b) = 1 ∧
      f (a+c) = 1 ∧ f (b+c) = 1 ∧ f (a+b+c) = 1)) (h₁ : f 1 = 1) (h₃ : f 3 = 1) :
    False := by
  have g1 := good 1 (by decide)
  have g2 := good 2 (by decide)
  have g3 := good 3 (by decide)
  have g4 := good 4 (by decide)
  have g5 := good 5 (by decide)
  have g7 := good 7 (by decide)
  have g9 := good 9 (by decide)
  norm_num at g1 g2 g3 g4 g5 g7 g9
  have h2 : f 2 = 0 := by omega
  have eq46 : f 4 + f 6 = 2 := by simpa [h2] using g2
  obtain ⟨h4, h6⟩ := two_selected eq46 (hf 4) (hf 6)
  have h9 : f 9 = 0 := by omega
  have eq18 : f 18 + f 27 = 2 := by simpa [h9] using g9
  have h18 := (two_selected eq18 (hf 18) (hf 27)).1
  have h12 : f 12 = 0 := by
    by_contra hh
    have h := hf 12
    have equals_one : f 12 = 1 := by omega
    apply avoid 6 6 6
    norm_num [h6, equals_one, h18]
  have h8 : f 8 = 1 := by omega
  have h7 : f 7 = 0 := by
    by_contra hh
    have h := hf 7
    have equals_one : f 7 = 1 := by omega
    apply avoid 1 3 3
    norm_num [h₁, h₃, h4, h6, equals_one]
  have eq1421 : f 14 + f 21 = 2 := by simpa [h7] using g7
  obtain ⟨h14, h21⟩ := two_selected eq1421 (hf 14) (hf 21)
  have h10 : f 10 = 0 := by
    by_contra hh
    have h := hf 10
    have equals_one : f 10 = 1 := by omega
    apply avoid 4 4 6
    norm_num [h4, h6, h8, h14, equals_one]
  have eq515 : f 5 + f 15 = 2 := by simpa [h10] using g5
  have h15 := (two_selected eq515 (hf 5) (hf 15)).2
  apply avoid 3 3 15
  norm_num [h₃, h6, h15, h18, h21]

private theorem zero_gap (f : ℕ → ℕ) (hf : ∀ j, f j ≤ 1)
    (good : ∀ b ∈ base_multipliers, f b + f (2 * b) + f (3 * b) = 2)
    (avoid : ∀ a b c, ¬ (f a = 1 ∧ f b = 1 ∧ f c = 1 ∧ f (a+b) = 1 ∧
      f (a+c) = 1 ∧ f (b+c) = 1 ∧ f (a+b+c) = 1)) (h₁ : f 1 = 0) (h₉ : f 9 = 0) :
    False := by
  have g1 := good 1 (by decide)
  have g3 := good 3 (by decide)
  have g4 := good 4 (by decide)
  have g9 := good 9 (by decide)
  norm_num at g1 g3 g4 g9
  have eq23 : f 2 + f 3 = 2 := by simpa [h₁] using g1
  obtain ⟨h2, h3⟩ := two_selected eq23 (hf 2) (hf 3)
  have h6 : f 6 = 1 := by omega
  have eq18 : f 18 + f 27 = 2 := by simpa [h₉] using g9
  have h18 := (two_selected eq18 (hf 18) (hf 27)).1
  have h4 : f 4 = 0 := by
    by_contra hh
    have h := hf 4
    have equals_one : f 4 = 1 := by omega
    apply avoid 2 2 2
    norm_num [h2, h6, equals_one]
  have h12 : f 12 = 0 := by
    by_contra hh
    have h := hf 12
    have equals_one : f 12 = 1 := by omega
    apply avoid 6 6 6
    norm_num [h6, h18, equals_one]
  have := hf 8
  omega

theorem wishpool_solution : wishpool_target_prop := by
  intro m _ A hfree
  rintro ⟨x, hx⟩
  let f (s b : ℕ) := selected A ((b : ZMod m) * ((s : ZMod m) * x))
  have hle (s b) : f s b ≤ 1 := selected_le_one _ _
  have avoid (s a b c : ℕ) :=
    cube_excluded hfree ((s : ZMod m) * x) a b c
  have factored (s b : ℕ) : f s b = f 1 (s*b) := by
    unfold f
    congr 1
    push_cast
    ring
  have good (s : ℕ) (hs : s = 1 ∨ s = 3 ∨ s = 9) :
      ∀ b ∈ base_multipliers, f s b + f s (2*b) + f s (3*b) = 2 := by
    intro b hb
    have hm : s * b ∈ CubeMultiplierSet := by
      rcases hs with rfl | rfl | rfl
      · exact Finset.mem_union_left _ (Finset.mem_union_left _ (by simpa [base_multipliers] using hb))
      · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hb))
      · exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ hb)
    have hg := good_sum (hx (s * b) hm)
    have h1 : f s b = selected A (((s * b : ℕ) : ZMod m) * x) := by
      unfold f
      congr 1
      push_cast
      ring
    have h2 : f s (2*b) = selected A (2 * (((s * b : ℕ) : ZMod m) * x)) := by
      unfold f
      congr 1
      push_cast
      ring
    have h3 : f s (3*b) = selected A (3 * (((s * b : ℕ) : ZMod m) * x)) := by
      unfold f
      congr 1
      push_cast
      ring
    rw [h1, h2, h3]
    exact hg
  have g1 := good 1 (Or.inl rfl) 1 (by decide)
  have g3 := good 1 (Or.inl rfl) 3 (by decide)
  have g9 := good 1 (Or.inl rfl) 9 (by decide)
  norm_num at g1 g3 g9
  by_cases h13 : f 1 1 = 1 ∧ f 1 3 = 1
  · exact core_obstruction (f 1) (hle 1) (good 1 (Or.inl rfl)) (avoid 1) h13.1 h13.2
  by_cases h39 : f 1 3 = 1 ∧ f 1 9 = 1
  · apply core_obstruction (f 3) (hle 3) (good 3 (Or.inr (Or.inl rfl))) (avoid 3)
    · simpa [factored 3 1] using h39.1
    · simpa [factored 3 3] using h39.2
  by_cases h927 : f 1 9 = 1 ∧ f 1 27 = 1
  · apply core_obstruction (f 9) (hle 9) (good 9 (Or.inr (Or.inr rfl))) (avoid 9)
    · simpa [factored 9 1] using h927.1
    · simpa [factored 9 3] using h927.2
  have hbound := fun b => hle 1 b
  by_cases hfirst : f 1 1 = 0
  · have hthird : f 1 9 = 0 := by
      have := hbound 1
      have := hbound 2
      have := hbound 3
      have := hbound 6
      have := hbound 9
      omega
    exact zero_gap (f 1) (hle 1) (good 1 (Or.inl rfl)) (avoid 1) hfirst hthird
  · have hzeros : f 1 3 = 0 ∧ f 1 27 = 0 := by
      have := hbound 1
      have := hbound 3
      have := hbound 6
      have := hbound 9
      have := hbound 27
      omega
    apply zero_gap (f 3) (hle 3) (good 3 (Or.inr (Or.inl rfl))) (avoid 3)
    · simpa [factored 3 1] using hzeros.1
    · simpa [factored 3 9] using hzeros.2
