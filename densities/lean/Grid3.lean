import Mathlib

/-!
A periodic set of density 14/27 and maximum degree two in the grid `Z^3`.
-/

open Finset Filter Topology

namespace CT90

/-- `S` has maximum degree at most `n` in `G`: every vertex of `S` has at most `n` neighbours
in `S`. For `n = 2` the set `S` is a pseudosnake. -/
def MaxDeg {V : Type*} (G : SimpleGraph V) (S : Set V) (n : ℕ) : Prop :=
  ∀ x ∈ S, (G.neighborSet x ∩ S).encard ≤ n

/-- The grid `Z^k`: two points are neighbours if they differ by one in exactly one coordinate. -/
def grid (k : ℕ) : SimpleGraph (Fin k → ℤ) where
  Adj x y := ∃ i, (y i = x i + 1 ∨ y i = x i - 1) ∧ ∀ j, j ≠ i → y j = x j
  symm := ⟨fun _ _ ⟨i, h, hj⟩ => ⟨i, by omega, fun j hji => (hj j hji).symm⟩⟩
  loopless := ⟨fun _ ⟨_, h, _⟩ => by omega⟩

/-- The box `[0,T)^k`. -/
def box (k T : ℕ) : Finset (Fin k → ℤ) := Fintype.piFinset fun _ => Finset.Ico (0 : ℤ) T

/-- `S` has density `δ`: the share of the points of the box `[0,T)^k` that lie in `S` tends to
`δ` for `T → ∞`. -/
def HasDensity {k : ℕ} (S : Set (Fin k → ℤ)) (δ : ℝ) : Prop :=
  Tendsto (fun T : ℕ => (((box k T : Set (Fin k → ℤ)) ∩ S).ncard : ℝ) / (T : ℝ) ^ k) atTop (𝓝 δ)

/-! ### Density of periodic sets -/

/-- The integers of `[0,T)` in one residue class modulo `N`. -/
def cnt (N : ℕ) (z : ZMod N) (T : ℕ) : ℕ :=
  ((Finset.Ico (0 : ℤ) T).filter fun x : ℤ => (x : ZMod N) = z).card

theorem cnt_bound (N : ℕ) [NeZero N] (z : ZMod N) (T : ℕ) :
    |(cnt N z T : ℝ) - T / N| ≤ 1 := by
  have hN : 0 < N := Nat.pos_of_ne_zero (NeZero.ne N)
  have hNq : (0 : ℚ) < N := by exact_mod_cast hN
  have h1 : (cnt N z T : ℤ) = max (⌈((T : ℤ) - (z.val : ℤ) : ℚ) / ((N : ℤ) : ℚ)⌉
      - ⌈(((0 : ℤ) : ℚ) - (z.val : ℤ)) / ((N : ℤ) : ℚ)⌉) 0 := by
    have h := Int.Ico_filter_modEq_card (a := 0) (b := (T : ℤ)) (r := (N : ℤ))
      (by exact_mod_cast hN) (z.val : ℤ)
    refine Eq.trans ?_ h
    refine congrArg (fun s : Finset ℤ => (s.card : ℤ)) ?_
    ext x
    rw [Finset.mem_filter, Finset.mem_filter, ← ZMod.intCast_eq_intCast_iff]
    simp
  have key : |(cnt N z T : ℚ) - T / N| ≤ 1 := by
    set A : ℚ := ((T : ℤ) - (z.val : ℤ) : ℚ) / ((N : ℤ) : ℚ) with hA
    set B : ℚ := (((0 : ℤ) : ℚ) - (z.val : ℤ)) / ((N : ℤ) : ℚ) with hB
    have hAB : A - B = T / N := by
      rw [hA, hB]; push_cast; field_simp; ring
    have hT : (0 : ℚ) ≤ T / N := by positivity
    have a1 := Int.le_ceil A
    have a2 := Int.ceil_lt_add_one A
    have b1 := Int.le_ceil B
    have b2 := Int.ceil_lt_add_one B
    have h2 : (cnt N z T : ℚ) = max ((⌈A⌉ : ℚ) - ⌈B⌉) 0 := by
      have := congrArg (Int.cast : ℤ → ℚ) h1
      push_cast at this
      simpa using this
    rw [h2, abs_le]
    constructor
    · have := le_max_left ((⌈A⌉ : ℚ) - ⌈B⌉) 0
      linarith
    · have : max ((⌈A⌉ : ℚ) - ⌈B⌉) 0 ≤ T / N + 1 := max_le (by linarith) (by linarith)
      linarith
  have := (Rat.cast_le (K := ℝ)).mpr key
  push_cast at this
  simpa using this

theorem cnt_tendsto (N : ℕ) [NeZero N] (z : ZMod N) :
    Tendsto (fun T : ℕ => (cnt N z T : ℝ) / T) atTop (𝓝 (1 / N)) := by
  rw [tendsto_iff_dist_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun T => dist_nonneg) ?_
    tendsto_one_div_atTop_nhds_zero_nat
  filter_upwards [eventually_gt_atTop 0] with T hT
  have hT' : (0 : ℝ) < T := by exact_mod_cast hT
  have h := cnt_bound N z T
  rw [Real.dist_eq]
  have e : (cnt N z T : ℝ) / T - 1 / N = ((cnt N z T : ℝ) - T / N) / T := by
    field_simp
  rw [e, abs_div, abs_of_pos hT']
  exact div_le_div_of_nonneg_right h hT'.le

/-- The set of the points whose residues modulo `N` form a member of `A`. -/
def lift (k N : ℕ) (A : Finset (Fin k → ZMod N)) : Set (Fin k → ℤ) :=
  {x | (fun i => (x i : ZMod N)) ∈ A}

/-- A set with period `N` in every coordinate has the density `|A| / N^k`, where `A` is the set of
its residues. -/
theorem periodic_density (k N : ℕ) [NeZero N] (A : Finset (Fin k → ZMod N)) :
    HasDensity (lift k N A) (A.card / (N : ℝ) ^ k) := by
  classical
  have hcount : ∀ T : ℕ, (((box k T : Set (Fin k → ℤ)) ∩ lift k N A).ncard : ℝ)
      = ∑ g ∈ A, ∏ i, (cnt N (g i) T : ℝ) := by
    intro T
    have e : ((box k T : Set (Fin k → ℤ)) ∩ lift k N A)
        = ((box k T).filter fun x => (fun i => (x i : ZMod N)) ∈ A : Finset (Fin k → ℤ)) := by
      ext x; simp [lift]
    rw [e, Set.ncard_coe_finset,
      Finset.card_eq_sum_card_fiberwise (f := fun x i => (x i : ZMod N)) (t := A)
        (fun x hx => by simpa using (Finset.mem_filter.mp (Finset.mem_coe.mp hx)).2)]
    push_cast
    refine Finset.sum_congr rfl fun g hg => ?_
    have e2 : (((box k T).filter fun x => (fun i => (x i : ZMod N)) ∈ A).filter
        fun x => (fun i => (x i : ZMod N)) = g)
        = Fintype.piFinset fun i => (Finset.Ico (0 : ℤ) T).filter fun x : ℤ => (x : ZMod N) = g i := by
      ext x
      simp only [Finset.mem_filter, box, Fintype.mem_piFinset]
      constructor
      · rintro ⟨⟨h1, _⟩, h3⟩ i
        exact ⟨h1 i, congrFun h3 i⟩
      · intro h
        have h3 : (fun i => (x i : ZMod N)) = g := funext fun i => (h i).2
        exact ⟨⟨fun i => (h i).1, h3 ▸ hg⟩, h3⟩
    rw [e2, Fintype.card_piFinset]
    push_cast
    rfl
  unfold HasDensity
  have hfun : (fun T : ℕ => (((box k T : Set (Fin k → ℤ)) ∩ lift k N A).ncard : ℝ) / (T : ℝ) ^ k)
      = fun T : ℕ => ∑ g ∈ A, ∏ i, ((cnt N (g i) T : ℝ) / T) := by
    funext T
    rw [hcount, Finset.sum_div]
    refine Finset.sum_congr rfl fun g _ => ?_
    rw [Finset.prod_div_distrib]
    simp
  rw [hfun]
  have hlim : (A.card / (N : ℝ) ^ k) = ∑ g ∈ A, ∏ _i : Fin k, (1 / (N : ℝ)) := by
    simp [div_eq_mul_inv]
  rw [hlim]
  exact tendsto_finsetSum _ fun g _ => tendsto_finsetProd _ fun i _ => cnt_tendsto N (g i)

/-- Every box with side `N`, at any position, holds exactly `|A|` points of the set. -/
theorem period_count (k N : ℕ) [NeZero N] (A : Finset (Fin k → ZMod N)) (a : Fin k → ℤ) :
    (((Fintype.piFinset fun i => Finset.Ico (a i) (a i + N) : Finset (Fin k → ℤ)) :
      Set (Fin k → ℤ)) ∩ lift k N A).ncard = A.card := by
  classical
  have e : (((Fintype.piFinset fun i => Finset.Ico (a i) (a i + N) : Finset (Fin k → ℤ)) :
      Set (Fin k → ℤ)) ∩ lift k N A)
      = ((Fintype.piFinset fun i => Finset.Ico (a i) (a i + N)).filter
          fun x => (fun i => (x i : ZMod N)) ∈ A : Finset (Fin k → ℤ)) := by
    ext x; simp [lift]
  rw [e, Set.ncard_coe_finset]
  refine Finset.card_bij (fun x _ i => (x i : ZMod N)) ?_ ?_ ?_
  · intro x hx
    exact (Finset.mem_filter.mp hx).2
  · intro x hx y hy hxy
    funext i
    have h1 := Fintype.mem_piFinset.mp (Finset.mem_filter.mp hx).1 i
    have h2 := Fintype.mem_piFinset.mp (Finset.mem_filter.mp hy).1 i
    rw [Finset.mem_Ico] at h1 h2
    have h3 := (ZMod.intCast_eq_intCast_iff _ _ _).mp (congrFun hxy i)
    have h4 : ((N : ℤ)) ∣ x i - y i := h3.symm.dvd
    have h5 : x i - y i = 0 :=
      Int.eq_zero_of_abs_lt_dvd h4 (by rw [abs_lt]; constructor <;> linarith [h1.1, h1.2, h2.1, h2.2])
    linarith
  · intro g hg
    have hc : (fun i => ((a i + ((g i - (a i : ZMod N)).val : ℤ) : ℤ) : ZMod N)) = g := by
      funext i; push_cast; simp
    refine ⟨fun i => a i + ((g i - (a i : ZMod N)).val : ℤ), ?_, hc⟩
    refine Finset.mem_filter.mpr ⟨Fintype.mem_piFinset.mpr fun i => ?_, by rw [hc]; exact hg⟩
    have := ZMod.val_lt (g i - (a i : ZMod N))
    rw [Finset.mem_Ico]
    constructor
    · linarith [Int.natCast_nonneg (g i - (a i : ZMod N)).val]
    · have : ((g i - (a i : ZMod N)).val : ℤ) < N := by exact_mod_cast this
      linarith

/-! ### The set of density 14/27 -/

/-- The 14 residues modulo 27. -/
def A27 : Finset (ZMod 27) := {0, 1, 4, 6, 7, 9, 11, 13, 14, 16, 19, 20, 22, 25}

/-- The six steps of the residue `x + 4y + 10z` between neighbours. -/
def steps : Finset (ZMod 27) := {1, -1, 4, -4, 10, -10}

/-- There are 14 residues and six different steps, and each of the 14 residues has at most two
neighbours among them. -/
theorem residues27 : A27.card = 14 ∧ steps.card = 6 ∧
    ∀ v ∈ A27, (steps.filter fun d => v + d ∈ A27).card ≤ 2 := by
  decide +kernel

/-- The residue of a point. -/
def res (x : Fin 3 → ℤ) : ZMod 27 := ((x 0 + 4 * x 1 + 10 * x 2 : ℤ) : ZMod 27)

/-- The points `(x,y,z)` for which `x + 4y + 10z` has one of the 14 residues modulo 27. -/
def S27 : Set (Fin 3 → ℤ) := {x | res x ∈ A27}

/-- The unit vector, or its negative, that belongs to a step. -/
def unit27 (d : ZMod 27) : Fin 3 → ℤ :=
  if d = 1 then ![1, 0, 0] else if d = -1 then ![-1, 0, 0] else
  if d = 4 then ![0, 1, 0] else if d = -4 then ![0, -1, 0] else
  if d = 10 then ![0, 0, 1] else ![0, 0, -1]

theorem grid3_neighbour {x y : Fin 3 → ℤ} (h : (grid 3).Adj x y) :
    ∃ d ∈ steps, y = x + unit27 d ∧ res y = res x + d := by
  obtain ⟨i, hi, hj⟩ := h
  have fin3 : ∀ j : Fin 3, j = 0 ∨ j = 1 ∨ j = 2 := by decide
  have h0 := hj 0
  have h1 := hj 1
  have h2 := hj 2
  rcases fin3 i with rfl | rfl | rfl
  · have e1 := h1 (by decide)
    have e2 := h2 (by decide)
    rcases hi with hi | hi
    · refine ⟨1, by decide, ?_, ?_⟩
      · rw [show unit27 1 = ![1, 0, 0] by decide]
        ext j; rcases fin3 j with rfl | rfl | rfl <;> simp [hi, e1, e2]
      · simp only [res, hi, e1, e2]; push_cast; ring
    · refine ⟨-1, by decide, ?_, ?_⟩
      · rw [show unit27 (-1) = ![-1, 0, 0] by decide]
        ext j; rcases fin3 j with rfl | rfl | rfl <;> simp [hi, e1, e2, sub_eq_add_neg]
      · simp only [res, hi, e1, e2]; push_cast; ring
  · have e1 := h0 (by decide)
    have e2 := h2 (by decide)
    rcases hi with hi | hi
    · refine ⟨4, by decide, ?_, ?_⟩
      · rw [show unit27 4 = ![0, 1, 0] by decide]
        ext j; rcases fin3 j with rfl | rfl | rfl <;> simp [hi, e1, e2]
      · simp only [res, hi, e1, e2]; push_cast; ring
    · refine ⟨-4, by decide, ?_, ?_⟩
      · rw [show unit27 (-4) = ![0, -1, 0] by decide]
        ext j; rcases fin3 j with rfl | rfl | rfl <;> simp [hi, e1, e2, sub_eq_add_neg]
      · simp only [res, hi, e1, e2]; push_cast; ring
  · have e1 := h0 (by decide)
    have e2 := h1 (by decide)
    rcases hi with hi | hi
    · refine ⟨10, by decide, ?_, ?_⟩
      · rw [show unit27 10 = ![0, 0, 1] by decide]
        ext j; rcases fin3 j with rfl | rfl | rfl <;> simp [hi, e1, e2]
      · simp only [res, hi, e1, e2]; push_cast; ring
    · refine ⟨-10, by decide, ?_, ?_⟩
      · rw [show unit27 (-10) = ![0, 0, -1] by decide]
        ext j; rcases fin3 j with rfl | rfl | rfl <;> simp [hi, e1, e2, sub_eq_add_neg]
      · simp only [res, hi, e1, e2]; push_cast; ring

theorem S27_maxDeg : MaxDeg (grid 3) S27 2 := by
  intro x hx
  set F := (steps.filter fun d => res x + d ∈ A27).image fun d => x + unit27 d with hF
  have hc : F.card ≤ 2 := Finset.card_image_le.trans (residues27.2.2 _ hx)
  have hsub : (grid 3).neighborSet x ∩ S27 ⊆ (F : Set (Fin 3 → ℤ)) := by
    rintro y ⟨hy, hyS⟩
    obtain ⟨d, hd, e1, e2⟩ := grid3_neighbour hy
    refine Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨d, Finset.mem_filter.mpr ⟨hd, ?_⟩, e1.symm⟩)
    rw [← e2]; exact hyS
  calc ((grid 3).neighborSet x ∩ S27).encard ≤ (F : Set (Fin 3 → ℤ)).encard :=
        Set.encard_le_encard hsub
    _ = F.card := Set.encard_coe_eq_coe_finsetCard F
    _ ≤ 2 := by exact_mod_cast hc

/-- The residue vectors of the set `S27`. -/
def R27 : Finset (Fin 3 → ZMod 27) := Finset.univ.filter fun g => g 0 + 4 * g 1 + 10 * g 2 ∈ A27

theorem S27_eq_lift : S27 = lift 3 27 R27 := by
  ext x
  simp only [S27, lift, R27, res, Set.mem_ofPred_eq, Finset.mem_filter, Finset.mem_univ, true_and]
  push_cast
  rfl

theorem R27_card : R27.card = 14 * 27 ^ 2 := by
  have e : R27.card = (A27 ×ˢ (Finset.univ : Finset (ZMod 27 × ZMod 27))).card := by
    refine Finset.card_nbij' (fun g => (g 0 + 4 * g 1 + 10 * g 2, g 1, g 2))
      (fun v => ![v.1 - 4 * v.2.1 - 10 * v.2.2, v.2.1, v.2.2]) ?_ ?_ ?_ ?_
    · intro g hg
      simpa [R27] using hg
    · intro v hv
      have hv' : v.1 ∈ A27 := by simpa using hv
      have e : v.1 - 4 * v.2.1 - 10 * v.2.2 + 4 * v.2.1 + 10 * v.2.2 = v.1 := by ring
      simpa [R27, e] using hv'
    · intro g _
      ext j
      have fin3 : ∀ j : Fin 3, j = 0 ∨ j = 1 ∨ j = 2 := by decide
      rcases fin3 j with rfl | rfl | rfl
      · simp only [Matrix.cons_val_zero]; ring
      · simp
      · simp
    · intro v _
      refine Prod.ext ?_ (Prod.ext ?_ ?_)
      · simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; ring
      · simp
      · simp
  rw [e, Finset.card_product, residues27.1, Finset.card_univ, Fintype.card_prod, ZMod.card]
  norm_num

/-- The lower bound: the set `S27` has maximum degree at most two and density 14/27. Every box with
side 27 holds `14 * 27^2` of its `27^3` points. -/
theorem delta3_lower : MaxDeg (grid 3) S27 2 ∧ HasDensity S27 (14 / 27) ∧
    ∀ a : Fin 3 → ℤ, (((Fintype.piFinset fun i => Finset.Ico (a i) (a i + 27) :
      Finset (Fin 3 → ℤ)) : Set (Fin 3 → ℤ)) ∩ S27).ncard = 14 * 27 ^ 2 := by
  refine ⟨S27_maxDeg, ?_, fun a => ?_⟩
  · rw [S27_eq_lift]
    have h := periodic_density 3 27 R27
    rw [R27_card] at h
    convert h using 1
    norm_num
  · rw [S27_eq_lift, ← R27_card]
    exact period_count 3 27 R27 a

/-- The same bound for finite boxes: for every `ε > 0` and all large `T` the box `[0,T)^3` has a
subset of maximum degree at most two with at least `(14/27 - ε) T^3` points. -/
theorem delta3_lower_boxes (ε : ℝ) (hε : 0 < ε) : ∀ᶠ T : ℕ in atTop,
    ∃ F : Finset (Fin 3 → ℤ), F ⊆ box 3 T ∧ MaxDeg (grid 3) (F : Set (Fin 3 → ℤ)) 2 ∧
      (14 / 27 - ε) * (T : ℝ) ^ 3 ≤ F.card := by
  classical
  have h := delta3_lower.2.1.eventually (lt_mem_nhds (show (14 : ℝ) / 27 - ε < 14 / 27 by linarith))
  filter_upwards [h, eventually_gt_atTop 0] with T hT hT0
  have hT3 : (0 : ℝ) < (T : ℝ) ^ 3 := by positivity
  have e : ((box 3 T : Set (Fin 3 → ℤ)) ∩ S27)
      = ((box 3 T).filter fun x => x ∈ S27 : Finset (Fin 3 → ℤ)) := by
    ext x; simp
  refine ⟨(box 3 T).filter fun x => x ∈ S27, Finset.filter_subset _ _, ?_, ?_⟩
  · intro x hx
    have hx' : x ∈ S27 := (Finset.mem_filter.mp (Finset.mem_coe.mp hx)).2
    refine le_trans (Set.encard_le_encard ?_) (S27_maxDeg x hx')
    exact Set.inter_subset_inter_right _ fun y hy =>
      (Finset.mem_filter.mp (Finset.mem_coe.mp hy)).2
  · rw [e, Set.ncard_coe_finset, lt_div_iff₀ hT3] at hT
    exact hT.le

end CT90

#print axioms CT90.residues27
#print axioms CT90.periodic_density
#print axioms CT90.period_count
#print axioms CT90.delta3_lower
#print axioms CT90.delta3_lower_boxes
