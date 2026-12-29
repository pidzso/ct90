import Mathlib

/-!
Four dimensions: the arithmetic of the upper bound `66/131` and of the bounds for five leapers, the
kernel of the map from `Z^4` to the plane of a leaper, a periodic set of density `289/576` and
maximum degree two in the grid `Z^4`, and a set of maximum degree two with nine points in exactly
one unit cube.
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

/-! ### Exchanging the colours -/

/-- `(-1)^z`. -/
def sgn (z : ℤ) : ℤ := if Even z then 1 else -1

theorem sgn_cases (z : ℤ) : sgn z = 1 ∨ sgn z = -1 := by
  unfold sgn; split_ifs <;> simp

theorem sgn_add (a b : ℤ) : sgn (a + b) = sgn a * sgn b := by
  unfold sgn
  by_cases ha : Even a <;> by_cases hb : Even b <;> simp [Int.even_add, ha, hb]

theorem sgn_of_odd {a b : ℤ} (h : Odd (b - a)) : sgn b = -sgn a := by
  have h' : ¬ (Even b ↔ Even a) := by
    rw [← Int.even_sub, Int.not_even_iff_odd]; exact h
  unfold sgn
  by_cases ha : Even a <;> by_cases hb : Even b
  · exact absurd (iff_of_true hb ha) h'
  · simp [ha, hb]
  · simp [ha, hb]
  · exact absurd (iff_of_false hb ha) h'

theorem sgn_sum {ι : Type*} (t : Finset ι) (f : ι → ℤ) :
    sgn (∑ i ∈ t, f i) = ∏ i ∈ t, sgn (f i) := by
  classical
  induction t using Finset.induction_on with
  | empty => simp [sgn]
  | insert a t ha ih => rw [Finset.sum_insert ha, Finset.prod_insert ha, sgn_add, ih]

/-- The colour class `s = 1` with the two colours exchanged on `C`. -/
def exchange {V : Type*} (s : V → ℤ) (C : Set V) : Set V :=
  {x | (x ∉ C ∧ s x = 1) ∨ (x ∈ C ∧ s x = -1)}

/-- The exchange lemma for an arbitrary graph with a proper two-colouring `s`. -/
theorem sides_lemma_graph {V : Type*} (G : SimpleGraph V) (s : V → ℤ)
    (hs : ∀ x y, G.Adj x y → s y = -s x) (C : Set V) (n : ℕ)
    (h1 : ∀ x ∈ C, (G.neighborSet x \ C).encard ≤ n)
    (h2 : ∀ x, x ∉ C → (G.neighborSet x ∩ C).encard ≤ n) :
    MaxDeg G (exchange s C) n := by
  intro x hx
  by_cases hC : x ∈ C
  · refine le_trans (Set.encard_le_encard ?_) (h1 x hC)
    rintro y ⟨hy, hyS⟩
    refine ⟨hy, fun hyC => ?_⟩
    have e := hs x y hy
    rcases hx with hx | hx
    · exact hx.1 hC
    · rcases hyS with hyS | hyS
      · exact hyS.1 hyC
      · have := hx.2; have := hyS.2; omega
  · refine le_trans (Set.encard_le_encard ?_) (h2 x hC)
    rintro y ⟨hy, hyS⟩
    refine ⟨hy, ?_⟩
    by_contra hyC
    have e := hs x y hy
    rcases hx with hx | hx
    · rcases hyS with hyS | hyS
      · have := hx.2; have := hyS.2; omega
      · exact hyC hyS.1
    · exact hC hx.1

/-- The number of points of the exchanged set in a finite set `B`. -/
theorem exchange_count {V : Type*} (s : V → ℤ) (hs : ∀ x, s x = 1 ∨ s x = -1) (C : Set V)
    (B : Finset V) :
    2 * (((B : Set V) ∩ exchange s C).ncard : ℤ)
      = B.card + ∑ x ∈ B, s x - 2 * ∑ x ∈ B, s x * C.indicator 1 x := by
  classical
  have e : ((B : Set V) ∩ exchange s C) = (B.filter fun x => x ∈ exchange s C : Finset V) := by
    ext x; simp
  rw [e, Set.ncard_coe_finset, Finset.card_filter, Finset.card_eq_sum_ones]
  push_cast
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun x _ => ?_
  by_cases hC : x ∈ C <;> rcases hs x with h | h <;> simp [exchange, hC, h]

/-- The parity sign `(-1)^(x_1 + ... + x_k)`. -/
def paritySign {k : ℕ} (x : Fin k → ℤ) : ℤ := sgn (∑ i, x i)

theorem paritySign_adj {k : ℕ} (x y : Fin k → ℤ) (h : (grid k).Adj x y) :
    paritySign y = -paritySign x := by
  obtain ⟨i, hi, hj⟩ := h
  refine sgn_of_odd ?_
  rw [← Finset.sum_sub_distrib,
    Finset.sum_eq_single i (fun j _ hji => by rw [hj j hji]; ring) (by simp)]
  rcases hi with hi | hi <;> rw [hi]
  · exact ⟨0, by ring⟩
  · exact ⟨-1, by ring⟩

theorem parity_aux {p q α β b n : ℤ} (ho : Odd (p + q)) (h1 : p * β - q * α = 2 * b)
    (h2 : p * α - q * β = 2 * n) : Even α ∧ Even β := by
  have e1 : Even (p * β - q * α) := ⟨b, by linarith⟩
  have e2 : Even (p * α - q * β) := ⟨n, by linarith⟩
  have ho' : ¬ Even (p + q) := Int.not_even_iff_odd.mpr ho
  rw [Int.even_sub, Int.even_mul, Int.even_mul] at e1 e2
  rw [Int.even_add] at ho'
  tauto

theorem small_cases {a : ℤ} (h : |a| ≤ 1) : a ∈ Finset.Icc (-1 : ℤ) 1 :=
  Finset.mem_Icc.mpr (abs_le.mp h)

theorem sgn_even_mul (x y : ℤ) : sgn (x + 2 * y) = sgn x := by
  have h : sgn (2 * y) = 1 := by simp [sgn]
  rw [sgn_add, h, mul_one]

/-! ### The arithmetic of the upper bound for `Δ_4(2)` and of the bounds for five leapers

`δ` is the density of a periodic pseudosnake of `Z^4`, `ν` the density of the unit cubes with nine
points and `ε` the mean deficit. The hypotheses `h1` and `h2` are the equation `16 δ - 8 = ν - ε`
and the inequality `δ ≥ (33/4) ν - ε` of the paper; they are not proved here. -/

/-- The first statement of the lemma: if `ν ≤ λ ε` with `λ ≥ 1`, then
`δ ≤ (66 λ - 8) / (131 λ - 15)`. -/
theorem lambda_bound (δ ν ε lam : ℝ) (h1 : 16 * δ - 8 = ν - ε) (h2 : 33 / 4 * ν - ε ≤ δ)
    (hl : 1 ≤ lam) (h3 : ν ≤ lam * ε) : δ ≤ (66 * lam - 8) / (131 * lam - 15) := by
  have e1 : (lam - 1) * (33 / 4 * ν - ε) ≤ (lam - 1) * δ :=
    mul_le_mul_of_nonneg_left h2 (by linarith)
  have e2 : lam * (16 * δ - 8) = lam * (ν - ε) := by rw [h1]
  have hpos : (0 : ℝ) < 131 * lam - 15 := by linarith
  rw [le_div_iff₀ hpos]
  nlinarith [e1, e2, h1, h3]

/-- The second statement of the lemma: if `ε ≥ 0`, then `δ ≤ 66/131`. -/
theorem lambda_bound_all (δ ν ε : ℝ) (h1 : 16 * δ - 8 = ν - ε) (h2 : 33 / 4 * ν - ε ≤ δ)
    (hε : 0 ≤ ε) : δ ≤ 66 / 131 := by
  linarith

/-- The bound `(66 λ - 8) / (131 λ - 15)` is smaller than `66/131` and increases with `λ`. -/
theorem lambda_value (lam mu : ℝ) (hl : 1 ≤ lam) (h : lam < mu) :
    (66 * lam - 8) / (131 * lam - 15) < 66 / 131 ∧
    (66 * lam - 8) / (131 * lam - 15) < (66 * mu - 8) / (131 * mu - 15) := by
  have h1 : (0 : ℝ) < 131 * lam - 15 := by linarith
  have h2 : (0 : ℝ) < 131 * mu - 15 := by linarith
  constructor
  · rw [div_lt_iff₀ h1]
    linarith
  · rw [div_lt_iff₀ h1, div_mul_eq_mul_div, lt_div_iff₀ h2]
    nlinarith [h]

/-- The values of the table of the five leapers: `λ` is the integer part of `|Ω| / 8`, the bound
is `(66 λ - 8) / (131 λ - 15)`, and it is smaller than `66/131`. -/
theorem table3_values :
    (441 / 8 = 55 ∧ 853 / 8 = 106 ∧ 1577 / 8 = 197 ∧ 2257 / 8 = 282 ∧ 6761 / 8 = 845) ∧
    ((66 * 55 - 8 : ℝ) / (131 * 55 - 15) = 1811 / 3595 ∧
      (66 * 106 - 8 : ℝ) / (131 * 106 - 15) = 6988 / 13871 ∧
      (66 * 197 - 8 : ℝ) / (131 * 197 - 15) = 6497 / 12896 ∧
      (66 * 282 - 8 : ℝ) / (131 * 282 - 15) = 18604 / 36927 ∧
      (66 * 845 - 8 : ℝ) / (131 * 845 - 15) = 27881 / 55340) ∧
    ((1811 / 3595 : ℝ) < 66 / 131 ∧ (6988 / 13871 : ℝ) < 66 / 131 ∧
      (6497 / 12896 : ℝ) < 66 / 131 ∧ (18604 / 36927 : ℝ) < 66 / 131 ∧
      (27881 / 55340 : ℝ) < 66 / 131) := by
  refine ⟨by decide, ?_, ?_⟩ <;> norm_num

/-- The bounds of the table of the five leapers, from the two relations between `δ`, `ν`, `ε` and
from `ν ≤ λ ε`. -/
theorem table3_bounds (δ ν ε : ℝ) (h1 : 16 * δ - 8 = ν - ε) (h2 : 33 / 4 * ν - ε ≤ δ) :
    (ν ≤ 55 * ε → δ ≤ 1811 / 3595) ∧ (ν ≤ 106 * ε → δ ≤ 6988 / 13871) ∧
    (ν ≤ 197 * ε → δ ≤ 6497 / 12896) ∧ (ν ≤ 282 * ε → δ ≤ 18604 / 36927) ∧
    (ν ≤ 845 * ε → δ ≤ 27881 / 55340) := by
  obtain ⟨-, ⟨v1, v2, v3, v4, v5⟩, -⟩ := table3_values
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩
  · rw [← v1]; exact lambda_bound δ ν ε 55 h1 h2 (by norm_num) h
  · rw [← v2]; exact lambda_bound δ ν ε 106 h1 h2 (by norm_num) h
  · rw [← v3]; exact lambda_bound δ ν ε 197 h1 h2 (by norm_num) h
  · rw [← v4]; exact lambda_bound δ ν ε 282 h1 h2 (by norm_num) h
  · rw [← v5]; exact lambda_bound δ ν ε 845 h1 h2 (by norm_num) h

/-! ### The kernel of the map `π`

`π (x) = x1 (p,q) + x2 (q,p) + x3 (-p,q) + x4 (-q,p)`. -/

/-- The kernel of `π` consists of the vectors `i u + j w` with `u = (q,-p,-q,p)` and
`w = (p,-q,p,-q)`. -/
theorem leaper_kernel (p q : ℤ) (hp : p ≠ 0) (hq : q ≠ 0) (hc : IsCoprime p q) (ho : Odd (p + q))
    (x1 x2 x3 x4 : ℤ) :
    (x1 * p + x2 * q + x3 * (-p) + x4 * (-q) = 0 ∧ x1 * q + x2 * p + x3 * q + x4 * p = 0) ↔
      ∃ i j : ℤ, x1 = i * q + j * p ∧ x2 = i * (-p) + j * (-q) ∧ x3 = i * (-q) + j * p ∧
        x4 = i * p + j * (-q) := by
  constructor
  · rintro ⟨h1, h2⟩
    obtain ⟨a, ha⟩ : q ∣ x1 - x3 := hc.symm.dvd_of_dvd_mul_left ⟨x4 - x2, by linarith⟩
    obtain ⟨b, hb⟩ : p ∣ x1 + x3 := hc.dvd_of_dvd_mul_left ⟨-(x2 + x4), by linarith⟩
    have h3 : x2 - x4 = -(p * a) := by
      have : q * (x2 - x4 + p * a) = 0 := by linear_combination h1 - p * ha
      rcases mul_eq_zero.mp this with h | h
      · exact absurd h hq
      · linarith
    have h4 : x2 + x4 = -(q * b) := by
      have : p * (x2 + x4 + q * b) = 0 := by linear_combination h2 - q * hb
      rcases mul_eq_zero.mp this with h | h
      · exact absurd h hp
      · linarith
    obtain ⟨⟨i, hi⟩, ⟨j, hj⟩⟩ := parity_aux ho (α := -a) (β := b) (b := x1) (n := x2)
      (by linarith) (by linarith)
    have ha' : a = -(i + i) := by linarith
    rw [ha'] at ha h3
    rw [hj] at hb h4
    refine ⟨-i, j, ?_, ?_, ?_, ?_⟩ <;> linarith
  · rintro ⟨i, j, rfl, rfl, rfl, rfl⟩
    constructor <;> ring

/-- The map `π` is onto `Z^2`. -/
theorem leaper_onto (p q : ℤ) (hc : IsCoprime p q) (ho : Odd (p + q)) (a b : ℤ) :
    ∃ x1 x2 x3 x4 : ℤ, x1 * p + x2 * q + x3 * (-p) + x4 * (-q) = a ∧
      x1 * q + x2 * p + x3 * q + x4 * p = b := by
  obtain ⟨s, t, hst⟩ := hc
  obtain ⟨k, hk⟩ := ho
  rcases Int.even_or_odd p with ⟨P, hP⟩ | ⟨P, hP⟩
  · have hq : q = 2 * (k - P) + 1 := by linarith
    subst hP hq
    refine ⟨b + (-(a * (k - P)) - b * P) * s + (-(a * P) - b * (k - P)) * t,
      a + (-(a * (k - P)) - b * P) * t + (-(a * P) - b * (k - P)) * s,
      -((-(a * (k - P)) - b * P) * s) + (-(a * P) - b * (k - P)) * t,
      -((-(a * (k - P)) - b * P) * t) + (-(a * P) - b * (k - P)) * s, ?_, ?_⟩
    · linear_combination (2 * (-(a * (k - P)) - b * P)) * hst
    · linear_combination (2 * (-(a * P) - b * (k - P))) * hst
  · have hq : q = 2 * (k - P) := by linarith
    subst hP hq
    refine ⟨a + (-(a * P) - b * (k - P)) * s + (-(a * (k - P)) - b * P) * t,
      b + (-(a * P) - b * (k - P)) * t + (-(a * (k - P)) - b * P) * s,
      -((-(a * P) - b * (k - P)) * s) + (-(a * (k - P)) - b * P) * t,
      -((-(a * P) - b * (k - P)) * t) + (-(a * (k - P)) - b * P) * s, ?_, ?_⟩
    · linear_combination (2 * (-(a * P) - b * (k - P))) * hst
    · linear_combination (2 * (-(a * (k - P)) - b * P)) * hst

/-! ### A set of density `289/576` in `Z^4` -/

/-- The union of the boxes, the `3 x 3` squares of cells, with the centres `i (4,4) + j (5,-1)`. -/
def boxes : Set (ℤ × ℤ) :=
  {c | ∃ i j : ℤ, |c.1 - (4 * i + 5 * j)| ≤ 1 ∧ |c.2 - (4 * i - j)| ≤ 1}

/-- The residues of `a + 5 b` modulo 24 for the cells `(a,b)` of the boxes. -/
def R9 : Finset (ZMod 24) := {0, 1, 4, 5, 6, 18, 19, 20, 23}

theorem R9_small : (∀ da ∈ Finset.Icc (-1 : ℤ) 1, ∀ db ∈ Finset.Icc (-1 : ℤ) 1,
      ((da + 5 * db : ℤ) : ZMod 24) ∈ R9) ∧
    ∀ r ∈ R9, ∃ da ∈ Finset.Icc (-1 : ℤ) 1, ∃ db ∈ Finset.Icc (-1 : ℤ) 1,
      r = ((da + 5 * db : ℤ) : ZMod 24) := by
  decide +kernel

/-- A cell `(a,b)` lies in a box exactly if the residue of `a + 5 b` modulo 24 is one of the nine
listed ones. The lattice of the centres is the set of the `(a,b)` with `a + 5 b` divisible by 24,
so it has index 24. -/
theorem mem_boxes (a b : ℤ) : (a, b) ∈ boxes ↔ ((a + 5 * b : ℤ) : ZMod 24) ∈ R9 := by
  constructor
  · rintro ⟨i, j, h1, h2⟩
    have h1' : |a - (4 * i + 5 * j)| ≤ 1 := h1
    have h2' : |b - (4 * i - j)| ≤ 1 := h2
    have e : ((a + 5 * b : ℤ) : ZMod 24)
        = (((a - (4 * i + 5 * j)) + 5 * (b - (4 * i - j)) : ℤ) : ZMod 24) := by
      rw [ZMod.intCast_eq_intCast_iff_dvd_sub]
      exact ⟨-i, by push_cast; ring⟩
    rw [e]
    exact R9_small.1 _ (small_cases h1') _ (small_cases h2')
  · intro h
    obtain ⟨da, hda, db, hdb, e⟩ := R9_small.2 _ h
    obtain ⟨m, hm⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).mp e
    have ea : |da| ≤ 1 := abs_le.mpr (Finset.mem_Icc.mp hda)
    have eb : |db| ≤ 1 := abs_le.mpr (Finset.mem_Icc.mp hdb)
    have e1 : a - (4 * ((a - da + 5 * (b - db)) / 24)
        + 5 * (4 * ((a - da + 5 * (b - db)) / 24) - (b - db))) = da := by omega
    have e2 : b - (4 * ((a - da + 5 * (b - db)) / 24)
        - (4 * ((a - da + 5 * (b - db)) / 24) - (b - db))) = db := by omega
    refine ⟨(a - da + 5 * (b - db)) / 24, 4 * ((a - da + 5 * (b - db)) / 24) - (b - db), ?_, ?_⟩
    · show |a - (4 * ((a - da + 5 * (b - db)) / 24)
        + 5 * (4 * ((a - da + 5 * (b - db)) / 24) - (b - db)))| ≤ 1
      rw [e1]; exact ea
    · show |b - (4 * ((a - da + 5 * (b - db)) / 24)
        - (4 * ((a - da + 5 * (b - db)) / 24) - (b - db)))| ≤ 1
      rw [e2]; exact eb

/-- The residue that decides whether `(x_1, x_3)` lies in a box. -/
def r02 (x : Fin 4 → ℤ) : ZMod 24 := ((x 0 + 5 * x 2 : ℤ) : ZMod 24)

/-- The residue that decides whether `(x_2, x_4)` lies in a box. -/
def r13 (x : Fin 4 → ℤ) : ZMod 24 := ((x 1 + 5 * x 3 : ℤ) : ZMod 24)

/-- The set `C` on which the colours are exchanged: the points for which `(x_1, x_3)` or
`(x_2, x_4)` lies in a box. The coordinates are numbered from 0 here. -/
def C576 : Set (Fin 4 → ℤ) := {x | (x 0, x 2) ∈ boxes ∨ (x 1, x 3) ∈ boxes}

/-- The pseudosnake of density `289/576`. -/
def S576 : Set (Fin 4 → ℤ) := exchange paritySign C576

/-- The condition for `C` on the two residues. -/
abbrev inC (g : ZMod 24 × ZMod 24) : Prop := g.1 ∈ R9 ∨ g.2 ∈ R9

theorem mem_C576 (x : Fin 4 → ℤ) : x ∈ C576 ↔ inC (r02 x, r13 x) := by
  show ((x 0, x 2) ∈ boxes ∨ (x 1, x 3) ∈ boxes) ↔ (r02 x ∈ R9 ∨ r13 x ∈ R9)
  exact or_congr (mem_boxes _ _) (mem_boxes _ _)

/-- The changes of the two residues along the eight edges at a point. -/
def steps8 : Finset (ZMod 24 × ZMod 24) :=
  {(1, 0), (-1, 0), (5, 0), (-5, 0), (0, 1), (0, -1), (0, 5), (0, -5)}

/-- The unit vector, or its negative, that belongs to a step. -/
def unit8 (d : ZMod 24 × ZMod 24) : Fin 4 → ℤ :=
  if d = (1, 0) then ![1, 0, 0, 0] else if d = (-1, 0) then ![-1, 0, 0, 0] else
  if d = (5, 0) then ![0, 0, 1, 0] else if d = (-5, 0) then ![0, 0, -1, 0] else
  if d = (0, 1) then ![0, 1, 0, 0] else if d = (0, -1) then ![0, -1, 0, 0] else
  if d = (0, 5) then ![0, 0, 0, 1] else ![0, 0, 0, -1]

/-- The condition of the exchange lemma on the residues: of the eight steps at most two lead to
the other side of `C`. -/
theorem steps8_check : ∀ g : ZMod 24 × ZMod 24,
    (inC g → (steps8.filter fun d => ¬ inC (g + d)).card ≤ 2) ∧
    (¬ inC g → (steps8.filter fun d => inC (g + d)).card ≤ 2) := by
  decide +kernel

theorem grid4_neighbour {x y : Fin 4 → ℤ} (h : (grid 4).Adj x y) :
    ∃ d ∈ steps8, y = x + unit8 d ∧ r02 y = r02 x + d.1 ∧ r13 y = r13 x + d.2 := by
  obtain ⟨i, hi, hj⟩ := h
  have fin4 : ∀ j : Fin 4, j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by decide
  have h0 := hj 0
  have h1 := hj 1
  have h2 := hj 2
  have h3 := hj 3
  rcases fin4 i with rfl | rfl | rfl | rfl
  · have e1 := h1 (by decide)
    have e2 := h2 (by decide)
    have e3 := h3 (by decide)
    rcases hi with hi | hi
    · refine ⟨(1, 0), by decide, ?_, ?_, ?_⟩
      · rw [show unit8 (1, 0) = ![1, 0, 0, 0] by decide]
        ext j; rcases fin4 j with rfl | rfl | rfl | rfl <;> simp [hi, e1, e2, e3]
      · show r02 y = r02 x + (1)
        unfold r02; rw [hi, e2]; push_cast; ring
      · show r13 y = r13 x + 0
        unfold r13; rw [e1, e3, add_zero]
    · refine ⟨(-1, 0), by decide, ?_, ?_, ?_⟩
      · rw [show unit8 (-1, 0) = ![-1, 0, 0, 0] by decide]
        ext j; rcases fin4 j with rfl | rfl | rfl | rfl <;> simp [hi, e1, e2, e3, sub_eq_add_neg]
      · show r02 y = r02 x + (-1)
        unfold r02; rw [hi, e2]; push_cast; ring
      · show r13 y = r13 x + 0
        unfold r13; rw [e1, e3, add_zero]
  · have e0 := h0 (by decide)
    have e2 := h2 (by decide)
    have e3 := h3 (by decide)
    rcases hi with hi | hi
    · refine ⟨(0, 1), by decide, ?_, ?_, ?_⟩
      · rw [show unit8 (0, 1) = ![0, 1, 0, 0] by decide]
        ext j; rcases fin4 j with rfl | rfl | rfl | rfl <;> simp [hi, e0, e2, e3]
      · show r02 y = r02 x + 0
        unfold r02; rw [e0, e2, add_zero]
      · show r13 y = r13 x + (1)
        unfold r13; rw [hi, e3]; push_cast; ring
    · refine ⟨(0, -1), by decide, ?_, ?_, ?_⟩
      · rw [show unit8 (0, -1) = ![0, -1, 0, 0] by decide]
        ext j; rcases fin4 j with rfl | rfl | rfl | rfl <;> simp [hi, e0, e2, e3, sub_eq_add_neg]
      · show r02 y = r02 x + 0
        unfold r02; rw [e0, e2, add_zero]
      · show r13 y = r13 x + (-1)
        unfold r13; rw [hi, e3]; push_cast; ring
  · have e0 := h0 (by decide)
    have e1 := h1 (by decide)
    have e3 := h3 (by decide)
    rcases hi with hi | hi
    · refine ⟨(5, 0), by decide, ?_, ?_, ?_⟩
      · rw [show unit8 (5, 0) = ![0, 0, 1, 0] by decide]
        ext j; rcases fin4 j with rfl | rfl | rfl | rfl <;> simp [hi, e0, e1, e3]
      · show r02 y = r02 x + (5)
        unfold r02; rw [hi, e0]; push_cast; ring
      · show r13 y = r13 x + 0
        unfold r13; rw [e1, e3, add_zero]
    · refine ⟨(-5, 0), by decide, ?_, ?_, ?_⟩
      · rw [show unit8 (-5, 0) = ![0, 0, -1, 0] by decide]
        ext j; rcases fin4 j with rfl | rfl | rfl | rfl <;> simp [hi, e0, e1, e3, sub_eq_add_neg]
      · show r02 y = r02 x + (-5)
        unfold r02; rw [hi, e0]; push_cast; ring
      · show r13 y = r13 x + 0
        unfold r13; rw [e1, e3, add_zero]
  · have e0 := h0 (by decide)
    have e1 := h1 (by decide)
    have e2 := h2 (by decide)
    rcases hi with hi | hi
    · refine ⟨(0, 5), by decide, ?_, ?_, ?_⟩
      · rw [show unit8 (0, 5) = ![0, 0, 0, 1] by decide]
        ext j; rcases fin4 j with rfl | rfl | rfl | rfl <;> simp [hi, e0, e1, e2]
      · show r02 y = r02 x + 0
        unfold r02; rw [e0, e2, add_zero]
      · show r13 y = r13 x + (5)
        unfold r13; rw [hi, e1]; push_cast; ring
    · refine ⟨(0, -5), by decide, ?_, ?_, ?_⟩
      · rw [show unit8 (0, -5) = ![0, 0, 0, -1] by decide]
        ext j; rcases fin4 j with rfl | rfl | rfl | rfl <;> simp [hi, e0, e1, e2, sub_eq_add_neg]
      · show r02 y = r02 x + 0
        unfold r02; rw [e0, e2, add_zero]
      · show r13 y = r13 x + (-5)
        unfold r13; rw [hi, e1]; push_cast; ring

/-- The neighbours of `x` with a property of the two residues, if the property holds for few
steps. -/
theorem nbrs_le (x : Fin 4 → ℤ) (Q : Set (Fin 4 → ℤ)) (p : ZMod 24 × ZMod 24 → Prop)
    (hQ : ∀ y ∈ Q, p (r02 y, r13 y)) (T : Finset (ZMod 24 × ZMod 24))
    (hT : ∀ d ∈ steps8, p ((r02 x, r13 x) + d) → d ∈ T) (n : ℕ) (hn : T.card ≤ n) :
    ((grid 4).neighborSet x ∩ Q).encard ≤ n := by
  set F := T.image fun d => x + unit8 d with hF
  have hc : F.card ≤ n := Finset.card_image_le.trans hn
  have hsub : (grid 4).neighborSet x ∩ Q ⊆ (F : Set (Fin 4 → ℤ)) := by
    rintro y ⟨hy, hyQ⟩
    obtain ⟨d, hd, e1, e2, e3⟩ := grid4_neighbour hy
    have e : (r02 y, r13 y) = (r02 x, r13 x) + d := Prod.ext e2 e3
    refine Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨d, hT d hd ?_, e1.symm⟩)
    rw [← e]; exact hQ y hyQ
  calc ((grid 4).neighborSet x ∩ Q).encard ≤ (F : Set (Fin 4 → ℤ)).encard :=
        Set.encard_le_encard hsub
    _ = F.card := Set.encard_coe_eq_coe_finsetCard F
    _ ≤ n := by exact_mod_cast hc

theorem S576_maxDeg : MaxDeg (grid 4) S576 2 := by
  refine sides_lemma_graph (grid 4) paritySign paritySign_adj C576 2 ?_ ?_
  · intro x hx
    rw [Set.sdiff_eq]
    exact nbrs_le x _ (fun g => ¬ inC g)
      (fun y (hy : y ∉ C576) h => hy ((mem_C576 y).mpr h))
      (steps8.filter fun d => ¬ inC ((r02 x, r13 x) + d))
      (fun d hd h => Finset.mem_filter.mpr ⟨hd, h⟩) 2
      ((steps8_check _).1 ((mem_C576 x).mp hx))
  · intro x hx
    exact nbrs_le x _ inC (fun y hy => (mem_C576 y).mp hy)
      (steps8.filter fun d => inC ((r02 x, r13 x) + d))
      (fun d hd h => Finset.mem_filter.mpr ⟨hd, h⟩) 2
      ((steps8_check _).2 fun h => hx ((mem_C576 x).mpr h))

/-! The number of points in a period. -/

/-- The sign `(-1)^z` of a residue modulo 24. -/
noncomputable def sg (z : ZMod 24) : ℤ := sgn (z.cast : ℤ)

theorem sg_cast (z : ℤ) : sg (z : ZMod 24) = sgn z := by
  have h : ((((z : ZMod 24)).cast : ℤ) : ZMod 24) = (z : ZMod 24) := by simp
  obtain ⟨i, hi⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).mp h
  obtain ⟨k, hk⟩ : ∃ k : ℤ, ((z : ZMod 24).cast : ℤ) = z + 2 * k := ⟨-(12 * i), by omega⟩
  unfold sg
  rw [hk, sgn_even_mul]

theorem pm_mul {a b : ℤ} (ha : a = 1 ∨ a = -1) (hb : b = 1 ∨ b = -1) :
    a * b = 1 ∨ a * b = -1 := by
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> simp

/-- The parity sign of a vector of residues. -/
noncomputable def rsign (g : Fin 4 → ZMod 24) : ℤ := sg (g 0) * sg (g 2) * (sg (g 1) * sg (g 3))

theorem rsign_cases (g : Fin 4 → ZMod 24) : rsign g = 1 ∨ rsign g = -1 := by
  unfold rsign sg
  exact pm_mul (pm_mul (sgn_cases _) (sgn_cases _)) (pm_mul (sgn_cases _) (sgn_cases _))

theorem rsign_cast (x : Fin 4 → ℤ) : rsign (fun i => (x i : ZMod 24)) = paritySign x := by
  show sg (x 0 : ZMod 24) * sg (x 2 : ZMod 24) * (sg (x 1 : ZMod 24) * sg (x 3 : ZMod 24))
    = sgn (∑ i, x i)
  rw [Fin.sum_univ_four, sgn_add, sgn_add, sgn_add, sg_cast, sg_cast, sg_cast, sg_cast]
  ring

/-- The set `C` on the residues. -/
def Cres : Set (Fin 4 → ZMod 24) := {g | g 0 + 5 * g 2 ∈ R9 ∨ g 1 + 5 * g 3 ∈ R9}

theorem mem_Cres (x : Fin 4 → ℤ) : (fun i => (x i : ZMod 24)) ∈ Cres ↔ x ∈ C576 := by
  have e1 : r02 x = (x 0 : ZMod 24) + 5 * (x 2 : ZMod 24) := by unfold r02; simp
  have e2 : r13 x = (x 1 : ZMod 24) + 5 * (x 3 : ZMod 24) := by unfold r13; simp
  have key : inC (r02 x, r13 x) ↔ ((x 0 : ZMod 24) + 5 * (x 2 : ZMod 24) ∈ R9 ∨
      (x 1 : ZMod 24) + 5 * (x 3 : ZMod 24) ∈ R9) := by
    show (r02 x ∈ R9 ∨ r13 x ∈ R9) ↔ _
    rw [e1, e2]
  exact ((mem_C576 x).trans key).symm

/-- The residues of the pseudosnake modulo 24. -/
noncomputable def A576 : Finset (Fin 4 → ZMod 24) := by
  classical
  exact Finset.univ.filter fun g => g ∈ exchange rsign Cres

theorem mem_A576 (g : Fin 4 → ZMod 24) : g ∈ A576 ↔ g ∈ exchange rsign Cres := by
  simp [A576]

theorem S576_eq_lift : S576 = lift 4 24 A576 := by
  ext x
  show x ∈ exchange paritySign C576 ↔ (fun i => (x i : ZMod 24)) ∈ A576
  rw [mem_A576]
  show ((x ∉ C576 ∧ paritySign x = 1) ∨ (x ∈ C576 ∧ paritySign x = -1)) ↔
    (((fun i => (x i : ZMod 24)) ∉ Cres ∧ rsign (fun i => (x i : ZMod 24)) = 1) ∨
      ((fun i => (x i : ZMod 24)) ∈ Cres ∧ rsign (fun i => (x i : ZMod 24)) = -1))
  rw [rsign_cast, mem_Cres]

/-- The sign of a pair of residues. -/
noncomputable def F1 (t : ZMod 24 × ZMod 24) : ℤ := sg t.1 * sg t.2

/-- The sign of a pair of residues outside the boxes, and zero on the boxes. -/
noncomputable def F2 (t : ZMod 24 × ZMod 24) : ℤ :=
  if t.1 + 5 * t.2 ∈ R9 then 0 else sg t.1 * sg t.2

/-- The two colours are balanced on a period of the plane, and the cells outside the boxes have
24 more cells of the colour `-1` than of the colour `1` in a period. -/
theorem F_sums : ∑ t, F1 t = 0 ∧ ∑ t, F2 t = -24 := by
  decide +kernel

/-- The coordinates 0, 2 and the coordinates 1, 3 of a point. -/
def e4 (α : Type*) : (Fin 4 → α) ≃ (α × α) × (α × α) where
  toFun x := ((x 0, x 2), (x 1, x 3))
  invFun t := ![t.1.1, t.2.1, t.1.2, t.2.2]
  left_inv x := by
    have fin4 : ∀ j : Fin 4, j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by decide
    ext i
    rcases fin4 i with rfl | rfl | rfl | rfl <;> rfl
  right_inv t := rfl

theorem sum_pairs (F : ZMod 24 × ZMod 24 → ℤ) :
    ∑ g : Fin 4 → ZMod 24, F (g 0, g 2) * F (g 1, g 3) = (∑ t, F t) ^ 2 := by
  calc ∑ g : Fin 4 → ZMod 24, F (g 0, g 2) * F (g 1, g 3)
      = ∑ t : (ZMod 24 × ZMod 24) × (ZMod 24 × ZMod 24), F t.1 * F t.2 :=
        Equiv.sum_comp (e4 (ZMod 24)) fun t => F t.1 * F t.2
    _ = ∑ a, ∑ b, F a * F b := Fintype.sum_prod_type _
    _ = (∑ t, F t) ^ 2 := by rw [sq, Finset.sum_mul_sum]

theorem rsign_ind (g : Fin 4 → ZMod 24) :
    rsign g * Cres.indicator (1 : (Fin 4 → ZMod 24) → ℤ) g
      = F1 (g 0, g 2) * F1 (g 1, g 3) - F2 (g 0, g 2) * F2 (g 1, g 3) := by
  have hmem : g ∈ Cres ↔ (g 0 + 5 * g 2 ∈ R9 ∨ g 1 + 5 * g 3 ∈ R9) := Iff.rfl
  by_cases h1 : g 0 + 5 * g 2 ∈ R9 <;> by_cases h2 : g 1 + 5 * g 3 ∈ R9 <;>
    simp [rsign, F1, F2, Set.indicator, hmem, h1, h2]

theorem A576_card : A576.card = 289 * 576 := by
  classical
  have h := exchange_count rsign rsign_cases Cres Finset.univ
  have e : ((Finset.univ : Finset (Fin 4 → ZMod 24)) : Set (Fin 4 → ZMod 24)) ∩
      exchange rsign Cres = (A576 : Set (Fin 4 → ZMod 24)) := by
    ext g; simp [A576]
  rw [e, Set.ncard_coe_finset] at h
  have s1 : ∑ g : Fin 4 → ZMod 24, rsign g = 0 := by
    have h1 : ∑ g : Fin 4 → ZMod 24, rsign g = (∑ t, F1 t) ^ 2 := sum_pairs F1
    rw [h1, F_sums.1]
    norm_num
  have s2 : ∑ g : Fin 4 → ZMod 24, rsign g * Cres.indicator (1 : (Fin 4 → ZMod 24) → ℤ) g
      = -576 := by
    rw [Finset.sum_congr rfl fun g _ => rsign_ind g, Finset.sum_sub_distrib, sum_pairs F1,
      sum_pairs F2, F_sums.1, F_sums.2]
    norm_num
  have hcard : ((Finset.univ : Finset (Fin 4 → ZMod 24)).card : ℤ) = 331776 := by
    rw [Finset.card_univ, Fintype.card_fun, ZMod.card, Fintype.card_fin]
    norm_num
  rw [s1, s2, hcard] at h
  have h' : (A576.card : ℤ) = 289 * 576 := by linarith
  exact_mod_cast h'

/-- The lower bound for `Δ_4(2)`: the set `S576` has maximum degree at most two and density
`289/576 = 1/2 + 1/24^2`. Every box with side 24 holds `289 * 576` of its `24^4 = 576^2` points. -/
theorem delta4_lower : MaxDeg (grid 4) S576 2 ∧ HasDensity S576 (289 / 576) ∧
    (∀ a : Fin 4 → ℤ, (((Fintype.piFinset fun i => Finset.Ico (a i) (a i + 24) :
      Finset (Fin 4 → ℤ)) : Set (Fin 4 → ℤ)) ∩ S576).ncard = 289 * 576) ∧
    (289 / 576 : ℝ) = 1 / 2 + 1 / 24 ^ 2 := by
  refine ⟨S576_maxDeg, ?_, fun a => ?_, by norm_num⟩
  · rw [S576_eq_lift]
    have h := periodic_density 4 24 A576
    rw [A576_card] at h
    convert h using 1
    norm_num
  · rw [S576_eq_lift, ← A576_card]
    exact period_count 4 24 A576 a

/-- The same bound for finite boxes: for every `ε > 0` and all large `T` the box `[0,T)^4` has a
subset of maximum degree at most two with at least `(289/576 - ε) T^4` points. -/
theorem delta4_lower_boxes (ε : ℝ) (hε : 0 < ε) : ∀ᶠ T : ℕ in atTop,
    ∃ F : Finset (Fin 4 → ℤ), F ⊆ box 4 T ∧ MaxDeg (grid 4) (F : Set (Fin 4 → ℤ)) 2 ∧
      (289 / 576 - ε) * (T : ℝ) ^ 4 ≤ F.card := by
  classical
  have h := delta4_lower.2.1.eventually
    (lt_mem_nhds (show (289 : ℝ) / 576 - ε < 289 / 576 by linarith))
  filter_upwards [h, eventually_gt_atTop 0] with T hT hT0
  have hT4 : (0 : ℝ) < (T : ℝ) ^ 4 := by positivity
  have e : ((box 4 T : Set (Fin 4 → ℤ)) ∩ S576)
      = ((box 4 T).filter fun x => x ∈ S576 : Finset (Fin 4 → ℤ)) := by
    ext x; simp
  refine ⟨(box 4 T).filter fun x => x ∈ S576, Finset.filter_subset _ _, ?_, ?_⟩
  · intro x hx
    have hx' : x ∈ S576 := (Finset.mem_filter.mp (Finset.mem_coe.mp hx)).2
    refine le_trans (Set.encard_le_encard ?_) (S576_maxDeg x hx')
    exact Set.inter_subset_inter_right _ fun y hy =>
      (Finset.mem_filter.mp (Finset.mem_coe.mp hy)).2
  · rw [e, Set.ncard_coe_finset, lt_div_iff₀ hT4] at hT
    exact hT.le

/-! ### A pseudosnake of `Z^4` with nine points in exactly one unit cube -/

/-- The condition for the set `C`: `(x_1, x_3)` or `(x_2, x_4)` has no negative coordinate. The
coordinates are numbered from 0 here. -/
abbrev inQuad (x : Fin 4 → ℤ) : Prop := (0 ≤ x 0 ∧ 0 ≤ x 2) ∨ (0 ≤ x 1 ∧ 0 ≤ x 3)

/-- The set `C` on which the colours are exchanged. -/
def Cone : Set (Fin 4 → ℤ) := {x | inQuad x}

/-- The pseudosnake. -/
def Sone : Set (Fin 4 → ℤ) := exchange paritySign Cone

/-- The unit cube `z + {0,1}^4`. -/
def ucube (z : Fin 4 → ℤ) : Finset (Fin 4 → ℤ) :=
  Fintype.piFinset fun i => Finset.Icc (z i) (z i + 1)

theorem quad_out (x : Fin 4 → ℤ) (a b : Fin 4) (hab : a ≠ b) (hx : 0 ≤ x a ∧ 0 ≤ x b)
    (y : Fin 4 → ℤ) (i : Fin 4) (hi : y i = x i + 1 ∨ y i = x i - 1)
    (hj : ∀ j, j ≠ i → y j = x j) (hy : ¬ (0 ≤ y a ∧ 0 ≤ y b)) :
    y = Function.update x a (x a - 1) ∨ y = Function.update x b (x b - 1) := by
  by_cases hia : i = a
  · subst hia
    have h1 := hj b (Ne.symm hab)
    exact Or.inl (Function.eq_update_iff.mpr ⟨by omega, hj⟩)
  · by_cases hib : i = b
    · subst hib
      have h1 := hj a hab
      exact Or.inr (Function.eq_update_iff.mpr ⟨by omega, hj⟩)
    · exfalso
      have h1 := hj a (Ne.symm hia)
      have h2 := hj b (Ne.symm hib)
      omega

theorem quad_in (x : Fin 4 → ℤ) (a b : Fin 4) (hab : a ≠ b) (hx : ¬ (0 ≤ x a ∧ 0 ≤ x b)) :
    ∃ u : Fin 4 → ℤ, ∀ (y : Fin 4 → ℤ) (i : Fin 4), (y i = x i + 1 ∨ y i = x i - 1) →
      (∀ j, j ≠ i → y j = x j) → (i = a ∨ i = b) → (0 ≤ y a ∧ 0 ≤ y b) → y = u := by
  by_cases ha : x a = -1
  · refine ⟨Function.update x a 0, ?_⟩
    intro y i hi hj _ hy
    by_cases hia : i = a
    · subst hia
      exact Function.eq_update_iff.mpr ⟨by omega, hj⟩
    · exfalso
      have h1 := hj a (Ne.symm hia)
      omega
  · refine ⟨Function.update x b 0, ?_⟩
    intro y i hi hj hiab hy
    by_cases hia : i = a
    · exfalso
      subst hia
      have h1 := hj b (Ne.symm hab)
      omega
    · have hib : i = b := hiab.resolve_left hia
      subst hib
      have h1 := hj a hab
      exact Function.eq_update_iff.mpr ⟨by omega, hj⟩

theorem pair_le_two {V : Type*} {s : Set V} {u v : V} (h : s ⊆ {u, v}) : s.encard ≤ (2 : ℕ) :=
  ((Set.encard_le_encard h).trans (Set.encard_insert_le _ _)).trans
    (by rw [Set.encard_singleton]; exact le_of_eq one_add_one_eq_two)

theorem Sone_maxDeg : MaxDeg (grid 4) Sone 2 := by
  have fin4 : ∀ j : Fin 4, j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by decide
  refine sides_lemma_graph (grid 4) paritySign paritySign_adj Cone 2 ?_ ?_
  · intro x hx
    have hx' : (0 ≤ x 0 ∧ 0 ≤ x 2) ∨ (0 ≤ x 1 ∧ 0 ≤ x 3) := hx
    by_cases h02 : 0 ≤ x 0 ∧ 0 ≤ x 2
    · refine pair_le_two (u := Function.update x 0 (x 0 - 1))
        (v := Function.update x 2 (x 2 - 1)) ?_
      rintro y ⟨hy, hyC⟩
      have hy' : (grid 4).Adj x y := hy
      obtain ⟨i, hi, hj⟩ := hy'
      have hyC' : ¬ ((0 ≤ y 0 ∧ 0 ≤ y 2) ∨ (0 ≤ y 1 ∧ 0 ≤ y 3)) := hyC
      exact quad_out x 0 2 (by decide) h02 y i hi hj fun h => hyC' (Or.inl h)
    · have h13 : 0 ≤ x 1 ∧ 0 ≤ x 3 := hx'.resolve_left h02
      refine pair_le_two (u := Function.update x 1 (x 1 - 1))
        (v := Function.update x 3 (x 3 - 1)) ?_
      rintro y ⟨hy, hyC⟩
      have hy' : (grid 4).Adj x y := hy
      obtain ⟨i, hi, hj⟩ := hy'
      have hyC' : ¬ ((0 ≤ y 0 ∧ 0 ≤ y 2) ∨ (0 ≤ y 1 ∧ 0 ≤ y 3)) := hyC
      exact quad_out x 1 3 (by decide) h13 y i hi hj fun h => hyC' (Or.inr h)
  · intro x hx
    have hx' : ¬ ((0 ≤ x 0 ∧ 0 ≤ x 2) ∨ (0 ≤ x 1 ∧ 0 ≤ x 3)) := hx
    obtain ⟨u, hu⟩ := quad_in x 0 2 (by decide) fun h => hx' (Or.inl h)
    obtain ⟨v, hv⟩ := quad_in x 1 3 (by decide) fun h => hx' (Or.inr h)
    refine pair_le_two (u := u) (v := v) ?_
    rintro y ⟨hy, hyC⟩
    have hy' : (grid 4).Adj x y := hy
    obtain ⟨i, hi, hj⟩ := hy'
    have hyC' : (0 ≤ y 0 ∧ 0 ≤ y 2) ∨ (0 ≤ y 1 ∧ 0 ≤ y 3) := hyC
    have h0 := hj 0
    have h1 := hj 1
    have h2 := hj 2
    have h3 := hj 3
    rcases fin4 i with rfl | rfl | rfl | rfl
    · have e1 := h1 (by decide)
      have e3 := h3 (by decide)
      exact Or.inl (hu y 0 hi hj (Or.inl rfl) (by omega))
    · have e0 := h0 (by decide)
      have e2 := h2 (by decide)
      exact Or.inr (hv y 1 hi hj (Or.inl rfl) (by omega))
    · have e1 := h1 (by decide)
      have e3 := h3 (by decide)
      exact Or.inl (hu y 2 hi hj (Or.inr rfl) (by omega))
    · have e0 := h0 (by decide)
      have e2 := h2 (by decide)
      exact Or.inr (hv y 3 hi hj (Or.inr rfl) (by omega))

/-! The number of points in a unit cube. -/

/-- The value `-2` for `t ≤ -2`, `-1` for `t = -1` and `0` for `t ≥ 0`. -/
def clamp (t : ℤ) : ℤ := if t ≤ -2 then -2 else if 0 ≤ t then 0 else -1

theorem clamp_iff (t e : ℤ) (he : 0 ≤ e ∧ e ≤ 1) : 0 ≤ t + e ↔ 0 ≤ clamp t + e := by
  unfold clamp; split_ifs <;> omega

theorem clamp_mem (t : ℤ) : clamp t ∈ Finset.Icc (-2 : ℤ) 0 := by
  unfold clamp; split_ifs <;> decide

theorem clamp_eq (t : ℤ) : clamp t = -1 ↔ t = -1 := by
  unfold clamp
  constructor
  · intro h
    split_ifs at h with h1 h2 <;> omega
  · intro h
    subst h
    decide

/-- The sums over the unit cube at the origin, for the vectors `c` with entries `-2, -1, 0`. -/
theorem ucube_check : (ucube 0).card = 16 ∧ ∑ e ∈ ucube 0, paritySign e = 0 ∧
    paritySign (fun _ : Fin 4 => (-1 : ℤ)) = 1 ∧
    ∀ c ∈ Fintype.piFinset fun _ : Fin 4 => Finset.Icc (-2 : ℤ) 0,
      ∑ e ∈ ucube 0, paritySign e * (if inQuad (c + e) then 1 else 0)
        = if c = fun _ => -1 then -1 else 0 := by
  decide +kernel

theorem sum_ucube (z : Fin 4 → ℤ) (f : (Fin 4 → ℤ) → ℤ) :
    ∑ x ∈ ucube z, f x = ∑ e ∈ ucube 0, f (z + e) := by
  refine Finset.sum_nbij' (fun x => x - z) (fun e => z + e) ?_ ?_ ?_ ?_ ?_
  · intro x hx
    rw [ucube, Fintype.mem_piFinset] at hx ⊢
    intro i
    have := hx i
    rw [Finset.mem_Icc] at this ⊢
    show (0 : ℤ) ≤ x i - z i ∧ x i - z i ≤ 0 + 1
    omega
  · intro e he
    rw [ucube, Fintype.mem_piFinset] at he ⊢
    intro i
    have := he i
    rw [Finset.mem_Icc] at this ⊢
    have h0 : (0 : ℤ) ≤ e i ∧ e i ≤ 0 + 1 := this
    show z i ≤ z i + e i ∧ z i + e i ≤ z i + 1
    omega
  · intro x _
    show z + (x - z) = x
    abel
  · intro e _
    show z + e - z = e
    abel
  · intro x _
    show f x = f (z + (x - z))
    congr 1
    abel

theorem mem_ucube0 {e : Fin 4 → ℤ} (he : e ∈ ucube 0) (i : Fin 4) : 0 ≤ e i ∧ e i ≤ 1 := by
  rw [ucube, Fintype.mem_piFinset] at he
  have := he i
  rw [Finset.mem_Icc] at this
  have h0 : (0 : ℤ) ≤ e i ∧ e i ≤ 0 + 1 := this
  omega

/-- Proposition: the set `Sone` has maximum degree at most two; it has nine points in the unit
cube `(-1,-1,-1,-1) + {0,1}^4` and eight points in every other unit cube. -/
theorem single_cube : MaxDeg (grid 4) Sone 2 ∧
    ∀ z : Fin 4 → ℤ, ((ucube z : Set (Fin 4 → ℤ)) ∩ Sone).ncard
      = if z = fun _ => -1 then 9 else 8 := by
  refine ⟨Sone_maxDeg, fun z => ?_⟩
  show ((ucube z : Set (Fin 4 → ℤ)) ∩ exchange paritySign Cone).ncard
    = if z = fun _ => -1 then 9 else 8
  obtain ⟨k1, k2, k3, k4⟩ := ucube_check
  have h := exchange_count (paritySign (k := 4)) (fun x => sgn_cases _) Cone (ucube z)
  have hadd : ∀ e : Fin 4 → ℤ, paritySign (z + e) = paritySign z * paritySign e := by
    intro e
    show sgn (∑ i, (z i + e i)) = sgn (∑ i, z i) * sgn (∑ i, e i)
    rw [Finset.sum_add_distrib, sgn_add]
  have hcard : ((ucube z).card : ℤ) = 16 := by
    have h1 : ((ucube z).card : ℤ) = ∑ x ∈ ucube z, (1 : ℤ) := by simp
    rw [h1, sum_ucube z]
    simp [k1]
  have hs : ∑ x ∈ ucube z, paritySign x = 0 := by
    rw [sum_ucube z, Finset.sum_congr rfl fun e _ => hadd e, ← Finset.mul_sum, k2, mul_zero]
  have hind : ∀ e ∈ ucube 0, paritySign (z + e) * Cone.indicator (1 : (Fin 4 → ℤ) → ℤ) (z + e)
      = paritySign z * (paritySign e *
        (if inQuad ((fun i => clamp (z i)) + e) then 1 else 0)) := by
    intro e he
    have hq : inQuad (z + e) ↔ inQuad ((fun i => clamp (z i)) + e) := by
      show ((0 ≤ z 0 + e 0 ∧ 0 ≤ z 2 + e 2) ∨ (0 ≤ z 1 + e 1 ∧ 0 ≤ z 3 + e 3)) ↔
        ((0 ≤ clamp (z 0) + e 0 ∧ 0 ≤ clamp (z 2) + e 2) ∨
          (0 ≤ clamp (z 1) + e 1 ∧ 0 ≤ clamp (z 3) + e 3))
      rw [clamp_iff (z 0) (e 0) (mem_ucube0 he 0), clamp_iff (z 1) (e 1) (mem_ucube0 he 1),
        clamp_iff (z 2) (e 2) (mem_ucube0 he 2), clamp_iff (z 3) (e 3) (mem_ucube0 he 3)]
    have hmem : z + e ∈ Cone ↔ inQuad (z + e) := Iff.rfl
    rw [hadd e, mul_assoc]
    by_cases hc : inQuad (z + e)
    · rw [Set.indicator_of_mem (hmem.mpr hc), ite_eq_left (hq.mp hc)]
      rfl
    · rw [Set.indicator_of_notMem (fun h' => hc (hmem.mp h')),
        ite_eq_right (fun h' => hc (hq.mpr h'))]
  have hs2 : ∑ x ∈ ucube z, paritySign x * Cone.indicator (1 : (Fin 4 → ℤ) → ℤ) x
      = if z = fun _ => -1 then -1 else 0 := by
    rw [sum_ucube z, Finset.sum_congr rfl hind, ← Finset.mul_sum,
      k4 _ (Fintype.mem_piFinset.mpr fun i => clamp_mem (z i))]
    by_cases hz : z = fun _ => -1
    · have hc : (fun i => clamp (z i)) = fun _ => -1 := by
        subst hz; funext i; exact (clamp_eq _).mpr rfl
      rw [ite_eq_left hc, ite_eq_left hz, hz, k3]
      norm_num
    · have hc : ¬ ((fun i => clamp (z i)) = fun _ => -1) := fun h' =>
        hz (funext fun i => (clamp_eq _).mp (congrFun h' i))
      rw [ite_eq_right hc, ite_eq_right hz, mul_zero]
  rw [hcard, hs, hs2] at h
  by_cases hz : z = fun _ => -1
  · rw [ite_eq_left hz] at h ⊢
    omega
  · rw [ite_eq_right hz] at h ⊢
    omega

end CT90

#print axioms CT90.lambda_bound
#print axioms CT90.lambda_bound_all
#print axioms CT90.lambda_value
#print axioms CT90.table3_values
#print axioms CT90.table3_bounds
#print axioms CT90.leaper_kernel
#print axioms CT90.leaper_onto
#print axioms CT90.mem_boxes
#print axioms CT90.steps8_check
#print axioms CT90.delta4_lower
#print axioms CT90.delta4_lower_boxes
#print axioms CT90.ucube_check
#print axioms CT90.single_cube
