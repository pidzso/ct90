import Mathlib

/-!
Sets of maximum degree two and density above one half: the exchange of the two chessboard colours
on a set `C`, and an explicit periodic set for every skew free `(p,q)`-leaper with `4 ≤ p < q`.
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

/-- The graph of the `(p,q)`-leaper: two cells are neighbours if they differ by `p` in one
coordinate and by `q` in the other. -/
def leaper (p q : ℕ) : SimpleGraph (ℤ × ℤ) where
  Adj a b := a ≠ b ∧ ((|b.1 - a.1| = p ∧ |b.2 - a.2| = q) ∨ (|b.1 - a.1| = q ∧ |b.2 - a.2| = p))
  symm := ⟨fun a b ⟨h, h'⟩ => ⟨h.symm, by rwa [abs_sub_comm a.1, abs_sub_comm a.2]⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

/-- The box `[0,T)^k`. -/
def box (k T : ℕ) : Finset (Fin k → ℤ) := Fintype.piFinset fun _ => Finset.Ico (0 : ℤ) T

/-- `S` has density `δ`: the share of the points of the box `[0,T)^k` that lie in `S` tends to
`δ` for `T → ∞`. -/
def HasDensity {k : ℕ} (S : Set (Fin k → ℤ)) (δ : ℝ) : Prop :=
  Tendsto (fun T : ℕ => (((box k T : Set (Fin k → ℤ)) ∩ S).ncard : ℝ) / (T : ℝ) ^ k) atTop (𝓝 δ)

/-- The board `[0,T) x [0,T)`. -/
def board (T : ℕ) : Finset (ℤ × ℤ) := Finset.Ico (0 : ℤ) T ×ˢ Finset.Ico (0 : ℤ) T

/-- The same notion of density for sets of cells. -/
def HasDensity2 (S : Set (ℤ × ℤ)) (δ : ℝ) : Prop :=
  Tendsto (fun T : ℕ => (((board T : Set (ℤ × ℤ)) ∩ S).ncard : ℝ) / (T : ℝ) ^ 2) atTop (𝓝 δ)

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

theorem sum_sgn_Ico (T : ℕ) : ∑ z ∈ Finset.Ico (0 : ℤ) T, sgn z = if Even T then 0 else 1 := by
  induction T with
  | zero => simp
  | succ T ih =>
    have e : Finset.Ico (0 : ℤ) ((T + 1 : ℕ) : ℤ) = insert (T : ℤ) (Finset.Ico (0 : ℤ) T) := by
      ext z; simp only [Finset.mem_Ico, Finset.mem_insert]; push_cast; omega
    rw [e, Finset.sum_insert (by simp), ih]
    have : Even (T : ℤ) ↔ Even T := Int.even_natCast T
    by_cases h : Even T <;> simp [sgn, Nat.even_add_one, h, this]

theorem sum_paritySign (k T : ℕ) (hk : 0 < k) : |∑ x ∈ box k T, paritySign x| ≤ 1 := by
  have e : ∑ x ∈ box k T, paritySign x = ∏ _i : Fin k, ∑ z ∈ Finset.Ico (0 : ℤ) T, sgn z := by
    rw [Finset.prod_univ_sum]
    exact Finset.sum_congr rfl fun x _ => sgn_sum _ _
  rw [e, Finset.prod_const, sum_sgn_Ico]
  split_ifs
  · simp [hk.ne']
  · simp

/-- The exchange lemma in the grid. If every point has at most `n` neighbours on the other side of
`C`, then the exchanged set has maximum degree at most `n`. If `s 1_C` has the mean `m`, the
exchanged set has the density `1/2 - m`. -/
theorem sides_lemma (k n : ℕ) (C : Set (Fin k → ℤ))
    (h1 : ∀ x ∈ C, ((grid k).neighborSet x \ C).encard ≤ n)
    (h2 : ∀ x, x ∉ C → ((grid k).neighborSet x ∩ C).encard ≤ n) :
    MaxDeg (grid k) (exchange paritySign C) n ∧
    (0 < k → ∀ m : ℝ, Tendsto (fun T : ℕ =>
        ((∑ x ∈ box k T, paritySign x * C.indicator 1 x : ℤ) : ℝ) / (T : ℝ) ^ k) atTop (𝓝 m) →
      HasDensity (exchange paritySign C) (1 / 2 - m)) := by
  refine ⟨sides_lemma_graph (grid k) paritySign paritySign_adj C n h1 h2, fun hk m hm => ?_⟩
  have h0 : Tendsto (fun T : ℕ => ((∑ x ∈ box k T, paritySign x : ℤ) : ℝ) / (T : ℝ) ^ k)
      atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_ tendsto_one_div_atTop_nhds_zero_nat
    filter_upwards [eventually_gt_atTop 0] with T hT
    have hT1 : (1 : ℝ) ≤ T := by exact_mod_cast hT
    have hTk : (T : ℝ) ≤ (T : ℝ) ^ k := le_self_pow₀ hT1 hk.ne'
    have hb : |((∑ x ∈ box k T, paritySign x : ℤ) : ℝ)| ≤ 1 := by
      have := sum_paritySign k T hk
      exact_mod_cast this
    rw [norm_div, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (by positivity : (0 : ℝ) < T ^ k)]
    exact div_le_div₀ zero_le_one hb (by positivity) hTk
  have hl : Tendsto (fun T : ℕ => (1 / 2 : ℝ)
      + 1 / 2 * (((∑ x ∈ box k T, paritySign x : ℤ) : ℝ) / (T : ℝ) ^ k)
      - ((∑ x ∈ box k T, paritySign x * C.indicator 1 x : ℤ) : ℝ) / (T : ℝ) ^ k)
      atTop (𝓝 (1 / 2 + 1 / 2 * 0 - m)) := (tendsto_const_nhds.add (h0.const_mul _)).sub hm
  have e : (1 / 2 + 1 / 2 * 0 - m : ℝ) = 1 / 2 - m := by ring
  rw [e] at hl
  refine hl.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with T hT
  have hT1 : (0 : ℝ) < T := by exact_mod_cast hT
  have hTk : (T : ℝ) ^ k ≠ 0 := by positivity
  have hc := exchange_count (paritySign (k := k)) (fun x => sgn_cases _) C (box k T)
  have hcard : ((box k T).card : ℤ) = (T : ℤ) ^ k := by
    simp [box, Fintype.card_piFinset]
  rw [hcard] at hc
  have hc' := congrArg (Int.cast : ℤ → ℝ) hc
  rw [Int.cast_mul, Int.cast_sub, Int.cast_add, Int.cast_mul] at hc'
  push_cast at hc' ⊢
  field_simp
  linarith

/-! ### The leaper: strips of boxes -/

/-- The cells `a (p,q) + b (-p,q) + m (q,p) + n (-q,p)`. -/
def cell (p q a b m n : ℤ) : ℤ × ℤ := (p * (a - b) + q * (m - n), q * (a + b) + p * (m + n))

/-- The cells that can be written with `a, b ∈ {-1,0,1}`. -/
def strip (p q : ℤ) : Set (ℤ × ℤ) :=
  {c | ∃ a b m n : ℤ, |a| ≤ 1 ∧ |b| ≤ 1 ∧ c = cell p q a b m n}

theorem cell_swap (p q a b m n : ℤ) : cell p q a b m n = cell q p m n a b := by
  unfold cell; ext <;> simp <;> ring

theorem tri (a b : ℤ) : |a - b| ≤ |a| + |b| := by
  rw [sub_eq_add_neg, ← abs_neg b]; exact abs_add_le _ _

theorem parity_aux {p q α β b n : ℤ} (ho : Odd (p + q)) (h1 : p * β - q * α = 2 * b)
    (h2 : p * α - q * β = 2 * n) : Even α ∧ Even β := by
  have e1 : Even (p * β - q * α) := ⟨b, by linarith⟩
  have e2 : Even (p * α - q * β) := ⟨n, by linarith⟩
  have ho' : ¬ Even (p + q) := Int.not_even_iff_odd.mpr ho
  rw [Int.even_sub, Int.even_mul, Int.even_mul] at e1 e2
  rw [Int.even_add] at ho'
  tauto

/-- The coefficients `a, b` of a cell are unique as long as they are small. -/
theorem cell_zero {p q : ℤ} (hp : 4 ≤ p) (hq : 4 ≤ q) (hc : IsCoprime p q) (ho : Odd (p + q))
    {a b m n : ℤ} (h : cell p q a b m n = 0) (hab : |a| + |b| ≤ 7) : a = 0 ∧ b = 0 := by
  have h1 : p * (a - b) + q * (m - n) = 0 := congrArg Prod.fst h
  have h2 : q * (a + b) + p * (m + n) = 0 := congrArg Prod.snd h
  obtain ⟨α, hα⟩ : q ∣ a - b := hc.symm.dvd_of_dvd_mul_left ⟨n - m, by linarith⟩
  obtain ⟨β, hβ⟩ : p ∣ a + b := hc.dvd_of_dvd_mul_left ⟨-(m + n), by linarith⟩
  have h3 : m - n = -(p * α) := by
    have : q * (m - n + p * α) = 0 := by rw [hα] at h1; linarith
    rcases mul_eq_zero.mp this with h | h <;> linarith
  have h4 : m + n = -(q * β) := by
    have : p * (m + n + q * β) = 0 := by rw [hβ] at h2; linarith
    rcases mul_eq_zero.mp this with h | h <;> linarith
  obtain ⟨⟨i, hi⟩, ⟨j, hj⟩⟩ := parity_aux ho (b := b) (n := n)
    (by linarith : p * β - q * α = 2 * b) (by linarith : p * α - q * β = 2 * n)
  have ha := abs_le.mp (le_trans (le_add_of_nonneg_right (abs_nonneg b)) hab)
  have l1 : |a - b| ≤ 7 := (tri a b).trans hab
  have l2 : |a + b| ≤ 7 := (abs_add_le a b).trans hab
  have z1 : a - b = 0 := Int.eq_zero_of_abs_lt_dvd (m := 2 * q)
    ⟨i, by rw [hα, hi]; ring⟩ (by linarith)
  have z2 : a + b = 0 := Int.eq_zero_of_abs_lt_dvd (m := 2 * p)
    ⟨j, by rw [hβ, hj]; ring⟩ (by linarith)
  constructor <;> omega

/-- The four unit steps. -/
def unitSteps : Finset (ℤ × ℤ) := {(1, 0), (-1, 0), (0, 1), (0, -1)}

/-- The move of the leaper that changes `(a,b)` by `e`. -/
def mv (p q : ℤ) (e : ℤ × ℤ) : ℤ × ℤ := (p * (e.1 - e.2), q * (e.1 + e.2))

theorem cell_add_mv (p q a b m n : ℤ) (e : ℤ × ℤ) :
    cell p q a b m n + mv p q e = cell p q (a + e.1) (b + e.2) m n := by
  unfold cell mv; ext <;> simp <;> ring

theorem cell_add_mv' (p q a b m n : ℤ) (e : ℤ × ℤ) :
    cell p q a b m n + mv q p e = cell p q a b (m + e.1) (n + e.2) := by
  unfold cell mv; ext <;> simp <;> ring

theorem mv_neg (p q : ℤ) (e : ℤ × ℤ) : mv p q (-e) = -mv p q e := by
  unfold mv; ext <;> simp <;> ring

/-- A move of the other kind stays in the strip. -/
theorem strip_stay (p q : ℤ) (c e : ℤ × ℤ) : c + mv q p e ∈ strip p q ↔ c ∈ strip p q := by
  have key : ∀ (c e : ℤ × ℤ), c ∈ strip p q → c + mv q p e ∈ strip p q := by
    rintro c e ⟨a, b, m, n, ha, hb, rfl⟩
    exact ⟨a, b, m + e.1, n + e.2, ha, hb, cell_add_mv' ..⟩
  refine ⟨fun h => ?_, key c e⟩
  have := key _ (-e) h
  rwa [mv_neg, add_neg_cancel_right] at this

theorem small_cases {a : ℤ} (h : |a| ≤ 1) : a ∈ Finset.Icc (-1 : ℤ) 1 :=
  Finset.mem_Icc.mpr (abs_le.mp h)

open Classical in
/-- A cell of the strip has at most two neighbours outside. -/
theorem strip_out (p q : ℤ) (c : ℤ × ℤ) (hc : c ∈ strip p q) :
    (unitSteps.filter fun e => c + mv p q e ∉ strip p q).card ≤ 2 := by
  obtain ⟨a, b, m, n, ha, hb, rfl⟩ := hc
  have key : ∀ a ∈ Finset.Icc (-1 : ℤ) 1, ∀ b ∈ Finset.Icc (-1 : ℤ) 1,
      (unitSteps.filter fun e => ¬ (|a + e.1| ≤ 1 ∧ |b + e.2| ≤ 1)).card ≤ 2 := by decide
  refine le_trans (Finset.card_le_card fun e he => ?_) (key a (small_cases ha) b (small_cases hb))
  rw [Finset.mem_filter] at he ⊢
  refine ⟨he.1, fun h => he.2 ?_⟩
  rw [cell_add_mv]
  exact ⟨_, _, _, _, h.1, h.2, rfl⟩

open Classical in
/-- A cell outside the strip has at most one neighbour in it. -/
theorem strip_in {p q : ℤ} (hp : 4 ≤ p) (hq : 4 ≤ q) (hcop : IsCoprime p q) (ho : Odd (p + q))
    (c : ℤ × ℤ) (hc : c ∉ strip p q) :
    (unitSteps.filter fun e => c + mv p q e ∈ strip p q).card ≤ 1 := by
  rw [Finset.card_le_one]
  intro e he f hf
  rw [Finset.mem_filter] at he hf
  obtain ⟨he, a, b, m, n, ha, hb, h1⟩ := he
  obtain ⟨hf, a', b', m', n', ha', hb', h2⟩ := hf
  have c1 : c = cell p q (a - e.1) (b - e.2) m n := by
    have := cell_add_mv p q a b m n (-e)
    rw [mv_neg, ← h1, add_neg_cancel_right] at this
    rw [this]; simp [sub_eq_add_neg]
  have c2 : c = cell p q (a' - f.1) (b' - f.2) m' n' := by
    have := cell_add_mv p q a' b' m' n' (-f)
    rw [mv_neg, ← h2, add_neg_cancel_right] at this
    rw [this]; simp [sub_eq_add_neg]
  have h0 : cell p q (a - e.1 - (a' - f.1)) (b - e.2 - (b' - f.2)) (m - m') (n - n') = 0 := by
    have e1 := congrArg Prod.fst (c1.symm.trans c2)
    have e2 := congrArg Prod.snd (c1.symm.trans c2)
    simp only [cell] at e1 e2 ⊢
    ext
    · simp only [Prod.fst_zero]; linear_combination e1
    · simp only [Prod.snd_zero]; linear_combination e2
  have key : ∀ e ∈ unitSteps, ∀ f ∈ unitSteps, |e.1| + |e.2| = 1 ∧ |f.1| + |f.2| = 1 := by decide
  have k := key e he f hf
  have hz := cell_zero hp hq hcop ho h0 (by
    have t1 : |a - e.1 - (a' - f.1)| ≤ |a| + |e.1| + (|a'| + |f.1|) :=
      (tri _ _).trans (add_le_add (tri _ _) (tri _ _))
    have t2 : |b - e.2 - (b' - f.2)| ≤ |b| + |e.2| + (|b'| + |f.2|) :=
      (tri _ _).trans (add_le_add (tri _ _) (tri _ _))
    linarith [k.1, k.2])
  have hout : ¬ (|a - e.1| ≤ 1 ∧ |b - e.2| ≤ 1) := fun h => hc ⟨_, _, _, _, h.1, h.2, c1⟩
  have fin : ∀ a ∈ Finset.Icc (-1 : ℤ) 1, ∀ b ∈ Finset.Icc (-1 : ℤ) 1,
      ∀ e ∈ unitSteps, ∀ f ∈ unitSteps, ¬ (|a - e.1| ≤ 1 ∧ |b - e.2| ≤ 1) →
      |a - e.1 + f.1| ≤ 1 → |b - e.2 + f.2| ≤ 1 → e = f := by decide
  refine fin a (small_cases ha) b (small_cases hb) e he f hf hout ?_ ?_
  · rw [show a - e.1 + f.1 = a' by linarith [hz.1]]; exact ha'
  · rw [show b - e.2 + f.2 = b' by linarith [hz.2]]; exact hb'

/-- The eight moves of the leaper, written with the unit steps. -/
theorem leaper_neighbour {p q : ℕ} {c d : ℤ × ℤ} (h : (leaper p q).Adj c d) :
    ∃ e ∈ unitSteps, d = c + mv p q e ∨ d = c + mv q p e := by
  obtain ⟨_, h⟩ := h
  have hp : (0 : ℤ) ≤ p := Int.natCast_nonneg p
  have hq : (0 : ℤ) ≤ q := Int.natCast_nonneg q
  have s : ∀ {x y : ℤ}, 0 ≤ y → |x| = y → x = y ∨ x = -y := fun hy h => (abs_eq hy).mp h
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rcases s hp h1 with h1 | h1 <;> rcases s hq h2 with h2 | h2
    · exact ⟨(1, 0), by decide, Or.inl (by ext <;> simp [mv] <;> linarith)⟩
    · exact ⟨(0, -1), by decide, Or.inl (by ext <;> simp [mv] <;> linarith)⟩
    · exact ⟨(0, 1), by decide, Or.inl (by ext <;> simp [mv] <;> linarith)⟩
    · exact ⟨(-1, 0), by decide, Or.inl (by ext <;> simp [mv] <;> linarith)⟩
  · rcases s hq h1 with h1 | h1 <;> rcases s hp h2 with h2 | h2
    · exact ⟨(1, 0), by decide, Or.inr (by ext <;> simp [mv] <;> linarith)⟩
    · exact ⟨(0, -1), by decide, Or.inr (by ext <;> simp [mv] <;> linarith)⟩
    · exact ⟨(0, 1), by decide, Or.inr (by ext <;> simp [mv] <;> linarith)⟩
    · exact ⟨(-1, 0), by decide, Or.inr (by ext <;> simp [mv] <;> linarith)⟩

/-- The set `C` on which the colours are exchanged: the cells `a (p,q) + b (-p,q) + m (q,p) +
n (-q,p)` with `a, b ∈ {-1,0,1}` or with `m, n ∈ {-1,0,1}`. -/
def swapSet (p q : ℤ) : Set (ℤ × ℤ) := strip p q ∪ strip q p

/-- The colour of a cell. -/
def cellSign (c : ℤ × ℤ) : ℤ := sgn (c.1 + c.2)

/-- The pseudosnake of the `(p,q)`-leaper. -/
def leaperSet (p q : ℕ) : Set (ℤ × ℤ) := exchange cellSign (swapSet p q)

theorem cellSign_adj {p q : ℕ} (ho : Odd (p + q)) (c d : ℤ × ℤ) (h : (leaper p q).Adj c d) :
    cellSign d = -cellSign c := by
  refine sgn_of_odd ?_
  obtain ⟨k, hk⟩ := ho
  have hk' : (p : ℤ) + q = 2 * k + 1 := by exact_mod_cast hk
  obtain ⟨e, he, h | h⟩ := leaper_neighbour h
  all_goals
    simp only [unitSteps, Finset.mem_insert, Finset.mem_singleton] at he
    rw [Int.odd_iff]
    rcases he with rfl | rfl | rfl | rfl <;> simp [h, mv] <;> omega

/-- The neighbours of a cell with a property `P` that hold for few steps. -/
theorem few_neighbours {p q : ℕ} (c : ℤ × ℤ) (P : Set (ℤ × ℤ)) (A B : Finset (ℤ × ℤ))
    (hA : ∀ e ∈ unitSteps, c + mv p q e ∈ P → e ∈ A)
    (hB : ∀ e ∈ unitSteps, c + mv q p e ∈ P → e ∈ B) (hAB : A.card + B.card ≤ 2) :
    ((leaper p q).neighborSet c ∩ P).encard ≤ (2 : ℕ) := by
  classical
  set F := (A.image fun e => c + mv p q e) ∪ (B.image fun e => c + mv q p e) with hF
  have hcard : F.card ≤ 2 :=
    ((Finset.card_union_le _ _).trans (add_le_add Finset.card_image_le Finset.card_image_le)).trans
      hAB
  have hsub : (leaper p q).neighborSet c ∩ P ⊆ (F : Set (ℤ × ℤ)) := by
    rintro d ⟨hd, hdP⟩
    obtain ⟨e, he, h | h⟩ := leaper_neighbour hd
    · exact Finset.mem_coe.mpr (Finset.mem_union_left _
        (Finset.mem_image.mpr ⟨e, hA e he (h ▸ hdP), h.symm⟩))
    · exact Finset.mem_coe.mpr (Finset.mem_union_right _
        (Finset.mem_image.mpr ⟨e, hB e he (h ▸ hdP), h.symm⟩))
  calc ((leaper p q).neighborSet c ∩ P).encard ≤ (F : Set (ℤ × ℤ)).encard :=
        Set.encard_le_encard hsub
    _ = F.card := Set.encard_coe_eq_coe_finsetCard F
    _ ≤ (2 : ℕ) := by exact_mod_cast hcard

theorem leaperSet_maxDeg {p q : ℕ} (hp : 4 ≤ p) (hq : 4 ≤ q) (hc : Nat.Coprime p q)
    (ho : Odd (p + q)) : MaxDeg (leaper p q) (leaperSet p q) 2 := by
  classical
  have hp' : (4 : ℤ) ≤ p := by exact_mod_cast hp
  have hq' : (4 : ℤ) ≤ q := by exact_mod_cast hq
  have hc' : IsCoprime (p : ℤ) q := Nat.isCoprime_iff_coprime.mpr hc
  have ho' : Odd ((p : ℤ) + q) := by exact_mod_cast ho
  have ho'' : Odd ((q : ℤ) + p) := by rwa [add_comm]
  refine sides_lemma_graph _ cellSign (cellSign_adj ho) _ 2 ?_ ?_
  · intro c hcC
    rw [Set.sdiff_eq]
    by_cases hV : c ∈ strip p q
    · by_cases hF : c ∈ strip q p
      · refine few_neighbours c _ ∅ ∅ (fun e _ h => ?_) (fun e _ h => ?_) (by simp)
        · exact absurd (Or.inr ((strip_stay q p c e).mpr hF)) h
        · exact absurd (Or.inl ((strip_stay p q c e).mpr hV)) h
      · refine few_neighbours c _ (unitSteps.filter fun e => c + mv p q e ∉ strip p q) ∅
          (fun e he h => ?_) (fun e _ h => ?_) (by simpa using strip_out p q c hV)
        · exact Finset.mem_filter.mpr ⟨he, fun h' => h (Or.inl h')⟩
        · exact absurd (Or.inl ((strip_stay p q c e).mpr hV)) h
    · have hF : c ∈ strip q p := hcC.resolve_left hV
      refine few_neighbours c _ ∅ (unitSteps.filter fun e => c + mv q p e ∉ strip q p)
          (fun e _ h => ?_) (fun e he h => ?_) (by simpa using strip_out q p c hF)
      · exact absurd (Or.inr ((strip_stay q p c e).mpr hF)) h
      · exact Finset.mem_filter.mpr ⟨he, fun h' => h (Or.inr h')⟩
  · intro c hcC
    have hV : c ∉ strip p q := fun h => hcC (Or.inl h)
    have hF : c ∉ strip q p := fun h => hcC (Or.inr h)
    refine few_neighbours c _ (unitSteps.filter fun e => c + mv p q e ∈ strip p q)
      (unitSteps.filter fun e => c + mv q p e ∈ strip q p) (fun e he h => ?_) (fun e he h => ?_)
      (add_le_add (strip_in hp' hq' hc' ho' c hV) (strip_in hq' hp' hc'.symm ho'' c hF))
    · refine Finset.mem_filter.mpr ⟨he, h.resolve_right fun h' => hF ?_⟩
      exact (strip_stay q p c e).mp h'
    · refine Finset.mem_filter.mpr ⟨he, h.resolve_left fun h' => hV ?_⟩
      exact (strip_stay p q c e).mp h'


/-! ### Periodic sets of cells -/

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


/-- The residues of a cell. -/
def red (N : ℕ) (c : ℤ × ℤ) : ZMod N × ZMod N := ((c.1 : ZMod N), (c.2 : ZMod N))

/-- The cells whose residues modulo `N` form a member of `A`. -/
def lift2 (N : ℕ) (A : Finset (ZMod N × ZMod N)) : Set (ℤ × ℤ) := {c | red N c ∈ A}

/-- A set of cells with period `N` in both directions has the density `|A| / N^2`, where `A` is
the set of its residues. -/
theorem periodic_density2 (N : ℕ) [NeZero N] (A : Finset (ZMod N × ZMod N)) :
    HasDensity2 (lift2 N A) (A.card / (N : ℝ) ^ 2) := by
  classical
  have hcount : ∀ T : ℕ, (((board T : Set (ℤ × ℤ)) ∩ lift2 N A).ncard : ℝ)
      = ∑ g ∈ A, (cnt N g.1 T : ℝ) * cnt N g.2 T := by
    intro T
    have e : ((board T : Set (ℤ × ℤ)) ∩ lift2 N A)
        = ((board T).filter fun x => red N x ∈ A : Finset (ℤ × ℤ)) := by
      ext x; simp [lift2]
    rw [e, Set.ncard_coe_finset,
      Finset.card_eq_sum_card_fiberwise (f := red N) (t := A)
        (fun x hx => by simpa using (Finset.mem_filter.mp (Finset.mem_coe.mp hx)).2)]
    push_cast
    refine Finset.sum_congr rfl fun g hg => ?_
    have e2 : (((board T).filter fun x => red N x ∈ A).filter fun x => red N x = g)
        = ((Finset.Ico (0 : ℤ) T).filter fun x : ℤ => (x : ZMod N) = g.1) ×ˢ
          ((Finset.Ico (0 : ℤ) T).filter fun x : ℤ => (x : ZMod N) = g.2) := by
      ext x
      simp only [Finset.mem_filter, board, Finset.mem_product]
      constructor
      · rintro ⟨⟨h1, _⟩, h3⟩
        exact ⟨⟨h1.1, congrArg Prod.fst h3⟩, ⟨h1.2, congrArg Prod.snd h3⟩⟩
      · rintro ⟨h1, h2⟩
        have h3 : red N x = g := Prod.ext h1.2 h2.2
        exact ⟨⟨⟨h1.1, h2.1⟩, h3 ▸ hg⟩, h3⟩
    rw [e2, Finset.card_product]
    push_cast
    rfl
  unfold HasDensity2
  have hfun : (fun T : ℕ => (((board T : Set (ℤ × ℤ)) ∩ lift2 N A).ncard : ℝ) / (T : ℝ) ^ 2)
      = fun T : ℕ => ∑ g ∈ A, ((cnt N g.1 T : ℝ) / T) * ((cnt N g.2 T : ℝ) / T) := by
    funext T
    rw [hcount, Finset.sum_div]
    refine Finset.sum_congr rfl fun g _ => ?_
    rw [div_mul_div_comm, sq]
  rw [hfun]
  have hlim : (A.card / (N : ℝ) ^ 2) = ∑ g ∈ A, (1 / (N : ℝ)) * (1 / (N : ℝ)) := by
    rw [Finset.sum_const, nsmul_eq_mul, div_mul_div_comm, sq]; ring
  rw [hlim]
  exact tendsto_finsetSum _ fun g _ => (cnt_tendsto N g.1).mul (cnt_tendsto N g.2)

theorem Ico_unique {N : ℕ} {a x y : ℤ} (hx : x ∈ Finset.Ico a (a + N))
    (hy : y ∈ Finset.Ico a (a + N)) (h : (x : ZMod N) = y) : x = y := by
  rw [Finset.mem_Ico] at hx hy
  have h4 : ((N : ℤ)) ∣ x - y := ((ZMod.intCast_eq_intCast_iff _ _ _).mp h).symm.dvd
  have h5 : x - y = 0 :=
    Int.eq_zero_of_abs_lt_dvd h4 (by rw [abs_lt]; constructor <;> linarith [hx.1, hx.2, hy.1, hy.2])
  linarith

theorem Ico_exists {N : ℕ} [NeZero N] (a : ℤ) (z : ZMod N) :
    ∃ x ∈ Finset.Ico a (a + N), (x : ZMod N) = z := by
  refine ⟨a + ((z - (a : ZMod N)).val : ℤ), ?_, by push_cast; simp⟩
  have h := ZMod.val_lt (z - (a : ZMod N))
  have h' : ((z - (a : ZMod N)).val : ℤ) < N := by exact_mod_cast h
  rw [Finset.mem_Ico]
  constructor
  · linarith [Int.natCast_nonneg (z - (a : ZMod N)).val]
  · linarith

/-- Every square with side `N`, at any position, holds exactly `|A|` cells of the set. -/
theorem period_count2 (N : ℕ) [NeZero N] (A : Finset (ZMod N × ZMod N)) (a b : ℤ) :
    (((Finset.Ico a (a + N) ×ˢ Finset.Ico b (b + N) : Finset (ℤ × ℤ)) : Set (ℤ × ℤ))
      ∩ lift2 N A).ncard = A.card := by
  classical
  have e : (((Finset.Ico a (a + N) ×ˢ Finset.Ico b (b + N) : Finset (ℤ × ℤ)) : Set (ℤ × ℤ))
      ∩ lift2 N A) = ((Finset.Ico a (a + N) ×ˢ Finset.Ico b (b + N)).filter
          fun x => red N x ∈ A : Finset (ℤ × ℤ)) := by
    ext x; simp [lift2]
  rw [e, Set.ncard_coe_finset]
  refine Finset.card_bij (fun x _ => red N x) ?_ ?_ ?_
  · intro x hx
    exact (Finset.mem_filter.mp hx).2
  · intro x hx y hy hxy
    have h1 := Finset.mem_product.mp (Finset.mem_filter.mp hx).1
    have h2 := Finset.mem_product.mp (Finset.mem_filter.mp hy).1
    exact Prod.ext (Ico_unique h1.1 h2.1 (congrArg Prod.fst hxy))
      (Ico_unique h1.2 h2.2 (congrArg Prod.snd hxy))
  · intro g hg
    obtain ⟨x, hx, hx'⟩ := Ico_exists a g.1
    obtain ⟨y, hy, hy'⟩ := Ico_exists b g.2
    have hr : red N (x, y) = g := Prod.ext hx' hy'
    exact ⟨(x, y), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hx, hy⟩, hr ▸ hg⟩, hr⟩

/-! ### The number of cells in a period -/

theorem red_add (N : ℕ) (c d : ℤ × ℤ) : red N (c + d) = red N c + red N d := by
  unfold red; ext <;> simp

theorem red_eq {N : ℕ} {c d : ℤ × ℤ} (h : red N c = red N d) :
    ∃ i j : ℤ, c = d + ((N : ℤ) * i, (N : ℤ) * j) := by
  have h1 := (ZMod.intCast_eq_intCast_iff _ _ _).mp (congrArg Prod.fst h)
  have h2 := (ZMod.intCast_eq_intCast_iff _ _ _).mp (congrArg Prod.snd h)
  obtain ⟨i, hi⟩ := h1.symm.dvd
  obtain ⟨j, hj⟩ := h2.symm.dvd
  exact ⟨i, j, by ext <;> simp <;> linarith⟩

theorem red_surj (N : ℕ) (g : ZMod N × ZMod N) : ∃ c, red N c = g := by
  obtain ⟨x, hx⟩ := ZMod.intCast_surjective g.1
  obtain ⟨y, hy⟩ := ZMod.intCast_surjective g.2
  exact ⟨(x, y), Prod.ext hx hy⟩

/-- A set of cells with period `N` in both directions. -/
def Periodic2 (N : ℕ) (P : Set (ℤ × ℤ)) : Prop :=
  ∀ (c : ℤ × ℤ) (i j : ℤ), c + ((N : ℤ) * i, (N : ℤ) * j) ∈ P ↔ c ∈ P

/-- The residues of the members of `P`. -/
def quot2 (N : ℕ) (P : Set (ℤ × ℤ)) : Set (ZMod N × ZMod N) := {g | ∃ c ∈ P, red N c = g}

theorem mem_quot2 {N : ℕ} {P : Set (ℤ × ℤ)} (hP : Periodic2 N P) (c : ℤ × ℤ) :
    red N c ∈ quot2 N P ↔ c ∈ P := by
  constructor
  · rintro ⟨d, hd, h⟩
    obtain ⟨i, j, rfl⟩ := red_eq h
    exact (hP c i j).mp hd
  · exact fun h => ⟨c, h, rfl⟩

theorem sgn_even_mul (x y : ℤ) : sgn (x + 2 * y) = sgn x := by
  have h : sgn (2 * y) = 1 := by simp [sgn]
  rw [sgn_add, h, mul_one]

/-- The colour of a pair of residues modulo an even number. -/
noncomputable def resSign (N : ℕ) (g : ZMod N × ZMod N) : ℤ := cellSign (g.1.cast, g.2.cast)

theorem resSign_red {N : ℕ} (hN : Even N) (c : ℤ × ℤ) : resSign N (red N c) = cellSign c := by
  have h : red N ((red N c).1.cast, (red N c).2.cast) = red N c := by
    unfold red; ext <;> simp
  obtain ⟨i, j, h⟩ := red_eq h
  obtain ⟨M, hM⟩ := hN
  unfold resSign
  rw [h]
  unfold cellSign
  have e : (c + ((N : ℤ) * i, (N : ℤ) * j)).1 + (c + ((N : ℤ) * i, (N : ℤ) * j)).2
      = c.1 + c.2 + 2 * (M * i + M * j) := by
    rw [hM]; simp; ring
  rw [e, sgn_even_mul]

/-- If a move of odd coordinate sum preserves `D`, the two colours are balanced on `D`. -/
theorem balanced {N : ℕ} [NeZero N] (hN : Even N) (D : Set (ℤ × ℤ)) (hD : Periodic2 N D)
    (w : ℤ × ℤ) (hw : Odd (w.1 + w.2)) (hDw : ∀ c, c + w ∈ D ↔ c ∈ D) :
    ∑ g, resSign N g * (quot2 N D).indicator 1 g = 0 := by
  classical
  have h := Equiv.sum_comp (Equiv.addRight (red N w))
    fun g => resSign N g * (quot2 N D).indicator (1 : ZMod N × ZMod N → ℤ) g
  have h2 : ∀ g, resSign N (g + red N w) * (quot2 N D).indicator 1 (g + red N w)
      = -(resSign N g * (quot2 N D).indicator (1 : ZMod N × ZMod N → ℤ) g) := by
    intro g
    obtain ⟨c, rfl⟩ := red_surj N g
    have e1 : resSign N (red N c + red N w) = -resSign N (red N c) := by
      rw [← red_add, resSign_red hN, resSign_red hN]
      refine sgn_of_odd ?_
      have : (c + w).1 + (c + w).2 - (c.1 + c.2) = w.1 + w.2 := by simp; ring
      rw [this]; exact hw
    have e2 : (red N c + red N w ∈ quot2 N D) ↔ red N c ∈ quot2 N D := by
      rw [← red_add, mem_quot2 hD, mem_quot2 hD, hDw]
    rw [e1]
    by_cases hc : red N c ∈ quot2 N D
    · simp [Set.indicator, hc, e2]
    · simp [Set.indicator, hc, e2]
  simp only [Equiv.coe_addRight, h2, Finset.sum_neg_distrib] at h
  omega

theorem cell_shift (p q a b m n i j : ℤ) :
    cell p q a b m n + (2 * p * q * i, 2 * p * q * j)
      = cell p q a b (m + p * i + q * j) (n - p * i + q * j) := by
  unfold cell; ext <;> simp <;> ring

theorem strip_periodic (p q : ℕ) : Periodic2 (2 * p * q) (strip p q) := by
  have key : ∀ (c : ℤ × ℤ) (i j : ℤ), c ∈ strip p q →
      c + (((2 * p * q : ℕ) : ℤ) * i, ((2 * p * q : ℕ) : ℤ) * j) ∈ strip p q := by
    rintro c i j ⟨a, b, m, n, ha, hb, rfl⟩
    refine ⟨a, b, m + p * i + q * j, n - p * i + q * j, ha, hb, ?_⟩
    rw [← cell_shift]; push_cast; rfl
  intro c i j
  refine ⟨fun h => ?_, key c i j⟩
  have := key _ (-i) (-j) h
  convert this using 1
  ext <;> simp

theorem strip_periodic' (p q : ℕ) : Periodic2 (2 * p * q) (strip q p) := by
  rw [show 2 * p * q = 2 * q * p by ring]; exact strip_periodic q p

theorem swapSet_periodic (p q : ℕ) : Periodic2 (2 * p * q) (swapSet p q) := fun c i j =>
  or_congr (strip_periodic p q c i j) (strip_periodic' p q c i j)

theorem both_periodic (p q : ℕ) : Periodic2 (2 * p * q) (strip p q ∩ strip q p) := fun c i j =>
  and_congr (strip_periodic p q c i j) (strip_periodic' p q c i j)

/-- The points of `{-1,0,1}^4`. -/
def four : Finset (ℤ × ℤ × ℤ × ℤ) :=
  Finset.Icc (-1) 1 ×ˢ Finset.Icc (-1) 1 ×ˢ Finset.Icc (-1) 1 ×ˢ Finset.Icc (-1) 1

theorem mem_four {t : ℤ × ℤ × ℤ × ℤ} :
    t ∈ four ↔ |t.1| ≤ 1 ∧ |t.2.1| ≤ 1 ∧ |t.2.2.1| ≤ 1 ∧ |t.2.2.2| ≤ 1 := by
  simp only [four, Finset.mem_product, Finset.mem_Icc, abs_le]

theorem cell_sub (p q a b m n a' b' m' n' : ℤ) : cell p q a b m n - cell p q a' b' m' n'
    = cell p q (a - a') (b - b') (m - m') (n - n') := by
  unfold cell; ext <;> simp <;> ring

/-- Both strips meet, modulo `2pq`, in the images of `{-1,0,1}^4`. -/
theorem both_eq {p q : ℕ} (hp : 4 ≤ p) (hq : 4 ≤ q) (hc : Nat.Coprime p q) (ho : Odd (p + q))
    (c : ℤ × ℤ) : c ∈ strip p q ∩ strip q p ↔
      ∃ t ∈ four, red (2 * p * q) (cell p q t.1 t.2.1 t.2.2.1 t.2.2.2) = red (2 * p * q) c := by
  have hp0 : (p : ℤ) ≠ 0 := by have : (4 : ℤ) ≤ p := by exact_mod_cast hp
                               omega
  have hq0 : (q : ℤ) ≠ 0 := by have : (4 : ℤ) ≤ q := by exact_mod_cast hq
                               omega
  have hc' : IsCoprime (p : ℤ) q := Nat.isCoprime_iff_coprime.mpr hc
  have ho' : Odd ((p : ℤ) + q) := by exact_mod_cast ho
  constructor
  · rintro ⟨⟨a, b, m, n, ha, hb, h1⟩, ⟨m', n', a', b', hm, hn, h2⟩⟩
    rw [cell_swap] at h2
    refine ⟨(a, b, m', n'), mem_four.mpr ⟨ha, hb, hm, hn⟩, ?_⟩
    have e := h1.symm.trans h2
    have e1 : (p : ℤ) * (a - b) + q * (m - n) = p * (a' - b') + q * (m' - n') :=
      congrArg Prod.fst e
    have e2 : (q : ℤ) * (a + b) + p * (m + n) = q * (a' + b') + p * (m' + n') :=
      congrArg Prod.snd e
    obtain ⟨β, hβ⟩ : (q : ℤ) ∣ (a - a') - (b - b') :=
      hc'.symm.dvd_of_dvd_mul_left ⟨(m' - n') - (m - n), by linarith⟩
    obtain ⟨α, hα⟩ : (p : ℤ) ∣ (a - a') + (b - b') :=
      hc'.dvd_of_dvd_mul_left ⟨(m' + n') - (m + n), by linarith⟩
    have h3 : (m - n) - (m' - n') = -(p * β) := by
      have : (q : ℤ) * ((m - n) - (m' - n') + p * β) = 0 := by linear_combination e1 - p * hβ
      rcases mul_eq_zero.mp this with h | h
      · exact absurd h hq0
      · linarith
    have h4 : (m + n) - (m' + n') = -(q * α) := by
      have : (p : ℤ) * ((m + n) - (m' + n') + q * α) = 0 := by linear_combination e2 - q * hα
      rcases mul_eq_zero.mp this with h | h
      · exact absurd h hp0
      · linarith
    obtain ⟨⟨i, hi⟩, ⟨j, hj⟩⟩ := parity_aux ho' (α := β) (β := α) (b := b - b') (n := n - n')
      (by linarith) (by linarith)
    refine Prod.ext ?_ ?_
    · refine (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).mpr ⟨-i, ?_⟩
      rw [h1]; simp only [cell]; push_cast
      rw [hi] at h3
      linear_combination (q : ℤ) * h3
    · refine (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).mpr ⟨-j, ?_⟩
      rw [h1]; simp only [cell]; push_cast
      rw [hj] at h4
      linear_combination (p : ℤ) * h4
  · rintro ⟨t, ht, h⟩
    rw [mem_four] at ht
    rw [← mem_quot2 (both_periodic p q), ← h, mem_quot2 (both_periodic p q)]
    exact ⟨⟨_, _, _, _, ht.1, ht.2.1, rfl⟩, ⟨_, _, _, _, ht.2.2.1, ht.2.2.2, cell_swap ..⟩⟩

theorem four_inj {p q : ℕ} (hp : 4 ≤ p) (hq : 4 ≤ q) (hc : Nat.Coprime p q) (ho : Odd (p + q))
    (t : ℤ × ℤ × ℤ × ℤ) (ht : t ∈ four) (u : ℤ × ℤ × ℤ × ℤ) (hu : u ∈ four)
    (h : red (2 * p * q) (cell p q t.1 t.2.1 t.2.2.1 t.2.2.2)
      = red (2 * p * q) (cell p q u.1 u.2.1 u.2.2.1 u.2.2.2)) : t = u := by
  have hp' : (4 : ℤ) ≤ p := by exact_mod_cast hp
  have hq' : (4 : ℤ) ≤ q := by exact_mod_cast hq
  have hc' : IsCoprime (p : ℤ) q := Nat.isCoprime_iff_coprime.mpr hc
  have ho' : Odd ((p : ℤ) + q) := by exact_mod_cast ho
  obtain ⟨a, b, m, n⟩ := t
  obtain ⟨a', b', m', n'⟩ := u
  rw [mem_four] at ht hu
  simp only at ht hu h
  have small : ∀ {x y z w : ℤ}, |x| ≤ 1 → |y| ≤ 1 → |z| ≤ 1 → |w| ≤ 1 →
      |x - y| + |z - w| ≤ 7 := by
    intro x y z w hx hy hz hw
    have := tri x y
    have := tri z w
    linarith
  obtain ⟨i, j, h1⟩ := red_eq h
  have e1 : cell p q (a - a') (b - b') (m - (m' + p * i + q * j)) (n - (n' - p * i + q * j)) = 0 := by
    rw [← cell_sub, ← cell_shift, h1]; push_cast; exact sub_self _
  have h2 : red (2 * q * p) (cell q p m n a b) = red (2 * q * p) (cell q p m' n' a' b') := by
    rw [show 2 * q * p = 2 * p * q by ring, cell_swap (q : ℤ) p m n, cell_swap (q : ℤ) p m' n']
    exact h
  obtain ⟨i', j', h3⟩ := red_eq h2
  have e2 : cell q p (m - m') (n - n') (a - (a' + q * i' + p * j')) (b - (b' - q * i' + p * j'))
      = 0 := by
    rw [← cell_sub, ← cell_shift, h3]; push_cast; exact sub_self _
  have z1 := cell_zero hp' hq' hc' ho' e1 (small ht.1 hu.1 ht.2.1 hu.2.1)
  have z2 := cell_zero hq' hp' hc'.symm (by rwa [add_comm]) e2
    (small ht.2.2.1 hu.2.2.1 ht.2.2.2 hu.2.2.2)
  have g1 : a = a' := by linarith [z1.1]
  have g2 : b = b' := by linarith [z1.2]
  have g3 : m = m' := by linarith [z2.1]
  have g4 : n = n' := by linarith [z2.2]
  rw [g1, g2, g3, g4]

theorem cellSign_cell {p q : ℕ} (ho : Odd (p + q)) (a b m n : ℤ) :
    cellSign (cell p q a b m n) = sgn (a + b + m + n) := by
  obtain ⟨k, hk⟩ := ho
  have hk' : (p : ℤ) + q = 2 * k + 1 := by exact_mod_cast hk
  rw [← sgn_even_mul (a + b + m + n) (k * a + (k - p) * b + k * m + (k - q) * n)]
  unfold cellSign cell
  congr 1
  linear_combination (a + b + m + n) * hk'

theorem four_sum : ∑ t ∈ four, sgn (t.1 + t.2.1 + t.2.2.1 + t.2.2.2) = 1 := by decide +kernel

theorem both_sum {p q : ℕ} (hp : 4 ≤ p) (hq : 4 ≤ q) (hc : Nat.Coprime p q) (ho : Odd (p + q))
    [NeZero (2 * p * q)] : ∑ g, resSign (2 * p * q) g *
      (quot2 (2 * p * q) (strip p q ∩ strip q p)).indicator 1 g = 1 := by
  classical
  have hN : Even (2 * p * q) := ⟨p * q, by ring⟩
  have e : ∀ g, resSign (2 * p * q) g *
      (quot2 (2 * p * q) (strip p q ∩ strip q p)).indicator (1 : ZMod (2 * p * q) × ZMod (2 * p * q) → ℤ) g
      = if g ∈ four.image (fun t => red (2 * p * q) (cell p q t.1 t.2.1 t.2.2.1 t.2.2.2))
        then resSign (2 * p * q) g else 0 := by
    intro g
    obtain ⟨c, rfl⟩ := red_surj _ g
    have h : red (2 * p * q) c ∈ quot2 (2 * p * q) (strip p q ∩ strip q p) ↔
        red (2 * p * q) c ∈
          four.image (fun t => red (2 * p * q) (cell p q t.1 t.2.1 t.2.2.1 t.2.2.2)) := by
      rw [mem_quot2 (both_periodic p q), both_eq hp hq hc ho, Finset.mem_image]
    by_cases hh : red (2 * p * q) c ∈ quot2 (2 * p * q) (strip p q ∩ strip q p)
    · rw [ite_eq_left (h.mp hh), Set.indicator_of_mem hh]; simp
    · rw [ite_eq_right (fun h' => hh (h.mpr h')), Set.indicator_of_notMem hh]; simp
  rw [Finset.sum_congr rfl fun g _ => e g, ← Finset.sum_filter, Finset.filter_mem_eq_inter,
    Finset.univ_inter, Finset.sum_image fun t ht u hu => four_inj hp hq hc ho t ht u hu, ← four_sum]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [resSign_red hN, cellSign_cell ho]

/-- The residues of the pseudosnake modulo `2pq`. -/
noncomputable def leaperRes (p q : ℕ) [NeZero (2 * p * q)] :
    Finset (ZMod (2 * p * q) × ZMod (2 * p * q)) := by
  classical
  exact Finset.univ.filter fun g =>
    g ∈ exchange (resSign (2 * p * q)) (quot2 (2 * p * q) (swapSet p q))

theorem mem_leaperRes (p q : ℕ) [NeZero (2 * p * q)] (g : ZMod (2 * p * q) × ZMod (2 * p * q)) :
    g ∈ leaperRes p q ↔
      g ∈ exchange (resSign (2 * p * q)) (quot2 (2 * p * q) (swapSet p q)) := by
  simp [leaperRes]

theorem leaperSet_eq_lift2 (p q : ℕ) [NeZero (2 * p * q)] :
    leaperSet p q = lift2 (2 * p * q) (leaperRes p q) := by
  have hN : Even (2 * p * q) := ⟨p * q, by ring⟩
  ext c
  simp only [leaperSet, lift2, Set.mem_ofPred_eq, mem_leaperRes]
  simp only [exchange, Set.mem_ofPred_eq, mem_quot2 (swapSet_periodic p q), resSign_red hN]

theorem leaperRes_card {p q : ℕ} (hp : 4 ≤ p) (hq : 4 ≤ q) (hc : Nat.Coprime p q)
    (ho : Odd (p + q)) [NeZero (2 * p * q)] : (leaperRes p q).card = 2 * p ^ 2 * q ^ 2 + 1 := by
  classical
  have hN : Even (2 * p * q) := ⟨p * q, by ring⟩
  have ho' : Odd ((p : ℤ) + q) := by exact_mod_cast ho
  have h := exchange_count (resSign (2 * p * q)) (fun g => sgn_cases _)
    (quot2 (2 * p * q) (swapSet p q)) Finset.univ
  have e : ((Finset.univ : Finset (ZMod (2 * p * q) × ZMod (2 * p * q))) : Set _) ∩
      exchange (resSign (2 * p * q)) (quot2 (2 * p * q) (swapSet p q))
      = (leaperRes p q : Set (ZMod (2 * p * q) × ZMod (2 * p * q))) := by
    ext g; simp [leaperRes]
  rw [e, Set.ncard_coe_finset] at h
  have s0 := balanced hN Set.univ (fun _ _ _ => by simp) ((q : ℤ), (p : ℤ))
    (by simpa [add_comm] using ho') (by simp)
  have q0 : quot2 (2 * p * q) Set.univ = Set.univ :=
    Set.eq_univ_of_forall fun g => (red_surj _ g).imp fun c hc => ⟨trivial, hc⟩
  have s0' : ∑ g, resSign (2 * p * q) g = 0 := by
    rw [q0] at s0; simpa using s0
  have s1 := balanced hN (strip p q) (strip_periodic p q) (mv q p (1, 0))
    (by simpa [mv, add_comm] using ho') (fun c => strip_stay p q c (1, 0))
  have s2 := balanced hN (strip q p) (strip_periodic' p q) (mv p q (1, 0))
    (by simpa [mv] using ho') (fun c => strip_stay q p c (1, 0))
  have s3 := both_sum hp hq hc ho
  have s4 : ∑ g, resSign (2 * p * q) g *
      (quot2 (2 * p * q) (swapSet p q)).indicator (1 : ZMod (2 * p * q) × ZMod (2 * p * q) → ℤ) g = -1 := by
    have : ∀ g, resSign (2 * p * q) g *
        (quot2 (2 * p * q) (swapSet p q)).indicator (1 : ZMod (2 * p * q) × ZMod (2 * p * q) → ℤ) g
        = resSign (2 * p * q) g * (quot2 (2 * p * q) (strip p q)).indicator 1 g
          + resSign (2 * p * q) g * (quot2 (2 * p * q) (strip q p)).indicator 1 g
          - resSign (2 * p * q) g *
            (quot2 (2 * p * q) (strip p q ∩ strip q p)).indicator 1 g := by
      intro g
      obtain ⟨c, rfl⟩ := red_surj _ g
      have m1 : red (2 * p * q) c ∈ quot2 (2 * p * q) (swapSet p q) ↔
          c ∈ strip p q ∨ c ∈ strip q p := mem_quot2 (swapSet_periodic p q) c
      have m2 : red (2 * p * q) c ∈ quot2 (2 * p * q) (strip p q ∩ strip q p) ↔
          c ∈ strip p q ∧ c ∈ strip q p := mem_quot2 (both_periodic p q) c
      simp only [Set.indicator, m1, m2, mem_quot2 (strip_periodic p q),
        mem_quot2 (strip_periodic' p q)]
      by_cases h1 : c ∈ strip p q <;> by_cases h2 : c ∈ strip q p <;> simp [h1, h2]
    rw [Finset.sum_congr rfl fun g _ => this g, Finset.sum_sub_distrib, Finset.sum_add_distrib,
      s1, s2, s3]
    norm_num
  rw [s0', s4, Finset.card_univ, Fintype.card_prod, ZMod.card] at h
  push_cast at h
  have h' : ((leaperRes p q).card : ℤ) = 2 * p ^ 2 * q ^ 2 + 1 := by nlinarith [h]
  exact_mod_cast h'

/-- For `4 ≤ p < q`, `p` and `q` coprime and `p + q` odd, the explicit set `leaperSet p q` is a
pseudosnake of the `(p,q)`-leaper. It has period `2pq` in both directions, every square with
side `2pq` holds `2p^2q^2 + 1` of its `4p^2q^2` cells, and its density is `1/2 + 1/(4p^2q^2)`. -/
theorem leaper_ge4 (p q : ℕ) (hp : 4 ≤ p) (hpq : p < q) (hc : Nat.Coprime p q)
    (ho : Odd (p + q)) :
    MaxDeg (leaper p q) (leaperSet p q) 2 ∧
    (∀ (c : ℤ × ℤ) (i j : ℤ),
      c + (2 * p * q * i, 2 * p * q * j) ∈ leaperSet p q ↔ c ∈ leaperSet p q) ∧
    (∀ a b : ℤ, (((Finset.Ico a (a + 2 * p * q) ×ˢ Finset.Ico b (b + 2 * p * q) :
      Finset (ℤ × ℤ)) : Set (ℤ × ℤ)) ∩ leaperSet p q).ncard = 2 * p ^ 2 * q ^ 2 + 1) ∧
    HasDensity2 (leaperSet p q) (1 / 2 + 1 / (4 * (p : ℝ) ^ 2 * (q : ℝ) ^ 2)) := by
  have hq : 4 ≤ q := by omega
  have : NeZero (2 * p * q) := ⟨by positivity⟩
  refine ⟨leaperSet_maxDeg hp hq hc ho, fun c i j => ?_, fun a b => ?_, ?_⟩
  · rw [leaperSet_eq_lift2]
    unfold lift2
    rw [Set.mem_ofPred_eq, Set.mem_ofPred_eq, red_add]
    have : red (2 * p * q) (2 * p * q * i, 2 * p * q * j) = 0 := by
      have h0 : ((2 * p * q : ℕ) : ZMod (2 * p * q)) = 0 := ZMod.natCast_self _
      push_cast at h0
      unfold red; push_cast; rw [h0]; simp
    rw [this, add_zero]
  · have h := period_count2 (2 * p * q) (leaperRes p q) a b
    rw [← leaperSet_eq_lift2, leaperRes_card hp hq hc ho] at h
    rw [show ((2 * p * q : ℕ) : ℤ) = 2 * p * q by push_cast; rfl] at h
    exact h
  · have h := periodic_density2 (2 * p * q) (leaperRes p q)
    rw [← leaperSet_eq_lift2, leaperRes_card hp hq hc ho] at h
    convert h using 1
    have h1 : (p : ℝ) ≠ 0 := by positivity
    have h2 : (q : ℝ) ≠ 0 := by positivity
    push_cast
    field_simp
    ring

/-- The same bound for boards: for every `ε > 0` and all large `T` the board `[0,T) x [0,T)` has a
pseudosnake of the `(p,q)`-leaper with at least `(1/2 + 1/(4p^2q^2) - ε) T^2` cells. -/
theorem leaper_ge4_boards (p q : ℕ) (hp : 4 ≤ p) (hpq : p < q) (hc : Nat.Coprime p q)
    (ho : Odd (p + q)) (ε : ℝ) (hε : 0 < ε) : ∀ᶠ T : ℕ in atTop,
    ∃ F : Finset (ℤ × ℤ), F ⊆ board T ∧ MaxDeg (leaper p q) (F : Set (ℤ × ℤ)) 2 ∧
      (1 / 2 + 1 / (4 * (p : ℝ) ^ 2 * (q : ℝ) ^ 2) - ε) * (T : ℝ) ^ 2 ≤ F.card := by
  classical
  obtain ⟨hdeg, -, -, hd⟩ := leaper_ge4 p q hp hpq hc ho
  have h := hd.eventually (lt_mem_nhds (sub_lt_self _ hε))
  filter_upwards [h, eventually_gt_atTop 0] with T hT hT0
  have hT2 : (0 : ℝ) < (T : ℝ) ^ 2 := by positivity
  have e : ((board T : Set (ℤ × ℤ)) ∩ leaperSet p q)
      = ((board T).filter fun x => x ∈ leaperSet p q : Finset (ℤ × ℤ)) := by
    ext x; simp
  refine ⟨(board T).filter fun x => x ∈ leaperSet p q, Finset.filter_subset _ _, ?_, ?_⟩
  · intro x hx
    have hx' : x ∈ leaperSet p q := (Finset.mem_filter.mp (Finset.mem_coe.mp hx)).2
    refine le_trans (Set.encard_le_encard ?_) (hdeg x hx')
    exact Set.inter_subset_inter_right _ fun y hy =>
      (Finset.mem_filter.mp (Finset.mem_coe.mp hy)).2
  · rw [e, Set.ncard_coe_finset, lt_div_iff₀ hT2] at hT
    exact hT.le

/-- The example of the `(4,5)`-leaper: 801 of the 1600 cells of a period. -/
theorem leaper45 : MaxDeg (leaper 4 5) (leaperSet 4 5) 2 ∧
    (∀ (c : ℤ × ℤ) (i j : ℤ), c + (40 * i, 40 * j) ∈ leaperSet 4 5 ↔ c ∈ leaperSet 4 5) ∧
    ∀ a b : ℤ, (((Finset.Ico a (a + 40) ×ˢ Finset.Ico b (b + 40) :
      Finset (ℤ × ℤ)) : Set (ℤ × ℤ)) ∩ leaperSet 4 5).ncard = 801 := by
  obtain ⟨h1, h2, h3, -⟩ := leaper_ge4 4 5 (by norm_num) (by norm_num) (by decide) (by decide)
  have h40 : 2 * ((4 : ℕ) : ℤ) * ((5 : ℕ) : ℤ) = 40 := by norm_num
  refine ⟨h1, fun c i j => ?_, fun a b => ?_⟩
  · have h := h2 c i j
    rwa [h40] at h
  · have h := h3 a b
    rwa [h40, show 2 * 4 ^ 2 * 5 ^ 2 + 1 = 801 by norm_num] at h

end CT90

#print axioms CT90.sides_lemma_graph
#print axioms CT90.sides_lemma
#print axioms CT90.leaper_ge4
#print axioms CT90.leaper_ge4_boards
#print axioms CT90.leaper45
