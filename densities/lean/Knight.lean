import Mathlib

/-!
Pseudosnakes of the 4-cube with nine vertices, and the bound `(M+6)(N+6)/2` for pseudosnakes of
the knight on the `M x N` board.
-/

open Finset

namespace CT90

/-- `S` has maximum degree at most `n` in `G`: every vertex of `S` has at most `n` neighbours
in `S`. For `n = 2` the set `S` is a pseudosnake. -/
def MaxDeg {V : Type*} (G : SimpleGraph V) (S : Set V) (n : ℕ) : Prop :=
  ∀ x ∈ S, (G.neighborSet x ∩ S).encard ≤ n

/-! ### Bit masks

A subset of 16 labelled points is a number `m < 2^16`; the point `i` belongs to it if the bit `i`
of `m` is one. Two points are neighbours if their labels differ in one bit. -/

/-- The number of ones among the 16 lowest bits. -/
def pop (m : ℕ) : ℕ :=
  m / 2 ^ 0 % 2 + m / 2 ^ 1 % 2 + m / 2 ^ 2 % 2 + m / 2 ^ 3 % 2 + m / 2 ^ 4 % 2 + m / 2 ^ 5 % 2 +
  m / 2 ^ 6 % 2 + m / 2 ^ 7 % 2 + m / 2 ^ 8 % 2 + m / 2 ^ 9 % 2 + m / 2 ^ 10 % 2 + m / 2 ^ 11 % 2 +
  m / 2 ^ 12 % 2 + m / 2 ^ 13 % 2 + m / 2 ^ 14 % 2 + m / 2 ^ 15 % 2

theorem pop_eq (m : ℕ) : pop m = (univ.filter fun i : Fin 16 => m.testBit i = true).card := by
  have key : ∀ i : ℕ, (if m.testBit i = true then 1 else 0) = m / 2 ^ i % 2 := by
    intro i
    rw [Nat.testBit_eq_decide_div_mod_eq]
    have := Nat.mod_two_eq_zero_or_one (m / 2 ^ i)
    rcases this with h | h <;> simp [h]
  rw [Finset.card_filter]
  simp only [key]
  simp only [Fin.sum_univ_succ, Fin.val_zero, Fin.val_succ, Finset.univ_eq_empty,
    Finset.sum_empty, pop]
  ring

/-- The mask of the labels with the property `p`. -/
def maskOf (p : Fin 16 → Prop) [DecidablePred p] : ℕ := Nat.ofBits fun i : Fin 16 => decide (p i)

theorem maskOf_lt (p : Fin 16 → Prop) [DecidablePred p] : maskOf p < 65536 :=
  Nat.ofBits_lt_two_pow _

theorem testBit_maskOf (p : Fin 16 → Prop) [DecidablePred p] (i : Fin 16) :
    (maskOf p).testBit i = true ↔ p i := by
  unfold maskOf
  rw [Nat.testBit_ofBits_lt _ _ i.isLt]; simp

theorem lt_of_testBit {m i : ℕ} (hm : m < 65536) (h : m.testBit i = true) : i < 16 := by
  by_contra hi
  have h16 : (65536 : ℕ) ≤ 2 ^ i := by
    calc (65536 : ℕ) = 2 ^ 16 := by norm_num
      _ ≤ 2 ^ i := Nat.pow_le_pow_right (by norm_num) (by omega)
  rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le hm h16)] at h
  exact Bool.false_ne_true h

theorem mask_ext {m m' : ℕ} (hm : m < 65536) (hm' : m' < 65536)
    (h : ∀ i : Fin 16, m.testBit i = true ↔ m'.testBit i = true) : m = m' := by
  refine Nat.eq_of_testBit_eq fun i => Bool.eq_iff_iff.mpr ⟨fun hi => ?_, fun hi => ?_⟩
  · exact (h ⟨i, lt_of_testBit hm hi⟩).mp hi
  · exact (h ⟨i, lt_of_testBit hm' hi⟩).mpr hi

/-- A point with three of its neighbours: the mask, the point `i` and the neighbours `j, k, l`. -/
def stars : List (ℕ × Fin 16 × Fin 16 × Fin 16 × Fin 16) := [
  (23, 0, 1, 2, 4), (263, 0, 1, 2, 8), (275, 0, 1, 4, 8), (277, 0, 2, 4, 8), (43, 1, 0, 3, 5),
  (523, 1, 0, 3, 9), (547, 1, 0, 5, 9), (554, 1, 3, 5, 9), (77, 2, 3, 0, 6), (1037, 2, 3, 0, 10),
  (1100, 2, 3, 6, 10), (1093, 2, 0, 6, 10), (142, 3, 2, 1, 7), (2062, 3, 2, 1, 11),
  (2188, 3, 2, 7, 11), (2186, 3, 1, 7, 11), (113, 4, 5, 6, 0), (4208, 4, 5, 6, 12),
  (4145, 4, 5, 0, 12), (4177, 4, 6, 0, 12), (178, 5, 4, 7, 1), (8368, 5, 4, 7, 13),
  (8242, 5, 4, 1, 13), (8354, 5, 7, 1, 13), (212, 6, 7, 4, 2), (16592, 6, 7, 4, 14),
  (16580, 6, 7, 2, 14), (16468, 6, 4, 2, 14), (232, 7, 6, 5, 3), (32992, 7, 6, 5, 15),
  (32968, 7, 6, 3, 15), (32936, 7, 5, 3, 15), (5888, 8, 9, 10, 12), (1793, 8, 9, 10, 0),
  (4865, 8, 9, 12, 0), (5377, 8, 10, 12, 0), (11008, 9, 8, 11, 13), (2818, 9, 8, 11, 1),
  (8962, 9, 8, 13, 1), (10754, 9, 11, 13, 1), (19712, 10, 11, 8, 14), (3332, 10, 11, 8, 2),
  (19460, 10, 11, 14, 2), (17668, 10, 8, 14, 2), (36352, 11, 10, 9, 15), (3592, 11, 10, 9, 3),
  (35848, 11, 10, 15, 3), (35336, 11, 9, 15, 3), (28928, 12, 13, 14, 8), (28688, 12, 13, 14, 4),
  (12560, 12, 13, 8, 4), (20752, 12, 14, 8, 4), (45568, 13, 12, 15, 9), (45088, 13, 12, 15, 5),
  (12832, 13, 12, 9, 5), (41504, 13, 15, 9, 5), (54272, 14, 15, 12, 10), (53312, 14, 15, 12, 6),
  (50240, 14, 15, 10, 6), (21568, 14, 12, 10, 6), (59392, 15, 14, 13, 11),
  (57472, 15, 14, 13, 7), (51328, 15, 14, 11, 7), (43136, 15, 13, 11, 7)]

/-- The labels `i` and `j` differ in one bit. -/
def nbr (i j : Fin 16) : Bool :=
  let x := i.val ^^^ j.val
  x == 1 || x == 2 || x == 4 || x == 8

theorem stars_ok : ∀ s ∈ stars, s.1.testBit s.2.1 = true ∧ s.1.testBit s.2.2.1 = true ∧
    s.1.testBit s.2.2.2.1 = true ∧ s.1.testBit s.2.2.2.2 = true ∧
    nbr s.2.1 s.2.2.1 = true ∧ nbr s.2.1 s.2.2.2.1 = true ∧ nbr s.2.1 s.2.2.2.2 = true ∧
    s.2.2.1 ≠ s.2.2.2.1 ∧ s.2.2.1 ≠ s.2.2.2.2 ∧ s.2.2.2.1 ≠ s.2.2.2.2 := by
  decide +kernel

/-- No point of the subset has three neighbours in it. -/
def ok (m : ℕ) : Bool := stars.all fun s => !(Nat.beq (m &&& s.1) s.1)

theorem three_neighbours {V : Type*} {G : SimpleGraph V} {S : Set V} (hS : MaxDeg G S 2)
    {x a b c : V} (hx : x ∈ S) (ha : a ∈ S) (hb : b ∈ S) (hc : c ∈ S) (h1 : G.Adj x a)
    (h2 : G.Adj x b) (h3 : G.Adj x c) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) : False := by
  have hsub : ({a, b, c} : Set V) ⊆ G.neighborSet x ∩ S := by
    rintro y (rfl | rfl | rfl)
    · exact ⟨h1, ha⟩
    · exact ⟨h2, hb⟩
    · exact ⟨h3, hc⟩
  have h := (Set.encard_le_encard hsub).trans (hS x hx)
  rw [Set.encard_insert_of_notMem (by simp [hab, hac]), Set.encard_pair hbc] at h
  norm_num at h

/-- The mask of a pseudosnake passes the test, for every labelling that maps labels that differ in
one bit to neighbours. -/
theorem ok_of_maxDeg {V : Type*} {G : SimpleGraph V} {S : Set V} (hS : MaxDeg G S 2)
    (lab : Fin 16 → V) (hinj : Function.Injective lab)
    (hadj : ∀ i j, nbr i j = true → G.Adj (lab i) (lab j)) (m : ℕ)
    (hm : ∀ i : Fin 16, m.testBit i = true → lab i ∈ S) : ok m = true := by
  unfold ok
  rw [List.all_eq_true]
  intro s hs
  obtain ⟨b1, b2, b3, b4, n1, n2, n3, d1, d2, d3⟩ := stars_ok s hs
  by_contra hcon
  have he : m &&& s.1 = s.1 := by
    have : Nat.beq (m &&& s.1) s.1 = true := by simpa using hcon
    exact Nat.eq_of_beq_eq_true this
  have key : ∀ i : Fin 16, s.1.testBit i = true → lab i ∈ S := by
    intro i hi
    refine hm i ?_
    rw [← he, Nat.testBit_land, Bool.and_eq_true] at hi
    exact hi.1
  exact three_neighbours hS (key _ b1) (key _ b2) (key _ b3) (key _ b4) (hadj _ _ n1)
    (hadj _ _ n2) (hadj _ _ n3) (hinj.ne d1) (hinj.ne d2) (hinj.ne d3)

/-- The 48 nine-sets: the mask, the lone vertex `h` and the vertex `t`. -/
def nines : List (ℕ × Fin 16 × Fin 16) := [
  (19385, 14, 2), (58201, 3, 5), (51098, 4, 2), (25517, 14, 11), (53917, 9, 5), (31433, 0, 5),
  (11737, 13, 1), (43388, 8, 1), (14042, 10, 15), (42707, 10, 3), (34678, 15, 3), (51578, 8, 2),
  (58910, 4, 7), (38206, 15, 9), (48214, 1, 7), (42908, 4, 14), (46235, 10, 9), (58681, 3, 9),
  (57710, 8, 11), (54182, 2, 11), (44387, 6, 12), (15722, 6, 15), (7910, 12, 15), (55862, 2, 7),
  (40402, 1, 13), (39623, 12, 10), (23011, 11, 13), (46534, 1, 4), (47435, 6, 10),
  (37726, 15, 10), (39860, 2, 14), (16021, 7, 14), (23404, 5, 0), (52069, 5, 12), (28385, 0, 12),
  (24211, 7, 13), (30823, 11, 8), (31913, 0, 6), (27197, 14, 8), (14821, 11, 1), (55597, 5, 6),
  (40103, 12, 6), (30343, 7, 4), (26059, 13, 4), (50869, 9, 3), (22204, 9, 0), (26488, 3, 0),
  (27739, 13, 8)]

/-- For the 48 placements of the rule: the mask of the cells of the receiving cube that belong to
the pseudosnake, the mask of the empty cells, and the centre of the sending cube. -/
def masks : List (ℕ × ℕ × (ℤ × ℤ)) := [
  (75, 4020, (2, -1)), (2122, 50869, (2, 0)), (112, 30343, (1, 1)), (99, 10140, (2, -1)),
  (2626, 42281, (2, 0)), (21056, 44438, (-2, 0)), (16960, 48534, (-2, 0)),
  (16960, 48534, (-2, 0)), (19008, 46494, (0, 1)), (19008, 46494, (0, 1)),
  (19008, 46494, (0, 1)), (2624, 58782, (0, 1)), (34856, 26310, (1, 2)), (51232, 14042, (0, 2)),
  (546, 11737, (-1, 1)), (2600, 42438, (1, 2)), (19488, 37708, (0, 2)), (1073, 31174, (0, -2)),
  (1072, 31175, (0, -2)), (1072, 31175, (0, -2)), (17456, 47559, (-1, 0)),
  (17456, 47559, (-1, 0)), (17456, 47559, (-1, 0)), (17440, 47574, (-1, 0)),
  (53760, 11760, (-2, 1)), (21008, 44387, (-2, 0)), (3584, 57710, (-1, -1)),
  (50688, 14820, (-2, 1)), (16976, 38053, (-2, 0)), (586, 27061, (2, 0)), (578, 27069, (2, 0)),
  (578, 27069, (2, 0)), (594, 31149, (0, -1)), (594, 31149, (0, -1)), (594, 31149, (0, -1)),
  (592, 31143, (0, -1)), (5137, 25446, (-1, -2)), (1043, 23404, (0, -2)),
  (17472, 39860, (1, -1)), (5200, 25509, (-1, -2)), (1074, 13001, (0, -2)),
  (35872, 25502, (0, 2)), (3104, 58270, (0, 2)), (3104, 58270, (0, 2)), (3106, 58269, (1, 0)),
  (3106, 58269, (1, 0)), (3106, 58269, (1, 0)), (1058, 27549, (1, 0))]

/-- The masks of `stars`, sorted by their lowest bit. -/
def lowStars : List (List ℕ) := [
  [23, 263, 275, 277, 43, 523, 547, 77, 1037, 1093, 113, 4145, 4177, 1793, 4865, 5377],
  [554, 142, 2062, 2186, 178, 8242, 8354, 2818, 8962, 10754],
  [1100, 2188, 212, 16580, 16468, 3332, 19460, 17668], [232, 32968, 32936, 3592, 35848, 35336],
  [4208, 8368, 16592, 28688, 12560, 20752], [32992, 45088, 12832, 41504], [53312, 50240, 21568],
  [57472, 51328, 43136], [5888, 11008, 19712, 28928], [36352, 45568], [54272], [59392], [], [],
  [], []]

theorem lowStars_ok : ∀ l ∈ lowStars, ∀ s ∈ l, ∃ t ∈ stars, t.1 = s := by decide +kernel

/-- The test of the stars with the lowest bit `k`. -/
def okAt (k m : ℕ) : Bool := (lowStars.getD k []).all fun s => !(Nat.beq (m &&& s) s)

/-- The test of one subset with eight or more points and no point with three neighbours: it has
eight points or is one of the 48 nine-sets, and it contradicts every placement. -/
def leaf (m : ℕ) : Bool :=
  (Nat.beq (pop m) 8 || nines.any fun t => Nat.beq t.1 m) &&
    masks.all fun t => !(Nat.beq (t.1 &&& m) t.1) || !(Nat.beq (t.2.1 &&& m) 0)

/-- The search through all subsets, from the highest bit to the lowest. The bits from `k` on are
those of `m`, and `c` of them are one. A branch is left out if fewer than eight points are possible
or if a point has three neighbours. -/
def search : ℕ → ℕ → ℕ → Bool
  | 0, m, _ => leaf m
  | k + 1, m, c => (Nat.blt (c + k) 8 || search k m c) &&
      (!(okAt k (m + 2 ^ k)) || search k (m + 2 ^ k) (c + 1))

theorem search_eq : search 16 0 0 = true := by decide +kernel

theorem bit_mono {k a r j : ℕ} (hr : r < 2 ^ k) (h : (2 ^ k * a).testBit j = true) :
    (2 ^ k * a + r).testBit j = true := by
  have h0 := Nat.testBit_two_pow_mul_add a (Nat.two_pow_pos k) j
  rw [Nat.add_zero, h] at h0
  rw [Nat.testBit_two_pow_mul_add a hr j]
  by_cases hj : j < k
  · simp [hj] at h0
  · simpa [hj] using h0.symm

theorem bit_split {k a r j : ℕ} (hr : r < 2 ^ k) (h : (2 ^ k * a + r).testBit j = true) :
    (2 ^ k * a).testBit j = true ∨ (j < k ∧ r.testBit j = true) := by
  have h0 := Nat.testBit_two_pow_mul_add a (Nat.two_pow_pos k) j
  rw [Nat.add_zero] at h0
  rw [Nat.testBit_two_pow_mul_add a hr j] at h
  by_cases hj : j < k
  · exact Or.inr ⟨hj, by simpa [hj] using h⟩
  · exact Or.inl (by rw [h0]; simpa [hj] using h)

theorem pop_add_le {k a r : ℕ} (hr : r < 2 ^ k) : pop (2 ^ k * a + r) ≤ pop (2 ^ k * a) + k := by
  have hk : (univ.filter fun i : Fin 16 => i.val < k).card ≤ k := by
    have h := Finset.card_le_card_of_injOn (s := univ.filter fun i : Fin 16 => i.val < k)
      (t := Finset.range k) (fun i => i.val)
      (fun i hi => Finset.mem_coe.mpr (Finset.mem_range.mpr
        (Finset.mem_filter.mp (Finset.mem_coe.mp hi)).2))
      (fun i _ j _ h => Fin.ext h)
    simpa using h
  rw [pop_eq, pop_eq]
  refine le_trans (Finset.card_le_card fun i hi => ?_)
    ((Finset.card_union_le _ _).trans (Nat.add_le_add_left hk _))
  rw [Finset.mem_union, Finset.mem_filter, Finset.mem_filter]
  rcases bit_split hr (Finset.mem_filter.mp hi).2 with h | h
  · exact Or.inl ⟨Finset.mem_univ _, h⟩
  · exact Or.inr ⟨Finset.mem_univ _, h.1⟩

theorem pop_step (k a : ℕ) : pop (2 ^ (k + 1) * a + 2 ^ k) ≤ pop (2 ^ (k + 1) * a) + 1 := by
  have hk : (univ.filter fun i : Fin 16 => i.val = k).card ≤ 1 := by
    rw [Finset.card_le_one]
    intro i hi j hj
    exact Fin.ext ((Finset.mem_filter.mp hi).2.trans (Finset.mem_filter.mp hj).2.symm)
  rw [pop_eq, pop_eq]
  refine le_trans (Finset.card_le_card fun i hi => ?_)
    ((Finset.card_union_le _ _).trans (Nat.add_le_add_left hk _))
  rw [Finset.mem_union, Finset.mem_filter, Finset.mem_filter]
  rcases bit_split (Nat.pow_lt_pow_right (by norm_num) (Nat.lt_succ_self k))
    (Finset.mem_filter.mp hi).2 with h | h
  · exact Or.inl ⟨Finset.mem_univ _, h⟩
  · refine Or.inr ⟨Finset.mem_univ _, ?_⟩
    have h2 := h.2
    rw [Nat.testBit_two_pow] at h2
    exact (of_decide_eq_true h2).symm

theorem search_sound : ∀ (k a c : ℕ), search k (2 ^ k * a) c = true → pop (2 ^ k * a) ≤ c →
    ∀ r < 2 ^ k, ok (2 ^ k * a + r) = true → 8 ≤ pop (2 ^ k * a + r) →
      leaf (2 ^ k * a + r) = true := by
  intro k
  induction k with
  | zero =>
    intro a c h _ r hr _ _
    have : r = 0 := by simpa using hr
    subst this
    exact h
  | succ k ih =>
    intro a c h hc r hr hok h8
    have e0 : 2 ^ (k + 1) * a = 2 ^ k * (2 * a) := by ring
    have e1 : 2 ^ (k + 1) * a + 2 ^ k = 2 ^ k * (2 * a + 1) := by ring
    have h' : ((Nat.blt (c + k) 8 || search k (2 ^ (k + 1) * a) c) &&
      (!(okAt k (2 ^ (k + 1) * a + 2 ^ k)) ||
        search k (2 ^ (k + 1) * a + 2 ^ k) (c + 1))) = true := h
    rw [Bool.and_eq_true, Bool.or_eq_true, Bool.or_eq_true] at h'
    by_cases hrk : r < 2 ^ k
    · rcases h'.1 with h1 | h1
      · have h2 : c + k < 8 := Nat.le_of_ble_eq_true h1
        have h3 := pop_add_le (a := 2 * a) hrk
        rw [← e0] at h3
        omega
      · rw [e0] at h1 hc hok h8 ⊢
        exact ih _ _ h1 hc r hrk hok h8
    · obtain ⟨r', rfl⟩ := Nat.exists_eq_add_of_le (not_lt.mp hrk)
      have hr' : r' < 2 ^ k := by rw [pow_succ] at hr; omega
      rw [← Nat.add_assoc, e1] at hok h8 ⊢
      rcases h'.2 with h1 | h1
      · exfalso
        rw [Bool.not_eq_true'] at h1
        have h2 : okAt k (2 ^ (k + 1) * a + 2 ^ k) = true := by
          unfold okAt
          rw [List.all_eq_true]
          intro s hs
          by_contra hcon
          have he : (2 ^ (k + 1) * a + 2 ^ k) &&& s = s := by
            have : Nat.beq ((2 ^ (k + 1) * a + 2 ^ k) &&& s) s = true := by simpa using hcon
            exact Nat.eq_of_beq_eq_true this
          have hs' : ∃ t ∈ stars, t.1 = s := by
            by_cases hk : k < lowStars.length
            · refine lowStars_ok (lowStars[k]) (List.getElem_mem hk) s ?_
              rwa [List.getD_eq_getElem _ _ hk] at hs
            · rw [List.getD_eq_default _ _ (not_lt.mp hk)] at hs
              simp at hs
          obtain ⟨t, ht, rfl⟩ := hs'
          have h3 := List.all_eq_true.mp hok t ht
          have h4 : (2 ^ k * (2 * a + 1) + r') &&& t.1 = t.1 := by
            refine Nat.eq_of_testBit_eq fun j => ?_
            rw [Nat.testBit_land, Bool.eq_iff_iff, Bool.and_eq_true]
            refine ⟨fun h => h.2, fun h => ⟨bit_mono hr' ?_, h⟩⟩
            rw [← he, Nat.testBit_land, Bool.and_eq_true, e1] at h
            exact h.1
          rw [h4] at h3
          simp at h3
        rw [h2] at h1
        exact Bool.false_ne_true h1.symm
      · have hc' := (pop_step k a).trans (Nat.add_le_add_right hc 1)
        rw [e1] at h1 hc'
        exact ih _ _ h1 hc' r' hr' hok h8

/-- What the test says about a subset with at least eight points. -/
theorem test_spec (m : ℕ) (hm : m < 65536) (hok : ok m = true) (h8 : 8 ≤ pop m) :
    (pop m = 8 ∨ ∃ t ∈ nines, t.1 = m) ∧
      ∀ t ∈ masks, t.1 &&& m = t.1 → t.2.1 &&& m = 0 → False := by
  have h := search_sound 16 0 0 search_eq (by decide) m (by omega)
  rw [Nat.mul_zero, Nat.zero_add] at h
  have h := h hok h8
  unfold leaf at h
  simp only [Bool.and_eq_true, Bool.or_eq_true, List.any_eq_true, List.all_eq_true,
    Bool.not_eq_true'] at h
  refine ⟨?_, fun t ht h1 h2 => ?_⟩
  · rcases h.1 with h1 | ⟨t, ht, h1⟩
    · exact Or.inl (Nat.eq_of_beq_eq_true h1)
    · exact Or.inr ⟨t, ht, Nat.eq_of_beq_eq_true h1⟩
  · rcases h.2 t ht with h3 | h3
    · rw [h1] at h3; exact absurd h3 (by simp)
    · rw [h2] at h3; exact absurd h3 (by simp)

/-! ### The 4-cube -/

/-- The 4-cube: two vertices are neighbours if they differ in exactly one coordinate. -/
def cube4 : SimpleGraph (Fin 4 → Bool) where
  Adj x y := (univ.filter fun i => x i ≠ y i).card = 1
  symm := ⟨fun x y h => by simpa only [ne_comm] using h⟩
  loopless := ⟨fun x h => by simp at h⟩

instance : DecidableRel cube4.Adj := fun x y =>
  inferInstanceAs (Decidable ((univ.filter fun i => x i ≠ y i).card = 1))

/-- The antipode. -/
def anti (v : Fin 4 → Bool) : Fin 4 → Bool := fun i => !(v i)

/-- The number of coordinates in which two vertices differ. -/
def cdist (x y : Fin 4 → Bool) : ℕ := (univ.filter fun i => x i ≠ y i).card

/-- The complement of `{-h, t, -t}` and the four neighbours of `h`. -/
def nineSet (h t : Fin 4 → Bool) : Finset (Fin 4 → Bool) :=
  univ.filter fun v => v ≠ anti h ∧ v ≠ t ∧ v ≠ anti t ∧ ¬ cube4.Adj h v

/-- The vertex with the label `i`: its coordinates are the bits of `i`. -/
def vert (i : Fin 16) : Fin 4 → Bool := fun j => i.val.testBit j.val

theorem vert_inj : Function.Injective vert := by
  have : ∀ i j : Fin 16, vert i = vert j → i = j := by decide +kernel
  exact fun i j => this i j

theorem vert_surj (v : Fin 4 → Bool) : ∃ i, vert i = v := by
  revert v; decide +kernel

theorem vert_adj_iff : ∀ i j, cube4.Adj (vert i) (vert j) ↔ nbr i j = true := by decide +kernel

theorem vert_adj (i j : Fin 16) (h : nbr i j = true) : cube4.Adj (vert i) (vert j) :=
  (vert_adj_iff i j).mpr h

theorem anti_vert : ∀ i, anti (vert i) = vert i.rev := by decide +kernel

theorem cdist_vert : ∀ i j : Fin 16, cdist (vert i) (vert j) = pop (i.val ^^^ j.val) := by
  decide +kernel

/-- The nine-set of `h` and `t`, on the labels. -/
def inNine (h t k : Fin 16) : Bool :=
  decide (k ≠ h.rev) && decide (k ≠ t) && decide (k ≠ t.rev) && !(nbr h k)

theorem mem_nineSet (h t k : Fin 16) :
    vert k ∈ nineSet (vert h) (vert t) ↔ inNine h t k = true := by
  unfold nineSet inNine
  rw [Finset.mem_filter, anti_vert, anti_vert, vert_adj_iff]
  simp only [Finset.mem_univ, true_and, ne_eq, vert_inj.eq_iff, Bool.and_eq_true,
    decide_eq_true_eq, Bool.not_eq_true', Bool.not_eq_true, and_assoc]

theorem nines_labels : ∀ s ∈ nines, s.1 < 65536 ∧ pop (s.2.1.val ^^^ s.2.2.val) = 2 ∧
    ∀ i : Fin 16, s.1.testBit i = inNine s.2.1 s.2.2 i := by
  decide +kernel

theorem nines_cube (s : ℕ × Fin 16 × Fin 16) (hs : s ∈ nines) :
    s.1 < 65536 ∧ cdist (vert s.2.1) (vert s.2.2) = 2 ∧
    ∀ i : Fin 16, s.1.testBit i = true ↔ vert i ∈ nineSet (vert s.2.1) (vert s.2.2) := by
  obtain ⟨h1, h2, h3⟩ := nines_labels s hs
  exact ⟨h1, by rw [cdist_vert, h2], fun i => by rw [h3 i, mem_nineSet]⟩

/-- The cycle of a nine-set on the labels; `e` lists the four directions such that `t` differs from
`-h` in the first two or in the last two. -/
def cyc (e : ℕ × ℕ × ℕ × ℕ) (h : Fin 16) (s : Fin 8) : Fin 16 :=
  Fin.ofNat 16 (h.rev.val ^^^ [e.1, e.1 + e.2.2.1, e.2.2.1, e.2.1 + e.2.2.1, e.2.1,
    e.2.1 + e.2.2.2, e.2.2.2, e.1 + e.2.2.2].getD s.val 0)

theorem cycle_labels : ∀ h t : Fin 16, pop (h.val ^^^ t.val) = 2 →
    (univ.filter fun k => inNine h t k = true).card = 9 ∧
    ∃ e ∈ [((1 : ℕ), (2 : ℕ), (4 : ℕ), (8 : ℕ)), (1, 4, 2, 8), (1, 8, 2, 4)],
      (∀ s r, cyc e h s = cyc e h r → s = r) ∧
      (∀ s r, nbr (cyc e h s) (cyc e h r) = true ↔ (r = s + 1 ∨ s = r + 1)) ∧
      (∀ k, inNine h t k = true ↔ k = h ∨ ∃ s, k = cyc e h s) ∧
      ∀ d : Fin 4, ∃ s, (cyc e h s).val.testBit d ≠ (cyc e h (s + 1)).val.testBit d := by
  decide +kernel

theorem card_eq_pop {V : Type*} [DecidableEq V] (lab : Fin 16 → V)
    (hinj : Function.Injective lab) (X : Finset V) (hX : ∀ x ∈ X, ∃ i, lab i = x) (m : ℕ)
    (hm : ∀ i : Fin 16, m.testBit i = true ↔ lab i ∈ X) : X.card = pop m := by
  rw [pop_eq]
  symm
  refine Finset.card_bij (fun i _ => lab i) (fun i hi => ?_) (fun i _ j _ h => hinj h)
    fun x hx => ?_
  · exact (hm i).mp (Finset.mem_filter.mp hi).2
  · obtain ⟨i, rfl⟩ := hX x hx
    exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hm i).mpr hx⟩, rfl⟩

/-- The structure of a nine-set: it is a pseudosnake with nine vertices, `h` belongs to it and has
no neighbour in it. The other eight vertices are the vertices of an induced cycle of length eight
that has edges in all four directions. -/
theorem nine_structure (h t : Fin 4 → Bool) (ht : cdist h t = 2) :
    (nineSet h t).card = 9 ∧ MaxDeg cube4 (nineSet h t : Set (Fin 4 → Bool)) 2 ∧
    h ∈ nineSet h t ∧ (∀ v ∈ nineSet h t, ¬ cube4.Adj h v) ∧
    ∃ c : Fin 8 → Fin 4 → Bool, Function.Injective c ∧
      (∀ s r, cube4.Adj (c s) (c r) ↔ (r = s + 1 ∨ s = r + 1)) ∧
      (∀ v, v ∈ nineSet h t ↔ v = h ∨ ∃ s, v = c s) ∧
      ∀ d : Fin 4, ∃ s, c s d ≠ c (s + 1) d := by
  obtain ⟨i, rfl⟩ := vert_surj h
  obtain ⟨j, rfl⟩ := vert_surj t
  rw [cdist_vert] at ht
  obtain ⟨h1, e, -, h3, h4, h5, h6⟩ := cycle_labels i j ht
  have hcard : (nineSet (vert i) (vert j)).card = 9 := by
    have e : nineSet (vert i) (vert j)
        = (univ.filter fun k => inNine i j k = true).image vert := by
      ext v
      obtain ⟨k, rfl⟩ := vert_surj v
      rw [mem_nineSet, Finset.mem_image]
      constructor
      · exact fun h => ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩, rfl⟩
      · rintro ⟨k', hk', h⟩
        rw [← vert_inj h]; exact (Finset.mem_filter.mp hk').2
    rw [e, Finset.card_image_of_injective _ vert_inj, h1]
  have hmem : ∀ v, v ∈ nineSet (vert i) (vert j) ↔ v = vert i ∨ ∃ s, v = vert (cyc e i s) := by
    intro v
    obtain ⟨k, rfl⟩ := vert_surj v
    simp only [mem_nineSet, h5, vert_inj.eq_iff]
  have hlone : ∀ v ∈ nineSet (vert i) (vert j), ¬ cube4.Adj (vert i) v :=
    fun v hv => (Finset.mem_filter.mp hv).2.2.2.2
  refine ⟨hcard, ?_, (hmem _).mpr (Or.inl rfl), hlone, fun s => vert (cyc e i s),
    fun s r h => h3 s r (vert_inj h), fun s r => by rw [vert_adj_iff, h4], hmem, fun d => ?_⟩
  · intro v hv
    rcases (hmem v).mp hv with rfl | ⟨s, rfl⟩
    · have : cube4.neighborSet (vert i) ∩ (nineSet (vert i) (vert j) : Set (Fin 4 → Bool)) = ∅ :=
        Set.eq_empty_of_forall_notMem fun w hw => hlone w hw.2 hw.1
      rw [this]; simp
    · have hsub : cube4.neighborSet (vert (cyc e i s)) ∩
          (nineSet (vert i) (vert j) : Set (Fin 4 → Bool))
          ⊆ {vert (cyc e i (s + 1)), vert (cyc e i (s - 1))} := by
        rintro w ⟨hw, hwX⟩
        rcases (hmem w).mp hwX with rfl | ⟨r, rfl⟩
        · exact absurd hw.symm (hlone _ hv)
        · rcases (h4 s r).mp ((vert_adj_iff _ _).mp hw) with h | h
          · left; rw [h]
          · right
            rw [Set.mem_singleton_iff, h, add_sub_cancel_right]
      exact ((Set.encard_le_encard hsub).trans (Set.encard_insert_le _ _)).trans
        (by rw [Set.encard_singleton]; exact le_of_eq one_add_one_eq_two)
  · obtain ⟨s, hs⟩ := h6 d
    exact ⟨s, hs⟩

/-- A pseudosnake of the 4-cube has at most nine vertices. It has nine vertices exactly if it is
the complement of `{-h, t, -t}` and the four neighbours of `h`, for a vertex `h` and a vertex `t` at
distance two from `h`. -/
theorem nine_sets (X : Finset (Fin 4 → Bool)) :
    (MaxDeg cube4 (X : Set (Fin 4 → Bool)) 2 → X.card ≤ 9) ∧
    (MaxDeg cube4 (X : Set (Fin 4 → Bool)) 2 ∧ X.card = 9 ↔
      ∃ h t, cdist h t = 2 ∧ X = nineSet h t) := by
  have main : MaxDeg cube4 (X : Set (Fin 4 → Bool)) 2 → 9 ≤ X.card →
      ∃ h t, cdist h t = 2 ∧ X = nineSet h t := by
    intro hX h9
    set m := maskOf fun i => vert i ∈ X with hm
    have hb : ∀ i : Fin 16, m.testBit i = true ↔ vert i ∈ X := testBit_maskOf _
    have hc : X.card = pop m := card_eq_pop vert vert_inj X (fun x _ => vert_surj x) m hb
    have hok := ok_of_maxDeg hX vert vert_inj vert_adj m fun i hi => (hb i).mp hi
    rcases (test_spec m (maskOf_lt _) hok (by omega)).1 with h8 | ⟨s, hs, hsm⟩
    · omega
    · obtain ⟨-, h2, h3⟩ := nines_cube s hs
      refine ⟨_, _, h2, ?_⟩
      ext v
      obtain ⟨i, rfl⟩ := vert_surj v
      rw [← hb i, ← hsm, h3 i]
  constructor
  · intro hX
    by_contra hcon
    obtain ⟨h, t, ht, rfl⟩ := main hX (by omega)
    exact hcon (nine_structure h t ht).1.le
  · constructor
    · rintro ⟨hX, h9⟩
      exact main hX h9.ge
    · rintro ⟨h, t, ht, rfl⟩
      exact ⟨(nine_structure h t ht).2.1, (nine_structure h t ht).1⟩

theorem nines_nodup : (nines.map fun s => s.1).Nodup := by decide +kernel

open Classical in
/-- There are exactly 48 pseudosnakes with nine vertices. -/
theorem nine_sets_count : (univ.filter fun X : Finset (Fin 4 → Bool) =>
    MaxDeg cube4 (X : Set (Fin 4 → Bool)) 2 ∧ X.card = 9).card = 48 := by
  have h48 : (nines.map fun s => s.1).toFinset.card = 48 := by
    rw [List.toFinset_card_of_nodup nines_nodup]; rfl
  rw [← h48]
  refine Finset.card_bij (fun X _ => maskOf fun i => vert i ∈ X) ?_ ?_ ?_
  · intro X hX
    obtain ⟨hX, h9⟩ := (Finset.mem_filter.mp hX).2
    set m := maskOf fun i => vert i ∈ X with hm
    have hb : ∀ i : Fin 16, m.testBit i = true ↔ vert i ∈ X := testBit_maskOf _
    have hc : X.card = pop m := card_eq_pop vert vert_inj X (fun x _ => vert_surj x) m hb
    have hok := ok_of_maxDeg hX vert vert_inj vert_adj m fun i hi => (hb i).mp hi
    rcases (test_spec m (maskOf_lt _) hok (by omega)).1 with h8 | ⟨s, hs, hsm⟩
    · omega
    · exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨s, hs, hsm⟩)
  · intro X _ Y _ hXY
    ext v
    obtain ⟨i, rfl⟩ := vert_surj v
    rw [← testBit_maskOf (fun i => vert i ∈ X) i, ← testBit_maskOf (fun i => vert i ∈ Y) i]
    exact iff_of_eq (congrArg (fun m : ℕ => m.testBit i = true) hXY)
  · intro m hm
    obtain ⟨s, hs, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hm)
    obtain ⟨h1, h2, h3⟩ := nines_cube s hs
    refine ⟨nineSet (vert s.2.1) (vert s.2.2), Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      (nine_sets _).2.mpr ⟨_, _, h2, rfl⟩⟩, ?_⟩
    refine mask_ext (maskOf_lt _) h1 fun i => ?_
    rw [testBit_maskOf, h3 i]

/-! ### The knight: the cube `W` and the rule -/

/-- The graph of the `(p,q)`-leaper: two cells are neighbours if they differ by `p` in one
coordinate and by `q` in the other. The knight is the `(1,2)`-leaper. -/
def leaper (p q : ℕ) : SimpleGraph (ℤ × ℤ) where
  Adj a b := a ≠ b ∧ ((|b.1 - a.1| = p ∧ |b.2 - a.2| = q) ∨ (|b.1 - a.1| = q ∧ |b.2 - a.2| = p))
  symm := ⟨fun a b ⟨h, h'⟩ => ⟨h.symm, by rwa [abs_sub_comm a.1, abs_sub_comm a.2]⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

instance (p q : ℕ) : DecidableRel (leaper p q).Adj := fun a b =>
  inferInstanceAs (Decidable (a ≠ b ∧
    ((|b.1 - a.1| = p ∧ |b.2 - a.2| = q) ∨ (|b.1 - a.1| = q ∧ |b.2 - a.2| = p))))

theorem leaper_shift (p q : ℕ) (b c d : ℤ × ℤ) :
    (leaper p q).Adj (b + c) (b + d) ↔ (leaper p q).Adj c d := by
  simp [leaper]

/-- The cube `W` of the knight. -/
def W : Finset (ℤ × ℤ) :=
  {(3, 0), (-3, 0), (0, 3), (0, -3), (2, 2), (2, -2), (-2, 2), (-2, -2), (1, 1), (1, -1), (-1, 1),
    (-1, -1), (1, 0), (-1, 0), (0, 1), (0, -1)}

/-- The cells of `W` with the lone vertex `h` and the missing pair `{t, -t}`: all but `-h`, `t`,
`-t` and the four neighbours of `h`. -/
def nineW (h t : ℤ × ℤ) : Finset (ℤ × ℤ) :=
  W.filter fun c => c ≠ -h ∧ c ≠ t ∧ c ≠ -t ∧ ¬ (leaper 1 2).Adj h c

/-- A row of the rule. The receiving cube has the centre `(0,0)`, the sending cube the centre `a`;
the pseudosnake has the nine cells `a + nineW h t` in it. In the receiving cube the cells of `inP`
belong to the pseudosnake; those of `empty1` are other cells of the sending cube; an entry `(c, d)`
of `empty2` says that `c` is a neighbour of the cell `d` of the nine; nothing is claimed about the
cells of `rest`. -/
structure Row where
  a : ℤ × ℤ
  h : ℤ × ℤ
  t : ℤ × ℤ
  inP : List (ℤ × ℤ)
  empty1 : List (ℤ × ℤ)
  empty2 : List ((ℤ × ℤ) × (ℤ × ℤ))
  rest : List (ℤ × ℤ)

/-- The twelve printed rows. -/
def table : List Row := [
  { a := (2, -1), h := (-1, 1), t := (2, -2)
    inP := [(1, 0), (3, 0), (1, -1), (0, -3)]
    empty1 := [(2, 2), (0, 1), (-1, -1), (2, -2)]
    empty2 := [
      ((1, 1), (3, 0)), ((-1, 0), (1, -1)), ((0, -1), (2, 0)), ((-2, -2), (0, -3))]
    rest := [(0, 3), (-2, 2), (-1, 1), (-3, 0)] },
  { a := (2, 0), h := (3, 0), t := (0, 1)
    inP := [(1, 1), (1, 0), (3, 0), (1, -1)]
    empty1 := [(-1, 0)]
    empty2 := [
      ((0, 3), (1, 1)), ((2, 2), (1, 0)), ((-1, 1), (1, 0)), ((0, 1), (1, -1)),
      ((-1, -1), (1, 0)), ((0, -1), (1, 1)), ((2, -2), (3, 0)), ((0, -3), (1, -1))]
    rest := [(-2, 2), (-3, 0), (-2, -2)] },
  { a := (1, 1), h := (-1, -1), t := (2, -2)
    inP := [(0, 1), (1, 0), (-1, -1)]
    empty1 := [(2, 2)]
    empty2 := [
      ((-2, 2), (0, 1)), ((-1, 1), (1, 0)), ((-3, 0), (-1, -1)), ((-1, 0), (0, 2)),
      ((0, -1), (2, 0)), ((1, -1), (0, 1)), ((2, -2), (1, 0)), ((0, -3), (-1, -1))]
    rest := [(0, 3), (1, 1), (3, 0), (-2, -2)] },
  { a := (2, -1), h := (-1, 1), t := (1, 1)
    inP := [(0, 1), (1, 0), (1, -1), (0, -3)]
    empty1 := [(2, 2), (3, 0), (-1, -1), (2, -2)]
    empty2 := [
      ((-2, 2), (0, 1)), ((-1, 0), (1, -1)), ((0, -1), (2, 0)), ((-2, -2), (0, -3))]
    rest := [(0, 3), (-1, 1), (1, 1), (-3, 0)] },
  { a := (2, 0), h := (-1, 0), t := (0, 1)
    inP := [(1, 1), (-1, 0), (1, 0), (1, -1)]
    empty1 := [(3, 0)]
    empty2 := [
      ((0, 3), (1, 1)), ((-2, 2), (-1, 0)), ((0, 1), (1, -1)), ((0, -1), (1, 1)),
      ((-2, -2), (-1, 0)), ((0, -3), (1, -1))]
    rest := [(2, 2), (-1, 1), (-3, 0), (-1, -1), (2, -2)] },
  { a := (-2, 0), h := (0, -3), t := (0, 1)
    inP := [(-1, 1), (-3, 0), (-1, 0), (1, 0)]
    empty1 := [(-1, -1)]
    empty2 := [
      ((0, 3), (-1, 1)), ((-2, 2), (-3, 0)), ((2, 2), (1, 0)), ((1, 1), (-1, 0)),
      ((0, -1), (-1, 1)), ((1, -1), (-1, 0)), ((-2, -2), (-1, 0)), ((2, -2), (1, 0))]
    rest := [(0, 1), (3, 0), (0, -3)] },
  { a := (-2, 0), h := (-2, 2), t := (1, -1)
    inP := [(-1, 1), (-1, 0), (1, 0)]
    empty1 := [(-3, 0), (-1, -1)]
    empty2 := [
      ((0, 3), (-1, 1)), ((-2, 2), (-1, 0)), ((2, 2), (1, 0)), ((1, 1), (-1, 0)),
      ((0, -1), (-1, 1)), ((1, -1), (-1, 0)), ((-2, -2), (-1, 0)), ((2, -2), (1, 0))]
    rest := [(0, 1), (3, 0), (0, -3)] },
  { a := (-2, 0), h := (-2, -2), t := (1, -1)
    inP := [(-1, 1), (-1, 0), (1, 0)]
    empty1 := [(-3, 0), (-1, -1)]
    empty2 := [
      ((0, 3), (-1, 1)), ((-2, 2), (-1, 0)), ((2, 2), (1, 0)), ((1, 1), (-1, 0)),
      ((0, -1), (-1, 1)), ((1, -1), (-1, 0)), ((-2, -2), (-1, 0)), ((2, -2), (1, 0))]
    rest := [(0, 1), (3, 0), (0, -3)] },
  { a := (0, 1), h := (0, -1), t := (0, 3)
    inP := [(-1, 1), (1, 1), (-1, 0), (1, 0)]
    empty1 := []
    empty2 := [
      ((0, 3), (-1, 1)), ((-2, 2), (-1, 0)), ((2, 2), (1, 0)), ((-3, 0), (-1, 1)),
      ((3, 0), (1, 1)), ((-1, -1), (1, 0)), ((0, -1), (1, 1)), ((1, -1), (-1, 0)),
      ((-2, -2), (-1, 0)), ((2, -2), (1, 0))]
    rest := [(0, 1), (0, -3)] },
  { a := (0, 1), h := (0, -1), t := (3, 0)
    inP := [(-1, 1), (1, 1), (-1, 0), (1, 0)]
    empty1 := []
    empty2 := [
      ((0, 3), (-1, 1)), ((-2, 2), (-1, 0)), ((2, 2), (1, 0)), ((-3, 0), (-1, 1)),
      ((3, 0), (1, 1)), ((-1, -1), (1, 0)), ((0, -1), (1, 1)), ((1, -1), (-1, 0)),
      ((-2, -2), (-1, 0)), ((2, -2), (1, 0))]
    rest := [(0, 1), (0, -3)] },
  { a := (0, 1), h := (0, 3), t := (3, 0)
    inP := [(-1, 1), (1, 1), (-1, 0), (1, 0)]
    empty1 := []
    empty2 := [
      ((0, 3), (-1, 1)), ((-2, 2), (-1, 0)), ((2, 2), (1, 0)), ((-3, 0), (-1, 1)),
      ((3, 0), (1, 1)), ((-1, -1), (1, 0)), ((0, -1), (1, 1)), ((1, -1), (-1, 0)),
      ((-2, -2), (-1, 0)), ((2, -2), (1, 0))]
    rest := [(0, 1), (0, -3)] },
  { a := (0, 1), h := (-2, -2), t := (2, -2)
    inP := [(1, 1), (-1, 0), (1, 0)]
    empty1 := [(-1, 1)]
    empty2 := [
      ((0, 3), (1, 1)), ((-2, 2), (-1, 0)), ((2, 2), (1, 0)), ((3, 0), (1, 1)),
      ((-1, -1), (1, 0)), ((0, -1), (1, 1)), ((1, -1), (-1, 0)), ((-2, -2), (-1, 0)),
      ((2, -2), (1, 0))]
    rest := [(0, 1), (-3, 0), (0, -3)] }]

/-- The quarter turn. -/
def turn (c : ℤ × ℤ) : ℤ × ℤ := (-c.2, c.1)

/-- The quarter turn of a row. -/
def Row.turn (r : Row) : Row where
  a := CT90.turn r.a
  h := CT90.turn r.h
  t := CT90.turn r.t
  inP := r.inP.map CT90.turn
  empty1 := r.empty1.map CT90.turn
  empty2 := r.empty2.map fun e => (CT90.turn e.1, CT90.turn e.2)
  rest := r.rest.map CT90.turn

/-- The 48 placements: the twelve rows and their quarter turns. -/
def placements : List Row :=
  table ++ table.map Row.turn ++ table.map (fun r => r.turn.turn) ++
    table.map (fun r => r.turn.turn.turn)

/-- The entries of a row are right: `h` belongs to `W` and `{t, -t}` is a pair at distance two from
it; `inP` lists the cells of the receiving cube among the nine, `empty1` those among the other seven
cells of the sending cube; every entry `(c, d)` of `empty2` has the stated property, and `d` is not
the lone vertex; every cell of the receiving cube is in exactly one of the four lists. -/
abbrev Row.Right (r : Row) : Prop :=
  r.h ∈ W ∧ r.t ∈ W ∧ r.t ≠ r.h ∧ r.t ≠ -r.h ∧ ¬ (leaper 1 2).Adj r.h r.t ∧
  ¬ (leaper 1 2).Adj r.h (-r.t) ∧
  (∀ c ∈ W, c ∈ r.inP ↔ c - r.a ∈ nineW r.h r.t) ∧
  (∀ c ∈ W, c ∈ r.empty1 ↔ c - r.a ∈ W ∧ c - r.a ∉ nineW r.h r.t) ∧
  (∀ e ∈ r.empty2, e.1 - r.a ∉ nineW r.h r.t ∧ e.2 - r.a ∈ nineW r.h r.t ∧ e.2 ≠ r.a + r.h ∧
    (leaper 1 2).Adj e.2 e.1) ∧
  (r.inP ++ r.empty1 ++ r.empty2.map Prod.fst ++ r.rest).Nodup ∧
  ∀ c, c ∈ r.inP ++ r.empty1 ++ r.empty2.map Prod.fst ++ r.rest ↔ c ∈ W

/-- The cell of `W` with the label `i`. -/
def cell (i : Fin 16) : ℤ × ℤ :=
  [(0, -3), (1, -1), (2, -2), (3, 0), (-1, -1), (0, 1), (1, 0), (2, 2),
    (-2, -2), (-1, 0), (0, -1), (1, 1), (-3, 0), (-2, 2), (-1, 1), (0, 3)].getD i.val 0

theorem cell_inj : Function.Injective cell := by
  have : ∀ i j : Fin 16, cell i = cell j → i = j := by decide +kernel
  exact fun i j => this i j

theorem cell_mem : ∀ i, cell i ∈ W := by decide +kernel

theorem cell_surj : ∀ c ∈ W, ∃ i, cell i = c := by decide +kernel

theorem cell_adj_iff : ∀ i j, (leaper 1 2).Adj (cell i) (cell j) ↔ nbr i j = true := by
  decide +kernel

theorem cell_adj (i j : Fin 16) (h : nbr i j = true) : (leaper 1 2).Adj (cell i) (cell j) :=
  (cell_adj_iff i j).mpr h

theorem neg_cell : ∀ i, -cell i = cell i.rev := by decide +kernel

theorem mem_nineW (h t k : Fin 16) : cell k ∈ nineW (cell h) (cell t) ↔ inNine h t k = true := by
  unfold nineW inNine
  rw [Finset.mem_filter, neg_cell, neg_cell, cell_adj_iff]
  simp only [cell_mem, true_and, ne_eq, cell_inj.eq_iff, Bool.and_eq_true,
    decide_eq_true_eq, Bool.not_eq_true', Bool.not_eq_true, and_assoc]

/-- The cells of `W` in a list. -/
def Wlist : List (ℤ × ℤ) :=
  [(3, 0), (-3, 0), (0, 3), (0, -3), (2, 2), (2, -2), (-2, 2), (-2, -2), (1, 1), (1, -1), (-1, 1),
    (-1, -1), (1, 0), (-1, 0), (0, 1), (0, -1)]

theorem mem_W (c : ℤ × ℤ) : c ∈ W ↔ c ∈ Wlist := by
  simp only [W, Wlist, Finset.mem_insert, Finset.mem_singleton, List.mem_cons, List.not_mem_nil,
    or_false]

/-- Membership in `nineW`, for the evaluation by the kernel. -/
abbrev NineP (h t c : ℤ × ℤ) : Prop :=
  c ≠ -h ∧ c ≠ t ∧ c ≠ -t ∧ ¬ (leaper 1 2).Adj h c

theorem mem_nineW' (h t c : ℤ × ℤ) : c ∈ nineW h t ↔ c ∈ Wlist ∧ NineP h t c := by
  unfold nineW; rw [Finset.mem_filter, mem_W]

theorem W_card : W.card = 16 := by decide +kernel

/-- The same conditions with lists, for the evaluation by the kernel. -/
def Row.check (r : Row) : Bool :=
  decide (r.h ∈ Wlist) && decide (r.t ∈ Wlist) && decide (r.t ≠ r.h) && decide (r.t ≠ -r.h) &&
  decide (¬ (leaper 1 2).Adj r.h r.t) && decide (¬ (leaper 1 2).Adj r.h (-r.t)) &&
  decide (∀ c ∈ Wlist, c ∈ r.inP ↔ c - r.a ∈ Wlist ∧ NineP r.h r.t (c - r.a)) &&
  decide (∀ c ∈ Wlist, c ∈ r.empty1 ↔ c - r.a ∈ Wlist ∧
    ¬ (c - r.a ∈ Wlist ∧ NineP r.h r.t (c - r.a))) &&
  decide (∀ e ∈ r.empty2, ¬ (e.1 - r.a ∈ Wlist ∧ NineP r.h r.t (e.1 - r.a)) ∧
    (e.2 - r.a ∈ Wlist ∧ NineP r.h r.t (e.2 - r.a)) ∧
    e.2 ≠ r.a + r.h ∧ (leaper 1 2).Adj e.2 e.1) &&
  decide (r.inP ++ r.empty1 ++ r.empty2.map Prod.fst ++ r.rest).Nodup &&
  decide (∀ c ∈ r.inP ++ r.empty1 ++ r.empty2.map Prod.fst ++ r.rest, c ∈ Wlist) &&
  decide (∀ c ∈ Wlist, c ∈ r.inP ++ r.empty1 ++ r.empty2.map Prod.fst ++ r.rest)

theorem check_all : placements.all Row.check = true := by decide +kernel

theorem right_all (r : Row) (hr : r ∈ placements) : r.Right := by
  have h := List.all_eq_true.mp check_all r hr
  unfold Row.check at h
  simp only [← mem_nineW'] at h
  simp only [Bool.and_eq_true, decide_eq_true_eq, ← mem_W] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩, h11⟩, h12⟩ := h
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, fun c => ⟨h11 c, h12 c⟩⟩

/-- The masks of the nine-sets of the 48 placements. -/
def nineMasks : List ℕ := [
  19385, 58201, 51098, 25517, 53917, 31433, 11737, 43388, 14042, 42707, 34678, 51578, 58910,
  38206, 48214, 42908, 46235, 58681, 57710, 54182, 44387, 15722, 7910, 55862, 40402, 39623,
  23011, 46534, 47435, 37726, 39860, 16021, 23404, 52069, 28385, 24211, 30823, 31913, 27197,
  14821, 55597, 40103, 30343, 26059, 50869, 22204, 26488, 27739]

theorem nineMasks_eq' :
    (placements.map fun r => maskOf fun i => NineP r.h r.t (cell i)) = nineMasks := by
  decide +kernel

theorem nineMasks_eq :
    (placements.map fun r => maskOf fun i => cell i ∈ nineW r.h r.t) = nineMasks := by
  rw [← nineMasks_eq']
  refine List.map_congr_left fun r _ => mask_ext (maskOf_lt _) (maskOf_lt _) fun i => ?_
  rw [testBit_maskOf, testBit_maskOf, mem_nineW', ← mem_W]
  exact ⟨fun h => h.2, fun h => ⟨cell_mem i, h⟩⟩

theorem nineMasks_nodup : nineMasks.Nodup := by decide +kernel

theorem nineMasks_all : ∀ s ∈ nines, s.1 ∈ nineMasks := by decide +kernel

theorem nineMasks_ok : ∀ m ∈ nineMasks, pop m = 9 := by decide +kernel

theorem labels_two : ∀ h t : Fin 16, t ≠ h → t ≠ h.rev → nbr h t = false → nbr h t.rev = false →
    pop (h.val ^^^ t.val) = 2 := by
  decide +kernel

/-- In every nine-set each cell but the lone vertex has two neighbours. -/
theorem nineW_two (r : Row) (hr : r ∈ placements) (x : ℤ × ℤ) (hx : x ∈ nineW r.h r.t)
    (hxh : x ≠ r.h) : ∃ y ∈ nineW r.h r.t, ∃ z ∈ nineW r.h r.t,
      y ≠ z ∧ (leaper 1 2).Adj x y ∧ (leaper 1 2).Adj x z := by
  obtain ⟨h1, h2, h3, h4, h5, h6, -⟩ := right_all r hr
  obtain ⟨i, hi⟩ := cell_surj _ h1
  obtain ⟨j, hj⟩ := cell_surj _ h2
  obtain ⟨k, rfl⟩ := cell_surj x (Finset.mem_filter.mp hx).1
  rw [← hi] at h3 h4 h5 h6 hx hxh ⊢
  rw [← hj] at h3 h4 h5 h6 hx ⊢
  rw [neg_cell, cell_inj.ne_iff] at h4
  rw [cell_adj_iff, Bool.not_eq_true] at h5
  rw [neg_cell, cell_adj_iff, Bool.not_eq_true] at h6
  obtain ⟨-, e, -, k3, k4, k5, -⟩ :=
    cycle_labels i j (labels_two i j (cell_inj.ne_iff.mp h3) h4 h5 h6)
  rcases (k5 k).mp ((mem_nineW i j k).mp hx) with rfl | ⟨s, rfl⟩
  · exact absurd rfl hxh
  · refine ⟨cell (cyc e i (s + 1)), (mem_nineW ..).mpr ((k5 _).mpr (Or.inr ⟨_, rfl⟩)),
      cell (cyc e i (s - 1)), (mem_nineW ..).mpr ((k5 _).mpr (Or.inr ⟨_, rfl⟩)),
      fun h => ?_, cell_adj _ _ ((k4 _ _).mpr (Or.inl rfl)),
      cell_adj _ _ ((k4 _ _).mpr (Or.inr (sub_add_cancel s 1).symm))⟩
    have h8 : ∀ s : Fin 8, s + 1 ≠ s - 1 := by decide
    exact h8 s (k3 _ _ (cell_inj h))

theorem masks_eq : (placements.map fun r => (maskOf (fun i => cell i ∈ r.inP),
    maskOf (fun i => cell i ∈ r.empty1 ++ r.empty2.map Prod.fst), r.a)) = masks := by
  decide +kernel

theorem inP_ne : ∀ r ∈ placements, r.inP ≠ [] := by decide +kernel

/-! ### Pseudosnakes of the knight -/

open Classical in
/-- The cells of `W` that belong to `P` after the shift by `b`: the part of `P` in the cube with
the centre `b`, seen from `b`. -/
noncomputable def trace (P : Set (ℤ × ℤ)) (b : ℤ × ℤ) : Finset (ℤ × ℤ) :=
  W.filter fun w => b + w ∈ P

theorem mem_trace {P : Set (ℤ × ℤ)} {b w : ℤ × ℤ} : w ∈ trace P b ↔ w ∈ W ∧ b + w ∈ P := by
  classical exact Finset.mem_filter

/-- `(trace P b).card` is the number of cells of `P` in the cube with the centre `b`. -/
theorem trace_card (P : Set (ℤ × ℤ)) (b : ℤ × ℤ) :
    (trace P b).card = (P ∩ {c | ∃ w ∈ W, c = b + w}).ncard := by
  classical
  have e : P ∩ {c | ∃ w ∈ W, c = b + w} = ((trace P b).image fun w => b + w : Finset (ℤ × ℤ)) := by
    ext c
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Finset.coe_image, Set.mem_image,
      Finset.mem_coe, mem_trace]
    constructor
    · rintro ⟨h, w, hw, rfl⟩; exact ⟨w, ⟨hw, h⟩, rfl⟩
    · rintro ⟨w, ⟨hw, h⟩, rfl⟩; exact ⟨h, w, hw, rfl⟩
  rw [e, Set.ncard_coe_finset, Finset.card_image_of_injective _ (add_right_injective b)]

open Classical in
/-- The mask of the trace. -/
noncomputable def tmask (P : Set (ℤ × ℤ)) (b : ℤ × ℤ) : ℕ := maskOf fun i => b + cell i ∈ P

theorem testBit_tmask (P : Set (ℤ × ℤ)) (b : ℤ × ℤ) (i : Fin 16) :
    (tmask P b).testBit i = true ↔ b + cell i ∈ P := by
  classical exact testBit_maskOf _ i

theorem tmask_lt (P : Set (ℤ × ℤ)) (b : ℤ × ℤ) : tmask P b < 65536 := by
  classical exact maskOf_lt _

theorem trace_card_pop (P : Set (ℤ × ℤ)) (b : ℤ × ℤ) : (trace P b).card = pop (tmask P b) :=
  card_eq_pop cell cell_inj _ (fun x hx => cell_surj x (mem_trace.mp hx).1) _ fun i => by
    rw [testBit_tmask, mem_trace]; exact ⟨fun h => ⟨cell_mem i, h⟩, fun h => h.2⟩

theorem tmask_ok {P : Set (ℤ × ℤ)} (hP : MaxDeg (leaper 1 2) P 2) (b : ℤ × ℤ) :
    ok (tmask P b) = true :=
  ok_of_maxDeg hP (fun i => b + cell i) (fun _ _ h => cell_inj (add_left_cancel h))
    (fun i j h => (leaper_shift 1 2 b _ _).mpr (cell_adj i j h)) _
    fun i => (testBit_tmask P b i).mp

/-- The trace is the nine-set of a placement if it has nine cells. -/
theorem nine_trace {P : Set (ℤ × ℤ)} (hP : MaxDeg (leaper 1 2) P 2) (b : ℤ × ℤ) :
    (trace P b).card ≤ 9 ∧
    ((trace P b).card = 9 → ∃ r ∈ placements, trace P b = nineW r.h r.t) := by
  have main : 9 ≤ (trace P b).card → ∃ r ∈ placements, trace P b = nineW r.h r.t := by
    intro h9
    rw [trace_card_pop] at h9
    rcases (test_spec _ (tmask_lt P b) (tmask_ok hP b) (by omega)).1 with h8 | ⟨s, hs, hsm⟩
    · omega
    · have h1 := nineMasks_all s hs
      rw [← nineMasks_eq, List.mem_map] at h1
      obtain ⟨r, hr, h1⟩ := h1
      refine ⟨r, hr, ?_⟩
      ext c
      constructor
      · intro hc
        obtain ⟨hcW, hcP⟩ := mem_trace.mp hc
        obtain ⟨i, rfl⟩ := cell_surj c hcW
        rw [← testBit_tmask, ← hsm, ← h1, testBit_maskOf] at hcP
        exact hcP
      · intro hc
        have hcW : c ∈ W := (Finset.mem_filter.mp hc).1
        obtain ⟨i, rfl⟩ := cell_surj c hcW
        refine mem_trace.mpr ⟨hcW, ?_⟩
        rw [← testBit_tmask, ← hsm, ← h1, testBit_maskOf]
        exact hc
  refine ⟨?_, fun h => main h.ge⟩
  by_contra hcon
  obtain ⟨r, hr, h1⟩ := main (by omega)
  have h2 : pop (tmask P b) = 9 := by
    refine nineMasks_ok _ ?_
    rw [← nineMasks_eq, List.mem_map]
    refine ⟨r, hr, mask_ext (maskOf_lt _) (tmask_lt P b) fun i => ?_⟩
    rw [testBit_maskOf, testBit_tmask, ← h1, mem_trace]
    exact ⟨fun h => h.2, fun h => ⟨cell_mem i, h⟩⟩
  rw [← trace_card_pop] at h2
  omega

/-- The finite part of the rule. The entries of the twelve printed rows are right, and so are those
of their quarter turns. The 48 placements give each pseudosnake of nine cells in `W` exactly once. -/
theorem knight_rows : table.length = 12 ∧ placements.length = 48 ∧
    (∀ r ∈ placements, r.Right) ∧
    ∀ X : Finset (ℤ × ℤ), X ⊆ W → MaxDeg (leaper 1 2) (X : Set (ℤ × ℤ)) 2 → X.card = 9 →
      ∃! r, r ∈ placements ∧ X = nineW r.h r.t := by
  refine ⟨rfl, rfl, right_all, fun X hX hdeg h9 => ?_⟩
  have e : trace (X : Set (ℤ × ℤ)) 0 = X := by
    ext c; rw [mem_trace, zero_add]; exact ⟨fun h => h.2, fun h => ⟨hX h, h⟩⟩
  obtain ⟨r, hr, h1⟩ := (nine_trace hdeg 0).2 (by rw [e]; exact h9)
  rw [e] at h1
  refine ⟨r, ⟨hr, h1⟩, ?_⟩
  rintro r' ⟨hr', h1'⟩
  have hn : (placements.map fun r => maskOf fun i => cell i ∈ nineW r.h r.t).Nodup := by
    rw [nineMasks_eq]; exact nineMasks_nodup
  refine List.inj_on_of_nodup_map hn hr' hr ?_
  simp only [← h1, ← h1']

/-- The rule: the cube with the centre `a` sends to the cube with the centre `b` if its cells of `P`
form the nine-set of a placement and `b` is the receiving centre of this placement. -/
def Sends (P : Set (ℤ × ℤ)) (a b : ℤ × ℤ) : Prop :=
  ∃ r ∈ placements, trace P a = nineW r.h r.t ∧ a = b + r.a

/-- The forced cells: if a row of the rule applies, the cells of `inP` belong to `P` and those of
`empty1` and `empty2` do not. -/
theorem forced {P : Set (ℤ × ℤ)} (hP : MaxDeg (leaper 1 2) P 2) {b : ℤ × ℤ} {r : Row}
    (hr : r ∈ placements) (ht : trace P (b + r.a) = nineW r.h r.t) :
    (∀ c ∈ r.inP, b + c ∈ P) ∧
      ∀ c ∈ r.empty1 ++ r.empty2.map Prod.fst, b + c ∉ P := by
  obtain ⟨-, -, -, -, -, -, h7, h8, h9, -, h11⟩ := right_all r hr
  have hin : ∀ c, c - r.a ∈ nineW r.h r.t → b + c ∈ P := by
    intro c hc
    rw [← ht, mem_trace] at hc
    have := hc.2
    rwa [show b + r.a + (c - r.a) = b + c by abel] at this
  have hW : ∀ c ∈ r.inP ++ r.empty1 ++ r.empty2.map Prod.fst ++ r.rest, c ∈ W :=
    fun c hc => (h11 c).mp hc
  refine ⟨fun c hc => hin c ((h7 c (hW c (by simp [hc]))).mp hc), fun c hc hcP => ?_⟩
  rcases List.mem_append.mp hc with hc | hc
  · obtain ⟨h1, h2⟩ := (h8 c (hW c (by simp [hc]))).mp hc
    rw [← ht, mem_trace] at h2
    exact h2 ⟨h1, by rwa [show b + r.a + (c - r.a) = b + c by abel]⟩
  · obtain ⟨⟨c', d⟩, he, rfl⟩ := List.mem_map.mp hc
    obtain ⟨k1, k2, k3, k4⟩ := h9 _ he
    simp only at k1 k2 k3 k4 hcP
    obtain ⟨y, hy, z, hz, hyz, hdy, hdz⟩ :=
      nineW_two r hr _ k2 fun h => k3 (by rw [← h]; abel)
    have shift : ∀ y, (leaper 1 2).Adj (d - r.a) y → (leaper 1 2).Adj (b + d) (b + (r.a + y)) := by
      intro y hy
      rw [leaper_shift, ← leaper_shift 1 2 (-r.a)]
      rwa [show -r.a + d = d - r.a by abel, show -r.a + (r.a + y) = y by abel]
    have mem : ∀ y, y ∈ nineW r.h r.t → b + (r.a + y) ∈ P := fun y hy =>
      hin _ (by rwa [show r.a + y - r.a = y by abel])
    have ne : ∀ y, y ∈ nineW r.h r.t → b + (r.a + y) ≠ b + c' := by
      intro y hy h
      refine k1 ?_
      rw [← add_left_cancel h, show r.a + y - r.a = y by abel]
      exact hy
    exact three_neighbours hP (hin d k2) (mem y hy) (mem z hz) hcP (shift y hdy) (shift z hdz)
      ((leaper_shift 1 2 b _ _).mpr k4)
      (fun h => hyz (add_left_cancel (add_left_cancel h))) (ne y hy) (ne z hz)

/-- What a sending cube says about the mask of the receiving cube. -/
theorem sends_mask {P : Set (ℤ × ℤ)} (hP : MaxDeg (leaper 1 2) P 2) {a b : ℤ × ℤ}
    (h : Sends P a b) : ∃ t ∈ masks, a = b + t.2.2 ∧ t.1 &&& tmask P b = t.1 ∧
      t.2.1 &&& tmask P b = 0 := by
  obtain ⟨r, hr, ht, rfl⟩ := h
  obtain ⟨h1, h2⟩ := forced hP hr ht
  have hm : (maskOf (fun i => cell i ∈ r.inP),
      maskOf (fun i => cell i ∈ r.empty1 ++ r.empty2.map Prod.fst), r.a) ∈ masks := by
    rw [← masks_eq]
    exact List.mem_map_of_mem (f := fun r : Row => (maskOf (fun i => cell i ∈ r.inP),
      maskOf (fun i => cell i ∈ r.empty1 ++ r.empty2.map Prod.fst), r.a)) hr
  have g1 : maskOf (fun i => cell i ∈ r.inP) &&& tmask P b
      = maskOf (fun i => cell i ∈ r.inP) := by
    refine Nat.eq_of_testBit_eq fun i => ?_
    rw [Nat.testBit_land, Bool.eq_iff_iff, Bool.and_eq_true]
    refine ⟨fun h => h.1, fun h => ⟨h, ?_⟩⟩
    have hi := lt_of_testBit (maskOf_lt _) h
    exact (testBit_tmask P b ⟨i, hi⟩).mpr
      (h1 _ ((testBit_maskOf (fun i => cell i ∈ r.inP) ⟨i, hi⟩).mp h))
  have g2 : maskOf (fun i => cell i ∈ r.empty1 ++ r.empty2.map Prod.fst) &&& tmask P b = 0 := by
    refine Nat.eq_of_testBit_eq fun i => ?_
    rw [Nat.testBit_land, Nat.zero_testBit, Bool.eq_false_iff, Ne, Bool.and_eq_true]
    rintro ⟨h, h'⟩
    have hi := lt_of_testBit (maskOf_lt _) h
    exact h2 _ ((testBit_maskOf (fun i => cell i ∈ r.empty1 ++ r.empty2.map Prod.fst)
      ⟨i, hi⟩).mp h) ((testBit_tmask P b ⟨i, hi⟩).mp h')
  exact ⟨_, hm, rfl, g1, g2⟩

/-- Two placements do not contradict each other on the receiving cube. -/
def compat (s t : ℕ × ℕ × (ℤ × ℤ)) : Bool :=
  Nat.beq (s.1 &&& t.2.1) 0 && Nat.beq (t.1 &&& s.2.1) 0

theorem compat_of {m : ℕ} {s t : ℕ × ℕ × (ℤ × ℤ)} (h1 : s.1 &&& m = s.1) (h2 : s.2.1 &&& m = 0)
    (h3 : t.1 &&& m = t.1) (h4 : t.2.1 &&& m = 0) : compat s t = true := by
  have key : ∀ {x y : ℕ}, x &&& m = x → y &&& m = 0 → Nat.beq (x &&& y) 0 = true := by
    intro x y hx hy
    have : x &&& y = 0 := by
      rw [← hx, Nat.land_assoc, Nat.land_comm m y, hy, Nat.and_zero]
    rw [this]; rfl
  unfold compat
  rw [key h1 h4, key h3 h2]; rfl

/-- Two placements with different sending centres that do not contradict each other leave ten cells
of the receiving cube empty, and there is no third one with another centre. -/
theorem masks_pairs : (masks.all fun s => masks.all fun t => !(compat s t) || decide (s.2.2 = t.2.2) ||
    (Nat.ble 10 (pop (s.2.1 ||| t.2.1)) && masks.all fun u => !(compat s u) || !(compat t u) ||
      decide (u.2.2 = s.2.2) || decide (u.2.2 = t.2.2))) = true := by
  decide +kernel

theorem pop_disjoint {x m : ℕ} (h : x &&& m = 0) : pop x + pop m ≤ 16 := by
  rw [pop_eq, pop_eq, ← Finset.card_union_of_disjoint]
  · exact (Finset.card_le_univ _).trans (by simp)
  · rw [Finset.disjoint_filter]
    intro i _ h1 h2
    have := congrArg (fun y : ℕ => y.testBit i) h
    simp [h1, h2] at this

/-- A cube that receives something from `j ≥ 1` cubes holds at most `8 - j` cells of `P`. In
particular a receiving cube holds at most seven cells, and one that receives two at most six. -/
theorem knight_receives {P : Set (ℤ × ℤ)} (hP : MaxDeg (leaper 1 2) P 2) (b : ℤ × ℤ)
    (A : Finset (ℤ × ℤ)) (hA : ∀ a ∈ A, Sends P a b) (hne : A.Nonempty) :
    A.card ≤ 2 ∧ A.card + (trace P b).card ≤ 8 := by
  have seven : (trace P b).card ≤ 7 := by
    obtain ⟨a, ha⟩ := hne
    obtain ⟨t, ht, -, h1, h2⟩ := sends_mask hP (hA a ha)
    rw [trace_card_pop]
    by_contra hcon
    exact (test_spec _ (tmask_lt P b) (tmask_ok hP b) (by omega)).2 t ht h1 h2
  have pair : ∀ a ∈ A, ∀ a' ∈ A, a ≠ a' →
      (trace P b).card ≤ 6 ∧ ∀ a'' ∈ A, a'' = a ∨ a'' = a' := by
    intro a ha a' ha' hne
    obtain ⟨s, hs, rfl, h1, h2⟩ := sends_mask hP (hA a ha)
    obtain ⟨t, ht, rfl, h3, h4⟩ := sends_mask hP (hA a' ha')
    have h := List.all_eq_true.mp (List.all_eq_true.mp masks_pairs s hs) t ht
    have hst : s.2.2 ≠ t.2.2 := fun h => hne (by rw [h])
    rw [compat_of h1 h2 h3 h4, decide_eq_false hst] at h
    simp only [Bool.not_true, Bool.or_self, Bool.false_or, Bool.and_eq_true, List.all_eq_true] at h
    constructor
    · have h5 := Nat.le_of_ble_eq_true h.1
      have h6 := pop_disjoint (x := s.2.1 ||| t.2.1) (m := tmask P b) (by
        rw [Nat.and_or_distrib_right, h2, h4]; rfl)
      rw [trace_card_pop]
      omega
    · intro a'' ha''
      obtain ⟨u, hu, rfl, h7, h8⟩ := sends_mask hP (hA a'' ha'')
      have h9 := h.2 u hu
      rw [compat_of h1 h2 h7 h8, compat_of h3 h4 h7 h8] at h9
      simp only [Bool.not_true, Bool.or_self, Bool.false_or, Bool.or_eq_true,
        decide_eq_true_eq] at h9
      rcases h9 with h9 | h9
      · exact Or.inl (by rw [h9])
      · exact Or.inr (by rw [h9])
  rcases Nat.lt_or_ge 1 A.card with h1 | h1
  · obtain ⟨a, ha, a', ha', hne⟩ := Finset.one_lt_card.mp h1
    obtain ⟨h6, h7⟩ := pair a ha a' ha' hne
    have h2 : A.card ≤ 2 :=
      (Finset.card_le_card (t := {a, a'}) fun x hx => by simpa using h7 x hx).trans
        Finset.card_le_two
    omega
  · omega

/-! ### The double count -/

theorem W_small : ∀ w ∈ W, |w.1| ≤ 3 ∧ |w.2| ≤ 3 := by decide +kernel

/-- A pseudosnake of the knight on the `M x N` board has at most `(M+6)(N+6)/2` cells. -/
theorem knight_bound (M N : ℕ) (P : Finset (ℤ × ℤ))
    (hB : P ⊆ Finset.Ico (0 : ℤ) M ×ˢ Finset.Ico (0 : ℤ) N)
    (hP : MaxDeg (leaper 1 2) (P : Set (ℤ × ℤ)) 2) :
    2 * P.card ≤ (M + 6) * (N + 6) := by
  classical
  set R : Finset (ℤ × ℤ) := Finset.Ico (-3 : ℤ) (M + 3) ×ˢ Finset.Ico (-3 : ℤ) (N + 3) with hR
  have hRcard : R.card = (M + 6) * (N + 6) := by
    rw [hR, Finset.card_product, Int.card_Ico, Int.card_Ico]
    congr 1
  -- a cube that meets `P` has its centre in `R`
  have hin : ∀ b w, w ∈ W → b + w ∈ P → b ∈ R := by
    intro b w hw hbw
    have h1 := Finset.mem_product.mp (hB hbw)
    have h2 := W_small w hw
    rw [Finset.mem_Ico, Finset.mem_Ico] at h1
    rw [abs_le, abs_le] at h2
    simp only [Prod.fst_add, Prod.snd_add] at h1
    rw [hR, Finset.mem_product, Finset.mem_Ico, Finset.mem_Ico]
    omega
  -- every cell lies in 16 cubes
  have hsum : ∑ b ∈ R, (trace (P : Set (ℤ × ℤ)) b).card = 16 * P.card := by
    have e1 : ∀ b, (trace (P : Set (ℤ × ℤ)) b).card = ∑ w ∈ W, if b + w ∈ P then 1 else 0 := by
      intro b
      rw [← Finset.card_filter]
      congr 1
      ext w; rw [mem_trace, Finset.mem_filter]; simp
    simp only [e1]
    rw [Finset.sum_comm]
    have e2 : ∀ w ∈ W, (∑ b ∈ R, if b + w ∈ P then 1 else 0) = P.card := by
      intro w hw
      rw [← Finset.card_filter]
      refine Finset.card_bij (fun b _ => b + w) (fun b hb => (Finset.mem_filter.mp hb).2)
        (fun b _ b' _ h => add_right_cancel h) fun p hp => ?_
      have hp' : p - w + w ∈ P := by rwa [sub_add_cancel]
      exact ⟨p - w, Finset.mem_filter.mpr ⟨hin _ w hw hp', hp'⟩, sub_add_cancel p w⟩
    rw [Finset.sum_congr rfl e2, Finset.sum_const, W_card, smul_eq_mul]
  -- every cube with nine cells chooses a receiving cube
  have hsend : ∀ a, ∃ b, (trace (P : Set (ℤ × ℤ)) a).card = 9 → Sends (P : Set (ℤ × ℤ)) a b := by
    intro a
    by_cases h9 : (trace (P : Set (ℤ × ℤ)) a).card = 9
    · obtain ⟨r, hr, h⟩ := (nine_trace hP a).2 h9
      exact ⟨a - r.a, fun _ => ⟨r, hr, h, by abel⟩⟩
    · exact ⟨a, fun h => absurd h h9⟩
  choose f hf using hsend
  set S := R.filter fun a => (trace (P : Set (ℤ × ℤ)) a).card = 9 with hS
  have hfR : ∀ a ∈ S, f a ∈ R := by
    intro a ha
    obtain ⟨r, hr, h, h'⟩ := hf a (Finset.mem_filter.mp ha).2
    rw [h'] at h
    obtain ⟨c, hc⟩ := List.exists_mem_of_ne_nil _ (inP_ne r hr)
    have hcP := (forced hP hr h).1 c hc
    exact hin _ c (((right_all r hr).2.2.2.2.2.2.2.2.2.2 c).mp (by simp [hc])) hcP
  have hfib : S.card = ∑ b ∈ R, (S.filter fun a => f a = b).card :=
    Finset.card_eq_sum_card_fiberwise fun a ha => hfR a ha
  -- one cube
  have hone : ∀ b ∈ R, (S.filter fun a => f a = b).card + (trace (P : Set (ℤ × ℤ)) b).card
      ≤ 8 + if (trace (P : Set (ℤ × ℤ)) b).card = 9 then 1 else 0 := by
    intro b _
    rcases (S.filter fun a => f a = b).eq_empty_or_nonempty with h | h
    · rw [h, Finset.card_empty, zero_add]
      have := (nine_trace hP b).1
      split_ifs <;> omega
    · have := (knight_receives hP b _ (fun a ha => by
        obtain ⟨h1, h2⟩ := Finset.mem_filter.mp ha
        rw [← h2]
        exact hf a (Finset.mem_filter.mp h1).2) h).2
      exact this.trans (Nat.le_add_right _ _)
  have htot := Finset.sum_le_sum hone
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← hfib, hsum, Finset.sum_const,
    ← Finset.card_filter, ← hS, hRcard, smul_eq_mul] at htot
  omega

end CT90

#print axioms CT90.search_eq
#print axioms CT90.search_sound
#print axioms CT90.nine_sets
#print axioms CT90.nine_sets_count
#print axioms CT90.nine_structure
#print axioms CT90.knight_rows
#print axioms CT90.trace_card
#print axioms CT90.forced
#print axioms CT90.masks_pairs
#print axioms CT90.knight_receives
#print axioms CT90.knight_bound
