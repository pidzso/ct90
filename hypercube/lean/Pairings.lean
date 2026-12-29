import Mathlib

/-!
Pairings of `2 j` points on a line and their crossings (Lemma 2.2 of the paper): the number of
pairings is `(2 j - 1)‼`, the signs `(-1) ^ cross π` sum to `1` over all pairings, and so exactly
`((2 j - 1)‼ + 1) / 2` pairings have an even number of crossings.

A pairing of the points `0, …, 2 j - 1` is given as the permutation that exchanges the two points of
every pair: a permutation `π` of `Fin (2 * j)` with `π (π x) = x` and `π x ≠ x` for all `x`.

The sum of the signs is found as in the paper, by the sign-reversing involution that exchanges the
points `2 i` and `2 i + 1` (the points `2 i - 1` and `2 i` in the numbering of the paper from `1`)
for the least `i` such that these two points do not form a pair. The number of pairings is taken
from the number of permutations of a given cycle type in Mathlib.
-/

open Finset

set_option linter.deprecated false

namespace Hypercube

/-- A pairing of `n` points: the permutation that exchanges the two points of every pair. It is an
involution without fixed points, and every such permutation arises from exactly one partition of the
points into pairs, namely the pairs `{x, π x}`. -/
def IsPairing {n : ℕ} (π : Equiv.Perm (Fin n)) : Prop :=
  (∀ x, π (π x) = x) ∧ ∀ x, π x ≠ x

instance {n : ℕ} (π : Equiv.Perm (Fin n)) : Decidable (IsPairing π) := by
  unfold IsPairing; infer_instance

/-- The pairings of the `2 j` points `0, …, 2 j - 1`. -/
def pairings (j : ℕ) : Finset (Equiv.Perm (Fin (2 * j))) :=
  univ.filter IsPairing

/-- The number of crossing pairs of pairs of `π`. Two pairs `{a, b}` and `{c, d}` with `a < b` and
`c < d` cross if `a < c < b < d` or `c < a < d < b`. A crossing pair of pairs is counted exactly
once: as `(a, c)`, where `a` is the least of the four points and `c` is the smaller point of the
other pair, so that `a < c < π a < π c`. Conversely, `a < c < π a < π c` says that `{a, π a}` and
`{c, π c}` are two pairs that cross, with `a < π a` and `c < π c`. -/
def cross {n : ℕ} (π : Equiv.Perm (Fin n)) : ℕ :=
  (univ.filter fun ac : Fin n × Fin n => ac.1 < ac.2 ∧ ac.2 < π ac.1 ∧ π ac.1 < π ac.2).card

/-- The factor of the pair `(a, c)` in `(-1) ^ cross π`. -/
def crossSign {n : ℕ} (π : Equiv.Perm (Fin n)) (a c : Fin n) : ℤ :=
  if a < c ∧ c < π a ∧ π a < π c then -1 else 1

lemma neg_one_pow_cross {n : ℕ} (π : Equiv.Perm (Fin n)) :
    (-1 : ℤ) ^ cross π = ∏ ac : Fin n × Fin n, crossSign π ac.1 ac.2 := by
  unfold crossSign cross
  rw [Finset.prod_ite]
  simp

lemma swap_val {n : ℕ} (p q x : Fin n) :
    (Equiv.swap p q x).val
      = if x.val = p.val then q.val else if x.val = q.val then p.val else x.val := by
  simp only [Equiv.swap_apply_def, Fin.ext_iff]
  split_ifs <;> rfl

/-- The exchange of two neighbouring points keeps the order of every two points except these
two. -/
lemma swap_lt_iff {n : ℕ} {p q : Fin n} (hq : q.val = p.val + 1) (x y : Fin n)
    (h1 : ¬(x.val = p.val ∧ y.val = q.val)) (h2 : ¬(x.val = q.val ∧ y.val = p.val)) :
    Equiv.swap p q x < Equiv.swap p q y ↔ x < y := by
  rw [Fin.lt_def, Fin.lt_def, swap_val, swap_val]
  split_ifs <;> omega

/-- The exchange of two neighbouring points that do not form a pair changes the parity of the number
of crossings: only the relation of the two pairs that contain these points changes. -/
lemma cross_conj_swap {n : ℕ} (π : Equiv.Perm (Fin n)) (hinv : ∀ x, π (π x) = x)
    (hfix : ∀ x, π x ≠ x) (p q : Fin n) (hq : q.val = p.val + 1) (hpq : π p ≠ q) :
    (-1 : ℤ) ^ cross (Equiv.swap p q * π * Equiv.swap p q) = -(-1) ^ cross π := by
  obtain ⟨P, hP⟩ : ∃ P, π p = P := ⟨_, rfl⟩
  obtain ⟨Q, hQ⟩ : ∃ Q, π q = Q := ⟨_, rfl⟩
  have hPP : π P = p := by rw [← hP, hinv]
  have hQQ : π Q = q := by rw [← hQ, hinv]
  have vPp : P.val ≠ p.val := fun h => hfix p (by rw [hP]; exact Fin.ext h)
  have vPq : P.val ≠ q.val := fun h => hpq (by rw [hP]; exact Fin.ext h)
  have vQq : Q.val ≠ q.val := fun h => hfix q (by rw [hQ]; exact Fin.ext h)
  have vQp : Q.val ≠ p.val := fun h => hpq (by rw [← hQQ, Fin.ext h])
  have vPQ : P.val ≠ Q.val := fun h => by
    have h2 : p = q := π.injective (by rw [hP, hQ]; exact Fin.ext h)
    rw [h2] at hq
    omega
  have hπP : ∀ a, (π a).val ≠ p.val ∨ a.val = P.val := fun a => by
    by_cases h : (π a).val = p.val
    · right
      have h3 : π a = p := Fin.ext h
      rw [← hP, ← h3, hinv]
    · left; exact h
  have hπQ : ∀ a, (π a).val ≠ q.val ∨ a.val = Q.val := fun a => by
    by_cases h : (π a).val = q.val
    · right
      have h3 : π a = q := Fin.ext h
      rw [← hQ, ← h3, hinv]
    · left; exact h
  have hσP : Equiv.swap p q P = P :=
    Equiv.swap_apply_of_ne_of_ne (fun h => vPp (congrArg Fin.val h))
      (fun h => vPq (congrArg Fin.val h))
  have hσQ : Equiv.swap p q Q = Q :=
    Equiv.swap_apply_of_ne_of_ne (fun h => vQp (congrArg Fin.val h))
      (fun h => vQq (congrArg Fin.val h))
  -- the pairs outside the six special ones have the same factor
  have hoff : ∀ ac ∈ (univ : Finset (Fin n × Fin n)),
      ac ∉ ({(p, q), (q, p), (P, q), (Q, p), (P, Q), (Q, P)} : Finset (Fin n × Fin n)) →
      crossSign (Equiv.swap p q * π * Equiv.swap p q) (Equiv.swap p q ac.1) (Equiv.swap p q ac.2)
        * crossSign π ac.1 ac.2 = 1 := by
    rintro ⟨a, c⟩ - hac
    simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq, Fin.ext_iff, not_or]
      at hac
    have hcond : (Equiv.swap p q a < Equiv.swap p q c
        ∧ Equiv.swap p q c < (Equiv.swap p q * π * Equiv.swap p q) (Equiv.swap p q a)
        ∧ (Equiv.swap p q * π * Equiv.swap p q) (Equiv.swap p q a)
          < (Equiv.swap p q * π * Equiv.swap p q) (Equiv.swap p q c))
        ↔ (a < c ∧ c < π a ∧ π a < π c) := by
      simp only [Equiv.Perm.mul_apply, Equiv.swap_apply_self]
      have ha1 := hπP a
      have ha2 := hπQ a
      have hc1 := hπP c
      have hc2 := hπQ c
      obtain ⟨k1, k2, k3, k4, k5, k6⟩ := hac
      rw [swap_lt_iff hq a c k1 k2,
        swap_lt_iff hq c (π a)
          (fun h => ha2.elim (fun h' => h' h.2) (fun h' => k4 ⟨h', h.1⟩))
          (fun h => ha1.elim (fun h' => h' h.2) (fun h' => k3 ⟨h', h.1⟩)),
        swap_lt_iff hq (π a) (π c)
          (fun h => ha1.elim (fun h' => h' h.1)
            (fun h' => hc2.elim (fun h'' => h'' h.2) (fun h'' => k5 ⟨h', h''⟩)))
          (fun h => ha2.elim (fun h' => h' h.1)
            (fun h' => hc1.elim (fun h'' => h'' h.2) (fun h'' => k6 ⟨h', h''⟩)))]
    simp only [crossSign, hcond]
    split_ifs <;> simp
  have hmul : (∏ ac : Fin n × Fin n,
      crossSign (Equiv.swap p q * π * Equiv.swap p q) (Equiv.swap p q ac.1) (Equiv.swap p q ac.2)
        * crossSign π ac.1 ac.2) = -1 := by
    rw [← Finset.prod_subset (Finset.subset_univ _) hoff]
    rw [Finset.prod_insert, Finset.prod_insert, Finset.prod_insert, Finset.prod_insert,
      Finset.prod_insert, Finset.prod_singleton]
    · simp only [crossSign, Equiv.Perm.mul_apply, Equiv.swap_apply_left,
        Equiv.swap_apply_right, hσP, hσQ, hP, hQ, hPP, hQQ]
      have e0 : p < q ∧ ¬ q < p := by simp only [Fin.lt_def]; omega
      have e1 : (P < p ∧ P < q ∧ ¬ p < P ∧ ¬ q < P) ∨ (p < P ∧ q < P ∧ ¬ P < p ∧ ¬ P < q) := by
        simp only [Fin.lt_def]; omega
      have e2 : (Q < p ∧ Q < q ∧ ¬ p < Q ∧ ¬ q < Q) ∨ (p < Q ∧ q < Q ∧ ¬ Q < p ∧ ¬ Q < q) := by
        simp only [Fin.lt_def]; omega
      have e3 : (P < Q ∧ ¬ Q < P) ∨ (Q < P ∧ ¬ P < Q) := by
        simp only [Fin.lt_def]; omega
      obtain ⟨a1, a2⟩ := e0
      rcases e1 with ⟨b1, b2, b3, b4⟩ | ⟨b1, b2, b3, b4⟩ <;>
        rcases e2 with ⟨c1, c2, c3, c4⟩ | ⟨c1, c2, c3, c4⟩ <;>
        rcases e3 with ⟨d1, d2⟩ | ⟨d1, d2⟩ <;>
        simp [a1, a2, b1, b2, b3, b4, c1, c2, c3, c4, d1, d2]
    all_goals (simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq, Fin.ext_iff]; omega)
  have hprod : (∏ ac : Fin n × Fin n,
      crossSign (Equiv.swap p q * π * Equiv.swap p q) (Equiv.swap p q ac.1) (Equiv.swap p q ac.2))
      = ∏ ac : Fin n × Fin n, crossSign (Equiv.swap p q * π * Equiv.swap p q) ac.1 ac.2 :=
    Fintype.prod_equiv (Equiv.prodCongr (Equiv.swap p q) (Equiv.swap p q)) _ _ (fun _ => rfl)
  have hsq : (∏ ac : Fin n × Fin n, crossSign π ac.1 ac.2)
      * (∏ ac : Fin n × Fin n, crossSign π ac.1 ac.2) = 1 := by
    rw [← neg_one_pow_cross, ← pow_add]
    exact Even.neg_one_pow ⟨_, rfl⟩
  rw [Finset.prod_mul_distrib, hprod] at hmul
  rw [neg_one_pow_cross, neg_one_pow_cross]
  linear_combination
    (∏ ac : Fin n × Fin n, crossSign π ac.1 ac.2) * hmul
      - (∏ ac : Fin n × Fin n, crossSign (Equiv.swap p q * π * Equiv.swap p q) ac.1 ac.2) * hsq

/-! ### The pairing `{0, 1}, {2, 3}, …` and the involution -/

/-- The other point of the pair of `x` in the pairing `{0, 1}, {2, 3}, …`. -/
def mate {j : ℕ} (x : Fin (2 * j)) : Fin (2 * j) :=
  ⟨if x.val % 2 = 0 then x.val + 1 else x.val - 1, by
    have := x.isLt
    split_ifs <;> omega⟩

lemma mate_val {j : ℕ} (x : Fin (2 * j)) :
    (mate x).val = if x.val % 2 = 0 then x.val + 1 else x.val - 1 := rfl

lemma mate_mate {j : ℕ} (x : Fin (2 * j)) : mate (mate x) = x := by
  apply Fin.ext
  rw [mate_val, mate_val]
  split_ifs <;> omega

lemma mate_ne {j : ℕ} (x : Fin (2 * j)) : mate x ≠ x := by
  intro h
  have h2 := congrArg Fin.val h
  rw [mate_val] at h2
  split_ifs at h2 <;> omega

/-- The pairing `{0, 1}, {2, 3}, …`. -/
def stdPairing (j : ℕ) : Equiv.Perm (Fin (2 * j)) :=
  ⟨mate, mate, mate_mate, mate_mate⟩

lemma stdPairing_apply {j : ℕ} (x : Fin (2 * j)) : stdPairing j x = mate x := rfl

lemma stdPairing_isPairing (j : ℕ) : IsPairing (stdPairing j) :=
  ⟨fun x => mate_mate x, fun x => mate_ne x⟩

/-- The pairing `{0, 1}, {2, 3}, …` has no crossing. -/
lemma cross_stdPairing (j : ℕ) : cross (stdPairing j) = 0 := by
  unfold cross
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  rintro ⟨a, c⟩ - ⟨h1, h2, -⟩
  simp only [stdPairing_apply, Fin.lt_def, mate_val] at h1 h2
  split_ifs at h2 <;> omega

/-- The points whose partner is not the one of the pairing `{0, 1}, {2, 3}, …`. -/
def bad {j : ℕ} (π : Equiv.Perm (Fin (2 * j))) : Finset (Fin (2 * j)) :=
  univ.filter fun x => π x ≠ mate x

lemma mem_bad {j : ℕ} (π : Equiv.Perm (Fin (2 * j))) (x : Fin (2 * j)) :
    x ∈ bad π ↔ π x ≠ mate x := by
  simp [bad]

lemma bad_eq_empty_iff {j : ℕ} (π : Equiv.Perm (Fin (2 * j))) :
    ¬ (bad π).Nonempty ↔ π = stdPairing j := by
  rw [Finset.not_nonempty_iff_eq_empty]
  constructor
  · intro h
    ext x
    have hx : x ∉ bad π := by rw [h]; exact Finset.notMem_empty x
    rw [mem_bad, not_not] at hx
    rw [hx, stdPairing_apply]
  · rintro rfl
    rw [Finset.eq_empty_iff_forall_notMem]
    intro x
    rw [mem_bad, not_not, stdPairing_apply]

/-- The map of the paper: exchange the points `2 i` and `2 i + 1` for the least `i` such that they
do not form a pair. The least point `p` whose partner is not the one of `{0, 1}, {2, 3}, …` is this
point `2 i`, and `mate p` is `2 i + 1`. -/
def flipFirst {j : ℕ} (π : Equiv.Perm (Fin (2 * j))) : Equiv.Perm (Fin (2 * j)) :=
  if h : (bad π).Nonempty then
    Equiv.swap ((bad π).min' h) (mate ((bad π).min' h)) * π
      * Equiv.swap ((bad π).min' h) (mate ((bad π).min' h))
  else π

lemma min'_eq_of {j : ℕ} (s : Finset (Fin (2 * j))) (h : s.Nonempty) (p : Fin (2 * j))
    (hp : p ∈ s) (hmin : ∀ x, x < p → x ∉ s) : s.min' h = p :=
  le_antisymm (Finset.min'_le _ _ hp) (not_lt.1 fun hlt => hmin _ hlt (Finset.min'_mem _ _))

/-- The properties of the exchange at the least point `p` whose partner is not `mate p`. -/
lemma flip_spec {j : ℕ} (π : Equiv.Perm (Fin (2 * j))) (hπ : IsPairing π) (p : Fin (2 * j))
    (hp : π p ≠ mate p) (hmin : ∀ x, x < p → π x = mate x) :
    IsPairing (Equiv.swap p (mate p) * π * Equiv.swap p (mate p))
    ∧ (Equiv.swap p (mate p) * π * Equiv.swap p (mate p)) p ≠ mate p
    ∧ (∀ x, x < p → (Equiv.swap p (mate p) * π * Equiv.swap p (mate p)) x = mate x)
    ∧ (Equiv.swap p (mate p) * π * Equiv.swap p (mate p)) ≠ π
    ∧ (-1 : ℤ) ^ cross (Equiv.swap p (mate p) * π * Equiv.swap p (mate p)) = -(-1) ^ cross π := by
  obtain ⟨hinv, hfix⟩ := hπ
  -- `p` is even
  have hev : p.val % 2 = 0 := by
    by_contra hodd
    have hm : mate p < p := by
      rw [Fin.lt_def, mate_val, if_neg hodd]; omega
    have h1 := hmin _ hm
    rw [mate_mate] at h1
    have h2 := hinv (mate p)
    rw [h1] at h2
    exact hp h2
  have hq : (mate p).val = p.val + 1 := by rw [mate_val, if_pos hev]
  have hne : p ≠ mate p := fun h => by
    have := congrArg Fin.val h; omega
  have hπq : π (mate p) ≠ p := fun h => by
    have h2 := hinv (mate p)
    rw [h] at h2
    exact hp h2
  have hπq' : π (mate p) ≠ mate p := hfix _
  have hval : (Equiv.swap p (mate p) * π * Equiv.swap p (mate p)) p = π (mate p) := by
    simp only [Equiv.Perm.mul_apply, Equiv.swap_apply_left]
    exact Equiv.swap_apply_of_ne_of_ne hπq hπq'
  refine ⟨⟨fun x => ?_, fun x h => ?_⟩, ?_, fun x hx => ?_, ?_,
    cross_conj_swap π hinv hfix p (mate p) hq hp⟩
  · simp only [Equiv.Perm.mul_apply, Equiv.swap_apply_self, hinv]
  · simp only [Equiv.Perm.mul_apply] at h
    have h2 := congrArg (Equiv.swap p (mate p)) h
    rw [Equiv.swap_apply_self] at h2
    exact hfix _ h2
  · rw [hval]; exact hπq'
  · have hxv : x.val < p.val := hx
    have hmx : (mate x).val < p.val := by
      rw [mate_val]; split_ifs <;> omega
    have h1 : Equiv.swap p (mate p) x = x :=
      Equiv.swap_apply_of_ne_of_ne (fun h => by have := congrArg Fin.val h; omega)
        (fun h => by have := congrArg Fin.val h; omega)
    have h2 : Equiv.swap p (mate p) (mate x) = mate x :=
      Equiv.swap_apply_of_ne_of_ne (fun h => by have := congrArg Fin.val h; omega)
        (fun h => by have := congrArg Fin.val h; omega)
    simp only [Equiv.Perm.mul_apply, h1, hmin x hx, h2]
  · intro h
    have h3 := congrArg (fun τ : Equiv.Perm (Fin (2 * j)) => τ p) h
    simp only [hval] at h3
    exact hne (π.injective h3).symm

lemma flipFirst_spec {j : ℕ} (π : Equiv.Perm (Fin (2 * j))) (hπ : IsPairing π)
    (h : (bad π).Nonempty) :
    IsPairing (flipFirst π) ∧ (bad (flipFirst π)).Nonempty ∧ flipFirst π ≠ π
    ∧ flipFirst (flipFirst π) = π
    ∧ (-1 : ℤ) ^ cross (flipFirst π) = -(-1) ^ cross π := by
  have hp : π ((bad π).min' h) ≠ mate ((bad π).min' h) :=
    (mem_bad π _).1 (Finset.min'_mem _ h)
  have hmin : ∀ x, x < (bad π).min' h → π x = mate x := fun x hx => by
    by_contra hx2
    exact absurd (Finset.min'_le _ _ ((mem_bad π x).2 hx2)) (not_le.2 hx)
  obtain ⟨h1, h2, h3, h4, h5⟩ := flip_spec π hπ _ hp hmin
  have hf : flipFirst π = Equiv.swap ((bad π).min' h) (mate ((bad π).min' h)) * π
      * Equiv.swap ((bad π).min' h) (mate ((bad π).min' h)) := dif_pos h
  have hne : (bad (flipFirst π)).Nonempty := ⟨_, (mem_bad _ _).2 (by rw [hf]; exact h2)⟩
  have hmin' : (bad (flipFirst π)).min' hne = (bad π).min' h :=
    min'_eq_of _ hne _ ((mem_bad _ _).2 (by rw [hf]; exact h2))
      (fun x hx => by rw [mem_bad, not_not, hf]; exact h3 x hx)
  refine ⟨by rw [hf]; exact h1, hne, by rw [hf]; exact h4, ?_, by rw [hf]; exact h5⟩
  have hf2 : flipFirst (flipFirst π)
      = Equiv.swap ((bad (flipFirst π)).min' hne) (mate ((bad (flipFirst π)).min' hne))
        * flipFirst π
        * Equiv.swap ((bad (flipFirst π)).min' hne) (mate ((bad (flipFirst π)).min' hne)) :=
    dif_pos hne
  rw [hf2, hmin', hf]
  ext x
  simp only [Equiv.Perm.mul_apply, Equiv.swap_apply_self]

/-! ### The statements of the lemma -/

/-- The signs `(-1) ^ cross π` of the pairings of `2 j` points sum to `1`. -/
theorem sum_sign_crossings (j : ℕ) : ∑ π ∈ pairings j, (-1 : ℤ) ^ cross π = 1 := by
  rw [← Finset.sum_filter_add_sum_filter_not (pairings j) (fun π => (bad π).Nonempty)]
  have h0 : ∑ π ∈ (pairings j).filter (fun π => (bad π).Nonempty), (-1 : ℤ) ^ cross π = 0 := by
    have hmem : ∀ π ∈ (pairings j).filter (fun π => (bad π).Nonempty),
        IsPairing π ∧ (bad π).Nonempty := fun π hπ => by
      simpa [pairings] using hπ
    refine Finset.sum_involution (fun π _ => flipFirst π) ?_ ?_ ?_ ?_
    · intro π hπ
      obtain ⟨h1, h2⟩ := hmem π hπ
      rw [(flipFirst_spec π h1 h2).2.2.2.2]; ring
    · intro π hπ _
      obtain ⟨h1, h2⟩ := hmem π hπ
      exact (flipFirst_spec π h1 h2).2.2.1
    · intro π hπ
      obtain ⟨h1, h2⟩ := hmem π hπ
      have := flipFirst_spec π h1 h2
      simp only [pairings, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨this.1, this.2.1⟩
    · intro π hπ
      obtain ⟨h1, h2⟩ := hmem π hπ
      exact (flipFirst_spec π h1 h2).2.2.2.1
  have h1 : (pairings j).filter (fun π => ¬ (bad π).Nonempty) = {stdPairing j} := by
    ext π
    simp only [pairings, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
      bad_eq_empty_iff]
    constructor
    · exact fun h => h.2
    · rintro rfl
      exact ⟨stdPairing_isPairing j, rfl⟩
  rw [h0, h1, Finset.sum_singleton, cross_stdPairing]
  norm_num

/-- A permutation of `2 j` points is a pairing if and only if it is a product of `j` disjoint
transpositions. -/
lemma isPairing_iff_cycleType {j : ℕ} (π : Equiv.Perm (Fin (2 * j))) :
    IsPairing π ↔ π.cycleType = Multiset.replicate j 2 := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  constructor
  · rintro ⟨hinv, hfix⟩
    have hsq : π ^ 2 = 1 := by
      ext x
      simp [pow_two, hinv]
    have hall := Equiv.Perm.pow_prime_eq_one_iff.1 hsq
    have hrep := Multiset.eq_replicate_card.2 hall
    have hsupp : π.support = univ := by
      ext x
      simp [Equiv.Perm.mem_support, hfix]
    have hsum := π.sum_cycleType
    rw [hsupp, Finset.card_univ, Fintype.card_fin, hrep, Multiset.sum_replicate, smul_eq_mul]
      at hsum
    have hj : Multiset.card π.cycleType = j := by omega
    rw [hrep, hj]
  · intro h
    have hall : ∀ c ∈ π.cycleType, c = 2 := fun c hc => by
      rw [h] at hc
      exact Multiset.eq_of_mem_replicate hc
    have hsq : π ^ 2 = 1 := Equiv.Perm.pow_prime_eq_one_iff.2 hall
    have hsum := π.sum_cycleType
    rw [h, Multiset.sum_replicate, smul_eq_mul] at hsum
    have hsupp : π.support = univ := by
      apply Finset.eq_univ_of_card
      rw [Fintype.card_fin]; omega
    refine ⟨fun x => ?_, fun x => ?_⟩
    · have := congrArg (fun τ : Equiv.Perm (Fin (2 * j)) => τ x) hsq
      simpa [pow_two] using this
    · have hx : x ∈ π.support := by rw [hsupp]; exact Finset.mem_univ x
      exact Equiv.Perm.mem_support.1 hx

/-- The number of pairings of `2 j` points is `(2 j - 1)‼`. -/
theorem pairings_card (j : ℕ) : (pairings j).card = Nat.doubleFactorial (2 * j - 1) := by
  have hset : pairings j
      = (univ.filter fun π : Equiv.Perm (Fin (2 * j)) => π.cycleType = Multiset.replicate j 2) := by
    ext π
    simp only [pairings, Finset.mem_filter, Finset.mem_univ, true_and, isPairing_iff_cycleType]
  rw [hset, Equiv.Perm.card_of_cycleType]
  have hcond : (Multiset.replicate j 2).sum ≤ Fintype.card (Fin (2 * j))
      ∧ ∀ a ∈ Multiset.replicate j 2, 2 ≤ a := by
    refine ⟨?_, fun a ha => (Multiset.eq_of_mem_replicate ha).ge⟩
    rw [Multiset.sum_replicate, smul_eq_mul, Fintype.card_fin]; omega
  rw [if_pos hcond]
  rcases j with _ | k
  · simp
  · have htf : (Multiset.replicate (k + 1) 2).toFinset = {2} := by
      ext a
      rw [Multiset.mem_toFinset, Multiset.mem_replicate, Finset.mem_singleton]
      simp
    rw [htf, Finset.prod_singleton, Multiset.count_replicate_self, Multiset.sum_replicate,
      Multiset.prod_replicate, smul_eq_mul, Fintype.card_fin]
    apply Nat.div_eq_of_eq_mul_left
    · positivity
    · have e1 : 2 * (k + 1) = (2 * k + 1) + 1 := by ring
      have e2 : 2 * (k + 1) - 1 = 2 * k + 1 := by omega
      have e3 : (k + 1) * 2 = 2 * (k + 1) := by ring
      rw [e2, e3, Nat.sub_self, Nat.factorial_zero, e1, Nat.factorial_eq_mul_doubleFactorial,
        ← e1, Nat.doubleFactorial_two_mul]
      ring

/-- Lemma 2.2 of the paper: exactly `((2 j - 1)‼ + 1) / 2` pairings of `2 j` points have an even
number of crossings. -/
theorem even_crossings_card (j : ℕ) :
    2 * ((pairings j).filter fun π => Even (cross π)).card
      = Nat.doubleFactorial (2 * j - 1) + 1 := by
  have hs := sum_sign_crossings j
  rw [← Finset.sum_filter_add_sum_filter_not (pairings j) (fun π => Even (cross π))] at hs
  have he : ∑ π ∈ (pairings j).filter (fun π => Even (cross π)), (-1 : ℤ) ^ cross π
      = (((pairings j).filter fun π => Even (cross π)).card : ℤ) := by
    rw [Finset.sum_congr rfl (fun π hπ => Even.neg_one_pow (Finset.mem_filter.1 hπ).2)]
    simp
  have ho : ∑ π ∈ (pairings j).filter (fun π => ¬ Even (cross π)), (-1 : ℤ) ^ cross π
      = -(((pairings j).filter fun π => ¬ Even (cross π)).card : ℤ) := by
    rw [Finset.sum_congr rfl (fun π hπ =>
      Odd.neg_one_pow (Nat.not_even_iff_odd.1 (Finset.mem_filter.1 hπ).2))]
    simp
  have hc := Finset.card_filter_add_card_filter_not (s := pairings j)
    (fun π => Even (cross π))
  rw [pairings_card] at hc
  rw [he, ho] at hs
  omega

/-- The same count as a quotient, as it is written in the paper. -/
theorem even_crossings_card' (j : ℕ) :
    ((pairings j).filter fun π => Even (cross π)).card
      = (Nat.doubleFactorial (2 * j - 1) + 1) / 2 := by
  have := even_crossings_card j
  omega

end Hypercube

#print axioms Hypercube.pairings_card
#print axioms Hypercube.sum_sign_crossings
#print axioms Hypercube.even_crossings_card
#print axioms Hypercube.even_crossings_card'
