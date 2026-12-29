import Mathlib

/-!
Huang's signed adjacency matrix of the hypercube, the trace identity for a vertex set and its
complement, the bound on the size of a set of maximum degree at most `n` that follows from it for
every power, and its exponential form.
-/

open Finset

set_option linter.deprecated false

namespace Hypercube

/-- The point that arises from `x` by changing coordinate `i`. -/
def flipAt {ι : Type*} [DecidableEq ι] (x : ι → Bool) (i : ι) : ι → Bool :=
  Function.update x i (!x i)

/-- The number of neighbours of `x` in `S`: every neighbour of `x` in the cube is `flipAt x i` for
exactly one coordinate `i`. -/
def degIn {ι : Type*} [Fintype ι] [DecidableEq ι] (S : Finset (ι → Bool)) (x : ι → Bool) : ℕ :=
  (univ.filter fun i => flipAt x i ∈ S).card

/-- The subgraph of the cube induced by `S` has maximum degree at most `n`. -/
def MaxDeg {ι : Type*} [Fintype ι] [DecidableEq ι] (S : Finset (ι → Bool)) (n : ℕ) : Prop :=
  ∀ x ∈ S, degIn S x ≤ n

/-- The vertices of the `N`-dimensional cube. -/
abbrev Cube (N : ℕ) := Fin N → Bool

/-- The sign of the edge in direction `i` at `x`: `-1` to the number of ones of `x` before `i`. -/
def sgn {N : ℕ} (i : Fin N) (x : Cube N) : ℝ :=
  ∏ k ∈ univ.filter (fun k => k < i), if x k then -1 else 1

/-- Huang's signed matrix of the edges in direction `i`. -/
def dirMat {N : ℕ} (i : Fin N) : Matrix (Cube N) (Cube N) ℝ :=
  fun x y => if y = flipAt x i then sgn i x else 0

/-- The sum of the matrices of the directions in `Y`. -/
def signed {N : ℕ} (Y : Finset (Fin N)) : Matrix (Cube N) (Cube N) ℝ := ∑ i ∈ Y, dirMat i

/-- The matrix that agrees with `M` if both indices are in `S` and is zero elsewhere. -/
def restr {N : ℕ} (S : Finset (Cube N)) (M : Matrix (Cube N) (Cube N) ℝ) :
    Matrix (Cube N) (Cube N) ℝ :=
  fun x y => if x ∈ S ∧ y ∈ S then M x y else 0

section basic

variable {ι : Type*} [DecidableEq ι]

lemma flipAt_same (x : ι → Bool) (i : ι) : flipAt x i i = !x i := by simp [flipAt]

lemma flipAt_ne (x : ι → Bool) {i k : ι} (h : k ≠ i) : flipAt x i k = x k := by
  simp [flipAt, h]

@[simp] lemma flipAt_flipAt (x : ι → Bool) (i : ι) : flipAt (flipAt x i) i = x := by
  funext k
  by_cases h : k = i
  · subst h; simp [flipAt_same]
  · simp [flipAt_ne _ h]

lemma flipAt_comm (x : ι → Bool) (i j : ι) :
    flipAt (flipAt x i) j = flipAt (flipAt x j) i := by
  funext k
  by_cases hi : k = i <;> by_cases hj : k = j
  · subst hi; subst hj; rfl
  · subst hi; simp [flipAt_same, flipAt_ne _ hj]
  · subst hj; simp [flipAt_same, flipAt_ne _ hi]
  · simp [flipAt_ne _ hi, flipAt_ne _ hj]

lemma eq_flipAt_iff (x y : ι → Bool) (i : ι) : y = flipAt x i ↔ x = flipAt y i := by
  constructor <;> (rintro rfl; simp)

end basic

variable {N : ℕ}

lemma sgn_flipAt_of_not_lt (x : Cube N) {i j : Fin N} (h : ¬ j < i) :
    sgn i (flipAt x j) = sgn i x := by
  unfold sgn
  refine prod_congr rfl fun k hk => ?_
  have : k ≠ j := by rintro rfl; exact h (by simpa using hk)
  rw [flipAt_ne _ this]

lemma sgn_flipAt_of_lt (x : Cube N) {i j : Fin N} (h : j < i) :
    sgn i (flipAt x j) = - sgn i x := by
  unfold sgn
  have hj : j ∈ univ.filter (fun k : Fin N => k < i) := by simpa using h
  rw [← mul_prod_erase _ _ hj, ← mul_prod_erase _ _ hj, flipAt_same]
  have : ∏ k ∈ (univ.filter (fun k : Fin N => k < i)).erase j,
      (if flipAt x j k then (-1 : ℝ) else 1) =
      ∏ k ∈ (univ.filter (fun k : Fin N => k < i)).erase j, (if x k then (-1 : ℝ) else 1) :=
    prod_congr rfl fun k hk => by rw [flipAt_ne _ (ne_of_mem_erase hk)]
  rw [this]
  cases x j <;> simp

lemma sgn_mul_self (i : Fin N) (x : Cube N) : sgn i x * sgn i x = 1 := by
  unfold sgn
  rw [← prod_mul_distrib]
  refine prod_eq_one fun k _ => ?_
  split_ifs <;> norm_num

lemma mul_dirMat (M : Matrix (Cube N) (Cube N) ℝ) (i : Fin N) (x y : Cube N) :
    (M * dirMat i) x y = M x (flipAt y i) * sgn i y := by
  rw [Matrix.mul_apply, sum_eq_single (flipAt y i)]
  · simp [dirMat, sgn_flipAt_of_not_lt]
  · intro z _ hz
    have : ¬ y = flipAt z i := fun h => hz ((eq_flipAt_iff _ _ _).1 h)
    simp [dirMat, this]
  · simp

lemma dirMat_mul_self (i : Fin N) : dirMat i * dirMat i = 1 := by
  ext x y
  rw [mul_dirMat, dirMat, Matrix.one_apply]
  by_cases h : x = y
  · subst h; simp [sgn_mul_self]
  · have : ¬ flipAt y i = flipAt x i := fun e => h (by
      have := congrArg (fun z => flipAt z i) e
      simpa using this.symm)
    simp [this, h]

lemma dirMat_anticomm {i j : Fin N} (h : i ≠ j) :
    dirMat i * dirMat j = - (dirMat j * dirMat i) := by
  ext x y
  rw [Matrix.neg_apply, mul_dirMat, mul_dirMat, dirMat, dirMat]
  have e : flipAt y j = flipAt x i ↔ flipAt y i = flipAt x j := by
    rw [eq_flipAt_iff, eq_flipAt_iff (x := x), flipAt_comm]
  by_cases hy : flipAt y j = flipAt x i
  · have hy' := e.1 hy
    have hyx : y = flipAt (flipAt x i) j := (eq_flipAt_iff _ _ _).1 hy.symm
    rw [if_pos hy, if_pos hy', hyx]
    rcases lt_or_gt_of_ne h with hl | hl
    · rw [sgn_flipAt_of_not_lt (i := j) _ (lt_irrefl j), sgn_flipAt_of_lt _ hl,
        sgn_flipAt_of_not_lt (i := i) _ (not_lt.2 hl.le), sgn_flipAt_of_not_lt _ (lt_irrefl i)]
      ring
    · rw [sgn_flipAt_of_not_lt (i := j) _ (lt_irrefl j),
        sgn_flipAt_of_not_lt _ (not_lt.2 hl.le),
        sgn_flipAt_of_lt (i := i) _ hl, sgn_flipAt_of_not_lt _ (lt_irrefl i)]
      ring
  · rw [if_neg hy, if_neg (fun h' => hy (e.2 h'))]; simp

/-- The signed matrices of the directions square to the identity and anticommute, so the matrix of
a set `Y` of directions squares to the number of its elements times the identity. -/
theorem signed_sq (N : ℕ) :
    (∀ i : Fin N, dirMat i * dirMat i = 1) ∧
    (∀ i j : Fin N, i ≠ j → dirMat i * dirMat j = - (dirMat j * dirMat i)) ∧
    (∀ Y : Finset (Fin N), signed Y * signed Y = (Y.card : ℝ) • 1) := by
  refine ⟨dirMat_mul_self, fun i j h => dirMat_anticomm h, fun Y => ?_⟩
  induction Y using Finset.induction_on with
  | empty => simp [signed]
  | insert a Y ha ih =>
    have e : signed (insert a Y) = dirMat a + signed Y := by simp [signed, sum_insert ha]
    have c : dirMat a * signed Y = - (signed Y * dirMat a) := by
      unfold signed
      rw [mul_sum, sum_mul, ← sum_neg_distrib]
      exact sum_congr rfl fun i hi => dirMat_anticomm (fun h => ha (h ▸ hi))
    rw [e, add_mul, mul_add, mul_add, ih, dirMat_mul_self, c, card_insert_of_notMem ha]
    push_cast
    rw [add_smul, one_smul]
    abel

/-- The matrix of all directions has at `(x, y)` the sign of the edge if `x` and `y` are adjacent. -/
lemma signed_univ_flipAt (x : Cube N) (i : Fin N) :
    signed univ x (flipAt x i) = sgn i x := by
  unfold signed
  rw [Matrix.sum_apply, sum_eq_single i]
  · simp [dirMat]
  · intro j _ hj
    have : ¬ flipAt x i = flipAt x j := fun h => by
      have := congrFun h i
      rw [flipAt_same, flipAt_ne _ (Ne.symm hj)] at this
      cases hx : x i <;> simp [hx] at this
    simp [dirMat, this]
  · simp

/-! ### The trace identity -/

/-- The diagonal matrix that is `1` on `S` and `-1` on the complement. -/
def signDiag (S : Finset (Cube N)) : Matrix (Cube N) (Cube N) ℝ :=
  Matrix.diagonal fun x => if x ∈ S then 1 else -1

lemma restr_mul_compl (S : Finset (Cube N)) (M M' : Matrix (Cube N) (Cube N) ℝ) :
    restr S M * restr Sᶜ M' = 0 := by
  ext x y
  rw [Matrix.mul_apply]
  refine sum_eq_zero fun z _ => ?_
  by_cases hz : z ∈ S <;> simp [restr, hz]

lemma restr_compl_mul (S : Finset (Cube N)) (M M' : Matrix (Cube N) (Cube N) ℝ) :
    restr Sᶜ M * restr S M' = 0 := by
  ext x y
  rw [Matrix.mul_apply]
  refine sum_eq_zero fun z _ => ?_
  by_cases hz : z ∈ S <;> simp [restr, hz]

lemma restr_add_pow (S : Finset (Cube N)) (M : Matrix (Cube N) (Cube N) ℝ) (k : ℕ) :
    (restr S M + restr Sᶜ M) ^ (k + 1) = restr S M ^ (k + 1) + restr Sᶜ M ^ (k + 1) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, ih, mul_add, add_mul, add_mul, pow_succ (restr S M) (k + 1),
      pow_succ (restr Sᶜ M) (k + 1)]
    have h1 : restr S M ^ (k + 1) * restr Sᶜ M = 0 := by
      rw [pow_succ, mul_assoc, restr_mul_compl, mul_zero]
    have h2 : restr Sᶜ M ^ (k + 1) * restr S M = 0 := by
      rw [pow_succ, mul_assoc, restr_compl_mul, mul_zero]
    rw [h1, h2]; abel

lemma signDiag_mul_restr (S : Finset (Cube N)) (M : Matrix (Cube N) (Cube N) ℝ) :
    signDiag S * restr S M = restr S M := by
  ext x y
  rw [signDiag, Matrix.diagonal_mul]
  by_cases hx : x ∈ S <;> simp [restr, hx]

lemma signDiag_mul_restr_compl (S : Finset (Cube N)) (M : Matrix (Cube N) (Cube N) ℝ) :
    signDiag S * restr Sᶜ M = - restr Sᶜ M := by
  ext x y
  rw [signDiag, Matrix.diagonal_mul]
  by_cases hx : x ∈ S <;> by_cases hy : y ∈ S <;> simp [restr, hx, hy]

lemma signDiag_sq (S : Finset (Cube N)) : signDiag S * signDiag S = 1 := by
  rw [signDiag, Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
  congr 1; funext x; split_ifs <;> norm_num

lemma trace_signDiag (S : Finset (Cube N)) :
    (signDiag S).trace = 2 * (S.card : ℝ) - 2 ^ N := by
  rw [signDiag, Matrix.trace_diagonal]
  have : ∀ x : Cube N, (if x ∈ S then (1 : ℝ) else -1) = 2 * (if x ∈ S then 1 else 0) - 1 := by
    intro x; split_ifs <;> norm_num
  simp_rw [this]
  rw [sum_sub_distrib, ← mul_sum]
  simp

lemma trace_anticomm {G L Q : Matrix (Cube N) (Cube N) ℝ} (hGL : G * L = - (L * G))
    (hc : L * Q = Q * L) : (G * (L * L) * Q).trace = 0 := by
  have : (G * (L * L) * Q).trace = - (G * (L * L) * Q).trace := by
    calc (G * (L * L) * Q).trace = ((G * L) * (L * Q)).trace := by simp only [mul_assoc]
      _ = - (L * (G * (L * Q))).trace := by rw [hGL, neg_mul, Matrix.trace_neg, mul_assoc]
      _ = - ((G * (L * Q)) * L).trace := by rw [Matrix.trace_mul_comm]
      _ = - (G * (L * L) * Q).trace := by
          rw [mul_assoc G, mul_assoc L, ← hc]; simp only [mul_assoc]
  linarith

/-- The difference of the traces of the even powers of the signed matrix, restricted to `S` and to
the complement of `S`, is `2 |S| - 2 ^ N` times a power of `N`. -/
theorem trace_identity (S : Finset (Cube N)) {j : ℕ} (hj : 1 ≤ j) :
    (2 * (S.card : ℝ) - 2 ^ N) * (N : ℝ) ^ j =
      (restr S (signed univ) ^ (2 * j)).trace - (restr Sᶜ (signed univ) ^ (2 * j)).trace := by
  set A : Matrix (Cube N) (Cube N) ℝ := signed univ with hA
  set G := signDiag S with hG
  set B := restr S A + restr Sᶜ A with hB
  set L := A - B with hL
  have hA2 : A * A = (N : ℝ) • 1 := by
    have := (signed_sq N).2.2 univ
    simpa using this
  have hGB : G * B = B * G := by
    ext x y
    rw [hG, signDiag, Matrix.diagonal_mul, Matrix.mul_diagonal]
    by_cases hx : x ∈ S <;> by_cases hy : y ∈ S <;> simp [hB, restr, hx, hy]
  have hGL : G * L = - (L * G) := by
    ext x y
    rw [Matrix.neg_apply, hG, signDiag, Matrix.diagonal_mul, Matrix.mul_diagonal]
    by_cases hx : x ∈ S <;> by_cases hy : y ∈ S <;> simp [hL, hB, restr, hx, hy]
  have hGG : G * G = 1 := signDiag_sq S
  have hABL : A = B + L := by rw [hL]; abel
  have h1 : B * B + B * L + (L * B + L * L) = (N : ℝ) • 1 := by
    rw [← hA2, hABL]; noncomm_ring
  have h2 : B * B - B * L - (L * B - L * L) = (N : ℝ) • 1 := by
    have e : G * (A * A) * G = (N : ℝ) • 1 := by rw [hA2]; simp [hGG]
    rw [← e, hABL]
    have e1 : G * ((B + L) * (B + L)) * G = (G * (B + L)) * ((B + L) * G) := by noncomm_ring
    have e2 : (B + L) * G = G * (B - L) := by rw [add_mul, mul_sub, hGB, hGL]; abel
    have e3 : G * (B + L) = (B - L) * G := by rw [mul_add, sub_mul, hGB, hGL]; abel
    rw [e1, e2, e3, mul_assoc, ← mul_assoc G G, hGG, one_mul]
    noncomm_ring
  have h3 : B * B = (N : ℝ) • 1 - L * L := by
    have h4 : (2 : ℝ) • (B * B + L * L) = (2 : ℝ) • ((N : ℝ) • 1) := by
      rw [two_smul, two_smul]
      nth_rewrite 1 [← h1]
      rw [← h2]; abel
    have h5 := smul_right_injective _ (two_ne_zero (α := ℝ)) h4
    rw [← h5]; abel
  have hcomm : Commute L (B * B) := by
    rw [h3]
    refine Commute.sub_right ?_ (Commute.mul_right (Commute.refl L) (Commute.refl L))
    exact (Commute.one_right L).smul_right _
  have key : ∀ i : ℕ, (G * (B * B) ^ i).trace = (N : ℝ) ^ i * G.trace := by
    intro i
    induction i with
    | zero => simp
    | succ i ih =>
      have hz : (G * (L * L) * (B * B) ^ i).trace = 0 :=
        trace_anticomm hGL (hcomm.pow_right i)
      have : G * (B * B) ^ (i + 1) = (N : ℝ) • (G * (B * B) ^ i) - G * (L * L) * (B * B) ^ i := by
        rw [pow_succ', ← mul_assoc]
        nth_rewrite 1 [h3]
        rw [mul_sub, sub_mul]; simp
      rw [this, Matrix.trace_sub, hz, Matrix.trace_smul, ih, sub_zero, smul_eq_mul, pow_succ]
      ring
  obtain ⟨k, rfl⟩ : ∃ k, j = k + 1 := ⟨j - 1, by omega⟩
  have e := key (k + 1)
  rw [trace_signDiag, ← pow_two, ← pow_mul] at e
  rw [mul_comm, ← e, ← Matrix.trace_sub]
  congr 1
  rw [show 2 * (k + 1) = (2 * k + 1) + 1 by ring, hB, restr_add_pow, mul_add,
    pow_succ' (restr S A), pow_succ' (restr Sᶜ A), ← mul_assoc, ← mul_assoc, hG,
    signDiag_mul_restr, signDiag_mul_restr_compl]
  simp [sub_eq_add_neg]

/-! ### Closed walks with signs -/

/-- The product of the matrices of the directions in a list, the head of the list last. -/
def listMat : List (Fin N) → Matrix (Cube N) (Cube N) ℝ
  | [] => 1
  | i :: L => listMat L * dirMat i

lemma listMat_mul_mem (L : List (Fin N)) {i : Fin N} (hi : i ∈ L) :
    listMat L * dirMat i = (-1 : ℝ) ^ (L.idxOf i) • listMat (L.erase i) := by
  induction L with
  | nil => simp at hi
  | cons a L ih =>
    by_cases h : a = i
    · subst h
      simp [listMat, mul_assoc, dirMat_mul_self]
    · have hi' : i ∈ L := by
        rcases List.mem_cons.1 hi with h' | h'
        · exact absurd h'.symm h
        · exact h'
      rw [List.idxOf_cons_ne _ h, List.erase_cons_tail (by simpa using h)]
      simp only [listMat]
      rw [mul_assoc, dirMat_anticomm h, mul_neg, ← mul_assoc, ih hi', pow_succ]
      simp

lemma listMat_ne_zero (L : List (Fin N)) (hL : L.Nodup) (x y : Cube N) (h : listMat L x y ≠ 0) :
    ∀ i, i ∈ L ↔ x i ≠ y i := by
  induction L generalizing y with
  | nil =>
    intro i
    have : x = y := by
      by_contra hxy
      exact h (by simp [listMat, hxy])
    simp [this]
  | cons a L ih =>
    rw [listMat, mul_dirMat] at h
    have h' := ih (List.nodup_cons.1 hL).2 _ (left_ne_zero_of_mul h)
    intro i
    by_cases hi : i = a
    · subst hi
      have h1 := h' i
      have h2 : i ∉ L := (List.nodup_cons.1 hL).1
      rw [flipAt_same] at h1
      simp only [List.mem_cons, true_or, true_iff]
      intro e
      exact h2 (h1.2 (by rw [e]; cases y i <;> simp))
    · have h1 := h' i
      rw [flipAt_ne _ hi] at h1
      simp [hi, h1]

/-- The recursion for the closed walks: `r` steps are left, `k` directions are open, and `s` is the
sign. A step either opens a direction or closes one of the open ones. -/
def walkBound (n : ℕ) : ℕ → ℕ → Bool → ℝ
  | 0, k, s => if k = 0 ∧ s = true then 1 else 0
  | r + 1, k, s => n * walkBound n r (k + 1) s +
      ∑ t ∈ range k, walkBound n r (k - 1) (if Even t then s else !s)

lemma walkBound_nonneg (n r k : ℕ) (s : Bool) : 0 ≤ walkBound n r k s := by
  induction r generalizing k s with
  | zero => unfold walkBound; split_ifs <;> norm_num
  | succ r ih =>
    unfold walkBound
    exact add_nonneg (mul_nonneg (Nat.cast_nonneg _) (ih _ _)) (sum_nonneg fun t _ => ih _ _)

lemma signed_mul_apply (Y : Finset (Fin N)) (M : Matrix (Cube N) (Cube N) ℝ) (x z : Cube N) :
    (signed Y * M) x z = ∑ i ∈ Y, sgn i x * M (flipAt x i) z := by
  unfold signed
  rw [sum_mul, Matrix.sum_apply]
  refine sum_congr rfl fun i _ => ?_
  rw [Matrix.mul_apply, sum_eq_single (flipAt x i)]
  · simp [dirMat]
  · intro y _ hy; simp [dirMat, hy]
  · simp

lemma restr_mul_apply (S : Finset (Cube N)) (M : Matrix (Cube N) (Cube N) ℝ) {u : Cube N}
    (hu : u ∈ S) (z : Cube N) :
    (restr S (signed univ) * M) u z =
      ∑ i, if flipAt u i ∈ S then sgn i u * M (flipAt u i) z else 0 := by
  obtain ⟨M', hM'⟩ : ∃ M' : Matrix (Cube N) (Cube N) ℝ,
      ∀ y w, M' y w = if y ∈ S then M y w else 0 :=
    ⟨fun y w => if y ∈ S then M y w else 0, fun _ _ => rfl⟩
  have : (restr S (signed univ) * M) u z = (signed (univ : Finset (Fin N)) * M') u z := by
    rw [Matrix.mul_apply, Matrix.mul_apply]
    refine sum_congr rfl fun y _ => ?_
    rw [hM']
    by_cases hy : y ∈ S <;> simp [restr, hu, hy]
  rw [this, signed_mul_apply]
  refine sum_congr rfl fun i _ => ?_
  rw [hM']
  split_ifs <;> simp

lemma sum_idxOf (L : List (Fin N)) (hL : L.Nodup) (F : ℕ → ℝ) :
    ∑ i, (if i ∈ L then F (L.idxOf i) else 0) = ∑ t ∈ range L.length, F t := by
  rw [← sum_filter]
  refine sum_nbij (fun i => L.idxOf i) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro i hi
    simp only [mem_filter, mem_univ, true_and] at hi
    exact mem_range.2 (List.idxOf_lt_length_iff.2 hi)
  · intro i hi j hj h
    simp only [coe_filter, mem_univ, true_and, Set.mem_setOf_eq] at hi hj
    exact (List.idxOf_inj hi).1 h
  · intro t ht
    have ht' : t < L.length := by simpa using ht
    exact ⟨L[t], by simp, hL.idxOf_getElem t ht'⟩

/-- An entry of a power of the restricted matrix, times the sign of the open directions, is at most
the number of walks that the recursion counts. -/
lemma walk_le {S : Finset (Cube N)} {n : ℕ} (hS : MaxDeg S n) (r : ℕ) :
    ∀ (L : List (Fin N)) (_ : L.Nodup) (s : Bool) (x u : Cube N) (_ : u ∈ S),
      (if s then (1 : ℝ) else -1) * (listMat L x u * (restr S (signed univ) ^ r) u x) ≤
        walkBound n r L.length s := by
  induction r with
  | zero =>
    intro L hL s x u hu
    rw [pow_zero, Matrix.one_apply]
    by_cases hx : u = x
    · subst hx
      cases L with
      | nil => cases s <;> simp [listMat, walkBound]
      | cons a L =>
        have : listMat (a :: L) u u = 0 := by
          by_contra h
          have := (listMat_ne_zero _ hL _ _ h a).1 (by simp)
          exact this rfl
        rw [this]; simp [walkBound]
    · rw [if_neg hx]; simpa using walkBound_nonneg n 0 L.length s
  | succ r ih =>
    intro L hL s x u hu
    set P := restr S (signed univ : Matrix (Cube N) (Cube N) ℝ) ^ r with hP
    rw [pow_succ', restr_mul_apply S _ hu, mul_sum, mul_sum]
    have hterm : ∀ i : Fin N,
        (if s then (1 : ℝ) else -1) * (listMat L x u *
          (if flipAt u i ∈ S then sgn i u * P (flipAt u i) x else 0)) ≤
        (if flipAt u i ∈ S then walkBound n r (L.length + 1) s else 0) +
        (if i ∈ L then walkBound n r (L.length - 1) (if Even (L.idxOf i) then s else !s) else 0) := by
      intro i
      have n1 := walkBound_nonneg n r (L.length + 1) s
      by_cases hf : flipAt u i ∈ S
      · rw [if_pos hf, if_pos hf]
        have e : listMat L x u * (sgn i u * P (flipAt u i) x) =
            (listMat L * dirMat i) x (flipAt u i) * P (flipAt u i) x := by
          rw [mul_dirMat, flipAt_flipAt, sgn_flipAt_of_not_lt _ (lt_irrefl i), mul_assoc]
        rw [e]
        by_cases hi : i ∈ L
        · rw [if_pos hi, listMat_mul_mem L hi, Matrix.smul_apply, smul_eq_mul]
          have hlen : (L.erase i).length = L.length - 1 := List.length_erase_of_mem hi
          have h := ih (L.erase i) (hL.erase i) (if Even (L.idxOf i) then s else !s) x _ hf
          rw [hlen] at h
          have : (if s then (1 : ℝ) else -1) * ((-1) ^ (L.idxOf i) * listMat (L.erase i) x
              (flipAt u i) * P (flipAt u i) x) ≤
              walkBound n r (L.length - 1) (if Even (L.idxOf i) then s else !s) := by
            refine le_trans (le_of_eq ?_) h
            rcases Nat.even_or_odd (L.idxOf i) with he | ho
            · rw [he.neg_one_pow, if_pos he]; ring
            · rw [ho.neg_one_pow, if_neg (Nat.not_even_iff_odd.2 ho)]
              cases s <;> simp
          linarith
        · rw [if_neg hi]
          have h := ih (i :: L) (List.nodup_cons.2 ⟨hi, hL⟩) s x _ hf
          simp only [listMat, List.length_cons] at h
          linarith
      · rw [if_neg hf, if_neg hf]
        have : 0 ≤ (if i ∈ L then walkBound n r (L.length - 1)
            (if Even (L.idxOf i) then s else !s) else 0) := by
          split_ifs <;> first | rfl | exact walkBound_nonneg _ _ _ _
        simpa using this
    refine (sum_le_sum fun i _ => hterm i).trans ?_
    rw [sum_add_distrib, sum_idxOf L hL
      (fun t => walkBound n r (L.length - 1) (if Even t then s else !s)), ← sum_filter, sum_const,
      nsmul_eq_mul]
    show _ ≤ (n : ℝ) * walkBound n r (L.length + 1) s + _
    have hc : ((univ.filter fun i => flipAt u i ∈ S).card : ℝ) ≤ n := by exact_mod_cast hS u hu
    have := mul_le_mul_of_nonneg_right hc (walkBound_nonneg n r (L.length + 1) s)
    linarith

lemma walkBound_eq_zero (n r : ℕ) : ∀ (k : ℕ) (s : Bool), r < k → walkBound n r k s = 0 := by
  induction r with
  | zero => intro k s h; simp [walkBound, Nat.pos_iff_ne_zero.1 h]
  | succ r ih =>
    intro k s h
    unfold walkBound
    rw [ih _ _ (by omega), sum_eq_zero fun t _ => ih _ _ (by omega)]
    simp

lemma walkBound_total (n r : ℕ) : ∀ k m : ℕ, r = k + 2 * m →
    walkBound n r k true + walkBound n r k false =
      (n : ℝ) ^ m * ((k + 2 * m).factorial : ℝ) / ((m.factorial : ℝ) * 2 ^ m) := by
  induction r with
  | zero =>
    intro k m h
    obtain rfl : k = 0 := by omega
    obtain rfl : m = 0 := by omega
    simp [walkBound]
  | succ r ih =>
    intro k m h
    have hs : walkBound n (r + 1) k true + walkBound n (r + 1) k false =
        n * (walkBound n r (k + 1) true + walkBound n r (k + 1) false) +
        k * (walkBound n r (k - 1) true + walkBound n r (k - 1) false) := by
      have : ∀ t ∈ range k, walkBound n r (k - 1) (if Even t then true else !true) +
          walkBound n r (k - 1) (if Even t then false else !false) =
          walkBound n r (k - 1) true + walkBound n r (k - 1) false := by
        intro t _; split_ifs
        · rfl
        · exact add_comm _ _
      have h2 := sum_congr rfl this
      rw [sum_add_distrib, sum_const, card_range, nsmul_eq_mul] at h2
      conv_lhs => unfold walkBound
      linarith
    rw [hs]
    have hf : ((k + 2 * m).factorial : ℝ) = (k + 2 * m : ℝ) * (r.factorial : ℝ) := by
      rw [← h, Nat.factorial_succ]; push_cast
      have : (r : ℝ) + 1 = k + 2 * m := by exact_mod_cast h
      rw [this]
    have hA : (n : ℝ) * (walkBound n r (k + 1) true + walkBound n r (k + 1) false) =
        (n : ℝ) ^ m * (2 * m) * (r.factorial : ℝ) / ((m.factorial : ℝ) * 2 ^ m) := by
      cases m with
      | zero =>
        rw [walkBound_eq_zero _ _ _ _ (by omega), walkBound_eq_zero _ _ _ _ (by omega)]; simp
      | succ m =>
        have hr : r = (k + 1) + 2 * m := by omega
        rw [ih _ _ hr, ← hr, Nat.factorial_succ]
        have h1 : (m.factorial : ℝ) ≠ 0 := by exact_mod_cast m.factorial_ne_zero
        have h2 : (m : ℝ) + 1 ≠ 0 := by positivity
        push_cast
        field_simp
        ring
    have hB : (k : ℝ) * (walkBound n r (k - 1) true + walkBound n r (k - 1) false) =
        (n : ℝ) ^ m * k * (r.factorial : ℝ) / ((m.factorial : ℝ) * 2 ^ m) := by
      cases k with
      | zero => simp
      | succ k =>
        have hr : r = k + 2 * m := by omega
        rw [Nat.add_sub_cancel, ih _ _ hr, ← hr]
        ring
    rw [hA, hB, hf]; ring

lemma walkBound_diff_succ (n r k : ℕ) :
    walkBound n (r + 1) k true - walkBound n (r + 1) k false =
      n * (walkBound n r (k + 1) true - walkBound n r (k + 1) false) +
      (∑ t ∈ range k, (-1 : ℝ) ^ t) *
        (walkBound n r (k - 1) true - walkBound n r (k - 1) false) := by
  have : ∀ t ∈ range k, walkBound n r (k - 1) (if Even t then true else !true) -
      walkBound n r (k - 1) (if Even t then false else !false) =
      (-1 : ℝ) ^ t * (walkBound n r (k - 1) true - walkBound n r (k - 1) false) := by
    intro t _
    rcases Nat.even_or_odd t with he | ho
    · rw [if_pos he, if_pos he, he.neg_one_pow, one_mul]
    · rw [if_neg (Nat.not_even_iff_odd.2 ho), if_neg (Nat.not_even_iff_odd.2 ho), ho.neg_one_pow]
      simp
  have h2 := sum_congr rfl this
  rw [sum_sub_distrib, ← sum_mul] at h2
  conv_lhs => unfold walkBound
  linarith

lemma walkBound_diff_zero (n r : ℕ) : ∀ k : ℕ, 2 ≤ k →
    walkBound n r k true - walkBound n r k false = 0 := by
  induction r with
  | zero => intro k hk; simp [walkBound, show k ≠ 0 by omega]
  | succ r ih =>
    intro k hk
    rw [walkBound_diff_succ, ih (k + 1) (by omega)]
    rcases Nat.lt_or_ge 2 k with h | h
    · rw [ih (k - 1) (by omega)]; simp
    · obtain rfl : k = 2 := by omega
      simp [sum_range_succ]

lemma walkBound_diff (n j : ℕ) :
    walkBound n (2 * j) 0 true - walkBound n (2 * j) 0 false = (n : ℝ) ^ j := by
  induction j with
  | zero => simp [walkBound]
  | succ j ih =>
    rw [show 2 * (j + 1) = (2 * j + 1) + 1 by ring, walkBound_diff_succ, walkBound_diff_succ,
      walkBound_diff_zero n _ (0 + 1 + 1) (by omega)]
    simp only [zero_add, Nat.sub_self, sum_range_one, pow_zero, sum_range_zero, ih]
    rw [pow_succ]; ring

/-- The number of pairings of `2 j` points, as a real number. -/
lemma doubleFactorial_eq (j : ℕ) (hj : 1 ≤ j) :
    ((2 * j - 1).doubleFactorial : ℝ) = ((2 * j).factorial : ℝ) / ((j.factorial : ℝ) * 2 ^ j) := by
  have h1 : (2 * j).factorial = (2 * j).doubleFactorial * (2 * j - 1).doubleFactorial := by
    have := Nat.factorial_eq_mul_doubleFactorial (2 * j - 1)
    rwa [show 2 * j - 1 + 1 = 2 * j by omega] at this
  rw [Nat.doubleFactorial_two_mul] at h1
  have h2 : (j.factorial : ℝ) ≠ 0 := by exact_mod_cast j.factorial_ne_zero
  rw [h1]; push_cast; field_simp

lemma walkBound_value (n j : ℕ) (hj : 1 ≤ j) :
    walkBound n (2 * j) 0 true =
      (n : ℝ) ^ j * ((((2 * j - 1).doubleFactorial : ℝ) + 1) / 2) := by
  have h1 := walkBound_total n (2 * j) 0 j (by ring)
  have h2 := walkBound_diff n j
  rw [zero_add, mul_div_assoc, ← doubleFactorial_eq j hj] at h1
  linarith

/-- The trace of an even power of the signed matrix restricted to a set of maximum degree `n`. -/
theorem trace_pow_le {S : Finset (Cube N)} {n j : ℕ} (hS : MaxDeg S n) (hj : 1 ≤ j) :
    (restr S (signed univ) ^ (2 * j)).trace ≤
      S.card * ((n : ℝ) ^ j * ((((2 * j - 1).doubleFactorial : ℝ) + 1) / 2)) := by
  unfold Matrix.trace
  rw [← walkBound_value n j hj]
  have : ∀ x : Cube N, (restr S (signed univ) ^ (2 * j)).diag x ≤
      if x ∈ S then walkBound n (2 * j) 0 true else 0 := by
    intro x
    rw [Matrix.diag_apply]
    split_ifs with hx
    · have := walk_le hS (2 * j) [] List.nodup_nil true x x hx
      simpa [listMat] using this
    · obtain ⟨k, hk⟩ : ∃ k, 2 * j = k + 1 := ⟨2 * j - 1, by omega⟩
      rw [hk, pow_succ', Matrix.mul_apply]
      exact le_of_eq (sum_eq_zero fun y _ => by simp [restr, hx])
  refine (sum_le_sum fun x _ => this x).trans ?_
  rw [← sum_filter]; simp

lemma signed_symm (Y : Finset (Fin N)) (x y : Cube N) : signed Y x y = signed Y y x := by
  unfold signed
  rw [Matrix.sum_apply, Matrix.sum_apply]
  refine sum_congr rfl fun i _ => ?_
  unfold dirMat
  by_cases h : y = flipAt x i
  · rw [if_pos h, if_pos ((eq_flipAt_iff _ _ _).1 h), h, sgn_flipAt_of_not_lt _ (lt_irrefl i)]
  · rw [if_neg h, if_neg fun h' => h ((eq_flipAt_iff _ _ _).1 h')]

lemma trace_pow_nonneg (S : Finset (Cube N)) (j : ℕ) :
    0 ≤ (restr S (signed univ) ^ (2 * j)).trace := by
  have hs : (restr S (signed univ : Matrix (Cube N) (Cube N) ℝ)).IsSymm := by
    ext x y
    rw [Matrix.transpose_apply]
    unfold restr
    rw [signed_symm]
    simp only [and_comm]
  have hp := hs.pow j
  rw [two_mul, pow_add]
  unfold Matrix.trace
  refine sum_nonneg fun x _ => ?_
  rw [Matrix.diag_apply, Matrix.mul_apply]
  refine sum_nonneg fun y _ => ?_
  rw [← hp.apply x y]
  exact mul_self_nonneg _

/-- The bound for a set of maximum degree at most `n`, for every power `j`. -/
theorem trace_bound {S : Finset (Cube N)} {n j : ℕ} (hS : MaxDeg S n) (hj : 1 ≤ j) :
    (2 * (S.card : ℝ) - 2 ^ N) * (N : ℝ) ^ j ≤
      S.card * ((n : ℝ) ^ j * ((((2 * j - 1).doubleFactorial : ℝ) + 1) / 2)) := by
  rw [trace_identity S hj]
  have h1 := trace_pow_le hS hj
  have h2 := trace_pow_nonneg Sᶜ j
  linarith

/-- The same with the density `p` of the set. -/
theorem trace_bound_density {S : Finset (Cube N)} {n j : ℕ} (hS : MaxDeg S n) (hj : 1 ≤ j)
    (hN : 1 ≤ N) (hne : S.Nonempty) {p : ℝ} (hp : p = (S.card : ℝ) / 2 ^ N) :
    (2 * p - 1) / p ≤ (((2 * j - 1).doubleFactorial : ℝ) + 1) / 2 * ((n : ℝ) / N) ^ j := by
  have h := trace_bound hS hj
  have hc : (0 : ℝ) < S.card := by exact_mod_cast hne.card_pos
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have hp0 : 0 < p := by rw [hp]; positivity
  have e : (S.card : ℝ) = p * 2 ^ N := by rw [hp]; field_simp
  rw [e] at h
  have h2 : (0 : ℝ) < 2 ^ N := by positivity
  rw [div_le_iff₀ hp0, div_pow]
  have hNj : (0 : ℝ) < (N : ℝ) ^ j := by positivity
  rw [mul_div_assoc', div_mul_eq_mul_div, le_div_iff₀ hNj]
  refine le_of_mul_le_mul_left ?_ h2
  calc 2 ^ N * ((2 * p - 1) * (N : ℝ) ^ j) = (2 * (p * 2 ^ N) - 2 ^ N) * (N : ℝ) ^ j := by ring
    _ ≤ _ := h
    _ = _ := by ring

/-! ### The exponential form -/

lemma doubleFactorial_le (j : ℕ) (hj : 1 ≤ j) :
    ((2 * j - 1).doubleFactorial : ℝ) ≤ √2 * (2 * j / Real.exp 1) ^ j := by
  have hj0 : (0 : ℝ) < j := by exact_mod_cast hj
  have h := Stirling.stirlingSeq'_antitone (show j - 1 ≤ 2 * j - 1 by omega)
  simp only [Function.comp, Nat.succ_eq_add_one] at h
  rw [show 2 * j - 1 + 1 = 2 * j by omega, show j - 1 + 1 = j by omega] at h
  unfold Stirling.stirlingSeq at h
  rw [doubleFactorial_eq j hj]
  have he := Real.exp_pos 1
  have hf : (0 : ℝ) < j.factorial := by exact_mod_cast j.factorial_pos
  push_cast at h
  have hs : √(2 * (2 * (j : ℝ))) = √2 * √(2 * j) := Real.sqrt_mul (by norm_num) _
  have hs0 : 0 < √(2 * (j : ℝ)) := Real.sqrt_pos.2 (by positivity)
  have h20 : 0 < √(2 : ℝ) := Real.sqrt_pos.2 (by norm_num)
  rw [hs, div_le_div_iff₀ (by positivity) (by positivity)] at h
  have e1 : (2 * (j : ℝ) / Real.exp 1) ^ (2 * j) =
      (2 * j / Real.exp 1) ^ j * (2 ^ j * ((j : ℝ) / Real.exp 1) ^ j) := by
    rw [two_mul j, pow_add, ← mul_pow 2]; congr 2; ring
  rw [e1] at h
  rw [div_le_iff₀ (by positivity)]
  have hq : 0 < √(2 * (j : ℝ)) * ((j : ℝ) / Real.exp 1) ^ j := by positivity
  refine le_of_mul_le_mul_right ?_ hq
  calc _ ≤ _ := h
    _ = _ := by ring

/-- A set of more than half of the vertices, of excess `ε` and of maximum degree at most `n`, has
`n > N / (2 log (2 / ε))`. -/
theorem degree_gt {S : Finset (Cube N)} {n : ℕ} (hS : MaxDeg S n) (hn : 1 ≤ n) {ε : ℝ}
    (hε : ε = (S.card : ℝ) / 2 ^ N - 1 / 2) (hpos : 0 < ε) :
    (N : ℝ) / (2 * Real.log (2 / ε)) < n := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  set z : ℝ := N / (2 * n) with hz
  have hz0 : 0 ≤ z := by positivity
  have h2N : (0 : ℝ) < 2 ^ N := by positivity
  have hcard : (S.card : ℝ) ≤ 2 ^ N := by
    have := card_le_univ S
    simp only [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin] at this
    exact_mod_cast this
  have hp1 : (S.card : ℝ) / 2 ^ N ≤ 1 := (div_le_one h2N).2 hcard
  have he1 : Real.exp 1 < 2.7182818286 := Real.exp_one_lt_d9
  have key : ε < 2 * Real.exp (-z) := by
    rcases Nat.eq_zero_or_pos ⌊z⌋₊ with h0 | h0
    · have hz1 : z < 1 := Nat.floor_eq_zero.1 h0
      have h1 : Real.exp (-1) < Real.exp (-z) := Real.exp_lt_exp.2 (by linarith)
      have h2 : (1 : ℝ) / 4 ≤ Real.exp (-1) := by
        rw [Real.exp_neg, ← one_div]
        exact one_div_le_one_div_of_le (Real.exp_pos 1) (by linarith)
      linarith
    · set j := ⌊z⌋₊ with hj
      have hj1 : 1 ≤ j := h0
      have hjz : (j : ℝ) ≤ z := Nat.floor_le hz0
      have hzj : z < j + 1 := Nat.lt_floor_add_one z
      have hj0 : (0 : ℝ) < j := by exact_mod_cast h0
      have hN0 : (0 : ℝ) < N := by
        rcases Nat.eq_zero_or_pos N with h | h
        · exfalso; rw [hz, h] at hjz; simp at hjz; linarith
        · exact_mod_cast h
      have h := trace_bound hS hj1
      have hd := doubleFactorial_le j hj1
      have hd1 : (1 : ℝ) ≤ ((2 * j - 1).doubleFactorial : ℝ) := by
        exact_mod_cast Nat.doubleFactorial_pos _
      have hNj : (0 : ℝ) < (N : ℝ) ^ j := by positivity
      have e : 2 * (S.card : ℝ) - 2 ^ N = 2 * ε * 2 ^ N := by rw [hε]; field_simp
      have h3 : 2 * ε * (N : ℝ) ^ j ≤ (n : ℝ) ^ j * (√2 * (2 * j / Real.exp 1) ^ j) := by
        refine le_of_mul_le_mul_left ?_ h2N
        calc 2 ^ N * (2 * ε * (N : ℝ) ^ j) = (2 * (S.card : ℝ) - 2 ^ N) * (N : ℝ) ^ j := by
              rw [e]; ring
          _ ≤ _ := h
          _ ≤ 2 ^ N * ((n : ℝ) ^ j * (√2 * (2 * j / Real.exp 1) ^ j)) := by
              refine mul_le_mul hcard ?_ (by positivity) h2N.le
              refine mul_le_mul_of_nonneg_left ?_ (by positivity)
              linarith
      have h4 : (n : ℝ) ^ j * (2 * j / Real.exp 1) ^ j ≤ (N : ℝ) ^ j * Real.exp (-j) := by
        have : Real.exp (-(j : ℝ)) = (1 / Real.exp 1) ^ j := by
          rw [one_div, ← Real.exp_neg, ← Real.exp_nat_mul]; congr 1; ring
        rw [this, ← mul_pow, ← mul_pow]
        refine pow_le_pow_left₀ (by positivity) ?_ _
        have : 2 * (n : ℝ) * j ≤ N := by
          have := mul_le_mul_of_nonneg_left hjz (by positivity : (0 : ℝ) ≤ 2 * n)
          rw [hz] at this
          calc 2 * (n : ℝ) * j ≤ _ := this
            _ = N := by field_simp
        calc (n : ℝ) * (2 * j / Real.exp 1) = (2 * n * j) * (1 / Real.exp 1) := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_right this (by positivity)
      have h5 : 2 * ε ≤ √2 * Real.exp (-j) := by
        refine le_of_mul_le_mul_left ?_ hNj
        have := mul_le_mul_of_nonneg_left h4 (Real.sqrt_nonneg 2)
        linarith
      have h6 : Real.exp (-(j : ℝ)) < Real.exp 1 * Real.exp (-z) := by
        rw [← Real.exp_add]; exact Real.exp_lt_exp.2 (by linarith)
      have h7 : √2 * Real.exp 1 ≤ 4 := by
        have : √2 ≤ 1.4143 := Real.sqrt_le_iff.2 ⟨by norm_num, by norm_num⟩
        have := mul_le_mul this he1.le (Real.exp_pos 1).le (by norm_num)
        linarith
      have h8 : √2 * Real.exp (-j) < √2 * (Real.exp 1 * Real.exp (-z)) :=
        mul_lt_mul_of_pos_left h6 (Real.sqrt_pos.2 (by norm_num))
      have h9 := mul_le_mul_of_nonneg_right h7 (Real.exp_pos (-z)).le
      linarith
  have hlog : z < Real.log (2 / ε) := by
    rw [Real.lt_log_iff_exp_lt (by positivity), lt_div_iff₀ hpos]
    have := mul_lt_mul_of_pos_left key (Real.exp_pos z)
    have e : Real.exp z * (2 * Real.exp (-z)) = 2 := by
      rw [Real.exp_neg]; field_simp
    linarith
  have hl0 : 0 < Real.log (2 / ε) := lt_of_le_of_lt hz0 hlog
  rw [div_lt_iff₀ (by positivity)]
  have := mul_lt_mul_of_pos_left hlog (by positivity : (0 : ℝ) < 2 * n)
  have e : 2 * (n : ℝ) * z = N := by rw [hz]; field_simp
  linarith

end Hypercube

#print axioms Hypercube.signed_sq
#print axioms Hypercube.trace_identity
#print axioms Hypercube.trace_pow_le
#print axioms Hypercube.trace_bound
#print axioms Hypercube.trace_bound_density
#print axioms Hypercube.degree_gt
