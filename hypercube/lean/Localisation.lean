import Mathlib

/-!
Eigenvectors of Huang's signed adjacency matrix that are supported on a vertex set of low maximum
degree are small at every point of the set, and the bound on the excess of the set that follows.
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

lemma flipAt_ne_self (x : ι → Bool) (i : ι) : flipAt x i ≠ x := fun h => by
  have := congrFun h i
  rw [flipAt_same] at this
  cases hx : x i <;> simp [hx] at this

/-- Summing over the points or over their neighbours in direction `i` is the same. -/
lemma sum_flipAt [Fintype ι] (i : ι) (f : (ι → Bool) → ℝ) :
    ∑ z, f (flipAt z i) = ∑ z, f z :=
  Function.Bijective.sum_comp (e := fun x => flipAt x i)
    (Function.Involutive.bijective fun x => flipAt_flipAt x i) f

end basic

variable {N : ℕ}

lemma sgn_flipAt_of_not_lt (x : Cube N) {i j : Fin N} (h : ¬ j < i) :
    sgn i (flipAt x j) = sgn i x := by
  unfold sgn
  refine prod_congr rfl fun k hk => ?_
  have : k ≠ j := by rintro rfl; exact h (by simpa using hk)
  rw [flipAt_ne _ this]

lemma sgn_self (x : Cube N) (i : Fin N) : sgn i (flipAt x i) = sgn i x :=
  sgn_flipAt_of_not_lt x (lt_irrefl i)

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

lemma abs_sgn (i : Fin N) (x : Cube N) : |sgn i x| = 1 := by
  have h := sgn_mul_self i x
  rw [← abs_mul_abs_self] at h
  nlinarith [abs_nonneg (sgn i x)]

/-- The action of the signed matrix, written with the directions. -/
lemma signed_mulVec (Y : Finset (Fin N)) (g : Cube N → ℝ) (x : Cube N) :
    (signed Y).mulVec g x = ∑ i ∈ Y, sgn i x * g (flipAt x i) := by
  unfold signed
  rw [Matrix.mulVec, dotProduct]
  simp_rw [Matrix.sum_apply, sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_eq_single (flipAt x i)]
  · simp [dirMat]
  · intro y _ hy; simp [dirMat, hy]
  · simp

lemma signed_symm (Y : Finset (Fin N)) (f g : Cube N → ℝ) :
    ∑ z, f z * (signed Y).mulVec g z = ∑ z, (signed Y).mulVec f z * g z := by
  simp_rw [signed_mulVec, mul_sum, sum_mul]
  rw [sum_comm]
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [← sum_flipAt i]
  refine sum_congr rfl fun z _ => ?_
  rw [flipAt_flipAt, sgn_self]; ring

/-- The square of the signed matrix of the directions in `Y` is `|Y|` times the identity. -/
lemma signed_signed (Y : Finset (Fin N)) (g : Cube N → ℝ) (x : Cube N) :
    (signed Y).mulVec ((signed Y).mulVec g) x = Y.card * g x := by
  rw [signed_mulVec]
  simp_rw [signed_mulVec, mul_sum]
  have h1 : ∀ i ∈ Y, ∑ j ∈ Y, sgn i x * (sgn j (flipAt x i) * g (flipAt (flipAt x i) j)) =
      g x + ∑ j ∈ Y, (if i < j then -(sgn i x * sgn j x * g (flipAt (flipAt x i) j)) else
        if j < i then sgn i x * sgn j x * g (flipAt (flipAt x i) j) else 0) := by
    intro i hi
    rw [← sum_erase_add _ _ hi, ← sum_erase_add Y _ hi, sgn_self, flipAt_flipAt]
    have : sgn i x * (sgn i x * g x) = g x := by rw [← mul_assoc, sgn_mul_self, one_mul]
    rw [this, if_neg (lt_irrefl i), if_neg (lt_irrefl i), add_zero, add_comm]
    congr 1
    refine sum_congr rfl fun j hj => ?_
    rcases lt_or_gt_of_ne (ne_of_mem_erase hj) with h | h
    · rw [if_neg (not_lt.2 h.le), if_pos h, sgn_flipAt_of_not_lt _ (not_lt.2 h.le)]; ring
    · rw [if_pos h, sgn_flipAt_of_lt _ h]; ring
  rw [sum_congr rfl h1, sum_add_distrib, sum_const, nsmul_eq_mul]
  set F : Fin N → Fin N → ℝ := fun i j =>
    if i < j then -(sgn i x * sgn j x * g (flipAt (flipAt x i) j)) else
        if j < i then sgn i x * sgn j x * g (flipAt (flipAt x i) j) else 0 with hF
  have hanti : ∀ i j, F i j = - F j i := by
    intro i j
    simp only [hF]
    rcases lt_trichotomy i j with h | h | h
    · rw [if_pos h, if_neg (not_lt.2 h.le), if_pos h, flipAt_comm]; ring
    · subst h; simp
    · rw [if_neg (not_lt.2 h.le), if_pos h, if_pos h, flipAt_comm]; ring
  have h0 : ∑ i ∈ Y, ∑ j ∈ Y, F i j = 0 := by
    have : ∑ i ∈ Y, ∑ j ∈ Y, F i j = - ∑ i ∈ Y, ∑ j ∈ Y, F i j := by
      conv_lhs => rw [sum_comm]
      rw [← sum_neg_distrib]
      refine sum_congr rfl fun i _ => ?_
      rw [← sum_neg_distrib]
      exact sum_congr rfl fun j _ => hanti j i
    linarith
  rw [h0, add_zero]

/-! ### The Euclidean norm -/

/-- The Euclidean norm of a function on the cube. -/
noncomputable def nrm (g : Cube N → ℝ) : ℝ := √(∑ z, g z ^ 2)

lemma nrm_eq (g : Cube N → ℝ) : nrm g = ‖WithLp.toLp 2 g‖ := by
  rw [EuclideanSpace.norm_eq]; simp [nrm]

lemma nrm_nonneg (g : Cube N → ℝ) : 0 ≤ nrm g := Real.sqrt_nonneg _

lemma nrm_sq (g : Cube N → ℝ) : nrm g ^ 2 = ∑ z, g z ^ 2 :=
  Real.sq_sqrt (sum_nonneg fun _ _ => sq_nonneg _)

lemma nrm_add_le (f g : Cube N → ℝ) : nrm (f + g) ≤ nrm f + nrm g := by
  rw [nrm_eq, nrm_eq, nrm_eq, WithLp.toLp_add]; exact norm_add_le _ _

lemma nrm_smul (c : ℝ) (g : Cube N → ℝ) : nrm (c • g) = |c| * nrm g := by
  rw [nrm_eq, nrm_eq, WithLp.toLp_smul, norm_smul, Real.norm_eq_abs]

lemma nrm_eq_zero {g : Cube N → ℝ} (h : nrm g = 0) : g = 0 := by
  have h2 := nrm_sq g
  rw [h] at h2
  have h3 := (sum_eq_zero_iff_of_nonneg fun z _ => sq_nonneg (g z)).1 (by rw [← h2]; norm_num)
  funext z
  simpa using h3 z (mem_univ z)

lemma nrm_le_of_sq {f g : Cube N → ℝ} {c : ℝ} (hc : 0 ≤ c)
    (h : ∑ z, f z ^ 2 ≤ c ^ 2 * ∑ z, g z ^ 2) : nrm f ≤ c * nrm g := by
  refine Real.sqrt_le_iff.2 ⟨mul_nonneg hc (nrm_nonneg _), ?_⟩
  rw [mul_pow, nrm_sq]; exact h

lemma abs_le_nrm (g : Cube N → ℝ) (z : Cube N) : |g z| ≤ nrm g := by
  refine Real.le_sqrt_of_sq_le ?_
  rw [sq_abs]
  exact single_le_sum (f := fun z => g z ^ 2) (fun _ _ => sq_nonneg _) (mem_univ z)

lemma nrm_signed (Y : Finset (Fin N)) (g : Cube N → ℝ) :
    nrm ((signed Y).mulVec g) = √Y.card * nrm g := by
  unfold nrm
  rw [← Real.sqrt_mul (Nat.cast_nonneg _)]
  congr 1
  have := signed_symm Y ((signed Y).mulVec g) g
  simp_rw [signed_signed] at this
  simp_rw [pow_two]
  rw [this, mul_sum]
  exact sum_congr rfl fun z _ => by ring

/-- If every row of a matrix supported on edges has at most `a` entries, every column at most `b`,
and the entries are signs, then the square of its norm is at most `a b`. -/
lemma schur (p : Cube N → Fin N → Prop) [∀ z i, Decidable (p z i)] {a b : ℕ}
    (ha : ∀ z, (univ.filter fun i => p z i).card ≤ a)
    (hb : ∀ y, (univ.filter fun i => p (flipAt y i) i).card ≤ b) (g : Cube N → ℝ) :
    ∑ z, (∑ i, if p z i then sgn i z * g (flipAt z i) else 0) ^ 2 ≤
      (a * b : ℝ) * ∑ z, g z ^ 2 := by
  have h1 : ∀ z, (∑ i, if p z i then sgn i z * g (flipAt z i) else 0) ^ 2 ≤
      a * ∑ i, if p z i then g (flipAt z i) ^ 2 else 0 := by
    intro z
    rw [← sum_filter, ← sum_filter]
    have h := sq_sum_le_card_mul_sum_sq (s := univ.filter fun i => p z i)
      (f := fun i => sgn i z * g (flipAt z i))
    have e : ∑ i ∈ univ.filter (fun i => p z i), (sgn i z * g (flipAt z i)) ^ 2 =
        ∑ i ∈ univ.filter (fun i => p z i), g (flipAt z i) ^ 2 :=
      sum_congr rfl fun i _ => by rw [mul_pow, pow_two (sgn i z), sgn_mul_self, one_mul]
    rw [e] at h
    refine h.trans (mul_le_mul_of_nonneg_right ?_ (sum_nonneg fun _ _ => sq_nonneg _))
    exact_mod_cast ha z
  refine (sum_le_sum fun z _ => h1 z).trans ?_
  rw [← mul_sum, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
  rw [sum_comm]
  have h2 : ∀ i, ∑ z, (if p z i then g (flipAt z i) ^ 2 else 0) =
      ∑ y, (if p (flipAt y i) i then g y ^ 2 else 0) := by
    intro i
    rw [← sum_flipAt i]
    exact sum_congr rfl fun y _ => by rw [flipAt_flipAt]
  simp_rw [h2]
  rw [sum_comm, mul_sum]
  refine sum_le_sum fun y _ => ?_
  rw [← sum_filter, sum_const, nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hb y) (sq_nonneg _)

/-! ### Levels -/

/-- The number of the directions in `Y` in which `z` and `x` differ. -/
def dif (x : Cube N) (Y : Finset (Fin N)) (z : Cube N) : ℕ := (Y.filter fun i => z i ≠ x i).card

lemma dif_flip_of_notMem (x : Cube N) {Y : Finset (Fin N)} {i : Fin N} (hi : i ∉ Y) (z : Cube N) :
    dif x Y (flipAt z i) = dif x Y z := by
  unfold dif
  congr 1
  refine filter_congr fun k hk => ?_
  rw [flipAt_ne _ (by rintro rfl; exact hi hk)]

lemma dif_flip_up (x : Cube N) {Y : Finset (Fin N)} {i : Fin N} (hi : i ∈ Y) {z : Cube N}
    (h : z i = x i) : dif x Y (flipAt z i) = dif x Y z + 1 := by
  unfold dif
  have : (Y.filter fun k => flipAt z i k ≠ x k) = insert i (Y.filter fun k => z k ≠ x k) := by
    ext k
    simp only [mem_filter, mem_insert]
    by_cases hk : k = i
    · subst hk; rw [flipAt_same, h]; cases x k <;> simp [hi]
    · rw [flipAt_ne _ hk]; simp [hk]
  rw [this, card_insert_of_notMem (by simp [h])]

lemma dif_flip_down (x : Cube N) {Y : Finset (Fin N)} {i : Fin N} (hi : i ∈ Y) {z : Cube N}
    (h : z i ≠ x i) : dif x Y (flipAt z i) + 1 = dif x Y z := by
  have h' : flipAt z i i = x i := by
    rw [flipAt_same]; cases hz : z i <;> cases hx : x i <;> simp_all
  have := dif_flip_up x hi h'
  rw [flipAt_flipAt] at this
  exact this.symm

lemma dif_self (x : Cube N) (Y : Finset (Fin N)) : dif x Y x = 0 := by simp [dif]

/-! ### The elementary recursion -/

/-- A sequence with the recursion of the sums over the levels decays geometrically. -/
lemma level_recursion {a : ℕ → ℝ} {J : ℕ} {n L θ : ℝ} (hJ : 1 ≤ J) (hn : 0 < n) (hL : 0 < L)
    (hθ0 : 0 < θ) (hθ1 : θ < 1) (hyp : J * n ≤ θ ^ 2 / 4 * L ^ 2)
    (ha : ∀ k, 0 ≤ a k) (hz : ∀ k, J ≤ k → a k = 0) (h0 : L * a 0 ≤ 1 + a 1)
    (hs : ∀ k, k + 1 < J → L * a (k + 1) ≤ n * a k + (k + 2) * a (k + 2)) :
    n * a (J - 1) ≤ (n / (L * √(1 - θ ^ 2))) ^ J := by
  have hθ2 : 0 < 1 - θ ^ 2 := by nlinarith
  set σ := √(1 - θ ^ 2) with hσ
  have hσ0 : 0 < σ := Real.sqrt_pos.2 hθ2
  have hσ2 : σ ^ 2 = 1 - θ ^ 2 := Real.sq_sqrt hθ2.le
  have hσ1 : σ < 1 := by nlinarith [sq_nonneg θ, sq_pos_of_pos hθ0]
  set β := 2 * n / ((1 + σ) * L) with hβ
  have hβ0 : 0 < β := by positivity
  have hβe : β * ((1 + σ) * L) = 2 * n := by rw [hβ]; field_simp
  have hJβ : J * β ≤ L * (1 - σ) / 2 := by
    have h1 : (1 + σ) * L * (J * β) ≤ (1 + σ) * L * (L * (1 - σ) / 2) := by
      calc (1 + σ) * L * (J * β) = 2 * (J * n) := by linear_combination (J : ℝ) * hβe
        _ ≤ 2 * (θ ^ 2 / 4 * L ^ 2) := by linarith
        _ = (1 + σ) * L * (L * (1 - σ) / 2) := by linear_combination (L ^ 2 / 2) * hσ2
    exact le_of_mul_le_mul_left h1 (by positivity)
  have hJ1 : (1 : ℝ) ≤ J := by exact_mod_cast hJ
  have hdec : ∀ d k, k + d = J → a (k + 1) ≤ β * a k := by
    intro d
    induction d with
    | zero =>
      intro k hk
      rw [hz (k + 1) (by omega)]; exact mul_nonneg hβ0.le (ha k)
    | succ d ih =>
      intro k hk
      rcases Nat.lt_or_ge (k + 1) J with h | h
      · have h1 := ih (k + 1) (by omega)
        have h2 := hs k h
        have hkJ : (k : ℝ) + 2 ≤ J := by exact_mod_cast (by omega : k + 2 ≤ J)
        have h3 : ((k : ℝ) + 2) * a (k + 2) ≤ L * (1 - σ) / 2 * a (k + 1) := by
          calc ((k : ℝ) + 2) * a (k + 2) ≤ J * a (k + 2) :=
                mul_le_mul_of_nonneg_right hkJ (ha _)
            _ ≤ J * (β * a (k + 1)) := mul_le_mul_of_nonneg_left h1 (by linarith)
            _ = J * β * a (k + 1) := by ring
            _ ≤ _ := mul_le_mul_of_nonneg_right hJβ (ha _)
        have h4 : (1 + σ) * L * a (k + 1) ≤ (1 + σ) * L * (β * a k) := by
          have : (1 + σ) * L * (β * a k) = 2 * n * a k := by linear_combination a k * hβe
          rw [this]; linarith
        exact le_of_mul_le_mul_left h4 (by positivity)
      · rw [hz (k + 1) h]; exact mul_nonneg hβ0.le (ha k)
  have hgeo : ∀ k, k < J → a k ≤ β ^ k * a 0 := by
    intro k
    induction k with
    | zero => intro _; simp
    | succ k ih =>
      intro hk
      calc a (k + 1) ≤ β * a k := hdec (J - k) k (by omega)
        _ ≤ β * (β ^ k * a 0) := mul_le_mul_of_nonneg_left (ih (by omega)) hβ0.le
        _ = _ := by rw [pow_succ]; ring
  have ha0 : n * a 0 ≤ β := by
    have h1 := hdec J 0 (by omega)
    have h2 : β ≤ L * (1 - σ) / 2 := le_trans (by nlinarith) hJβ
    have h3 := mul_le_mul_of_nonneg_right h2 (ha 0)
    have h4 : (1 + σ) * L * (n * a 0) ≤ (1 + σ) * L * β := by
      have : (1 + σ) * L * β = 2 * n := by linear_combination hβe
      rw [this]
      have : (1 + σ) * L * a 0 ≤ 2 := by simp only [zero_add] at h1; linarith
      nlinarith
    exact le_of_mul_le_mul_left h4 (by positivity)
  have hβσ : β ≤ n / (L * σ) := by
    rw [hβ, div_le_div_iff₀ (by positivity) (by positivity)]
    have : 0 < n * L := by positivity
    nlinarith
  calc n * a (J - 1) ≤ n * (β ^ (J - 1) * a 0) :=
        mul_le_mul_of_nonneg_left (hgeo _ (by omega)) hn.le
    _ = β ^ (J - 1) * (n * a 0) := by ring
    _ ≤ β ^ (J - 1) * β := mul_le_mul_of_nonneg_left ha0 (by positivity)
    _ = β ^ J := by rw [← pow_succ]; congr 1; omega
    _ ≤ _ := pow_le_pow_left₀ hβ0.le hβσ _

/-! ### Blocks of the signed matrix -/

/-- The part of the signed matrix on the edges inside `W` in directions of `Y`, as a linear map. -/
def comp (W : Finset (Cube N)) (Y : Finset (Fin N)) : (Cube N → ℝ) →ₗ[ℝ] (Cube N → ℝ) where
  toFun g := fun z => if z ∈ W then
    ∑ i ∈ Y, (if flipAt z i ∈ W then sgn i z * g (flipAt z i) else 0) else 0
  map_add' f g := by
    funext z
    simp only [Pi.add_apply]
    split_ifs
    · rw [← sum_add_distrib]
      refine sum_congr rfl fun i _ => ?_
      split_ifs <;> ring
    · ring
  map_smul' c g := by
    funext z
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    split_ifs
    · rw [mul_sum]
      refine sum_congr rfl fun i _ => ?_
      split_ifs <;> ring
    · ring

lemma comp_apply (W : Finset (Cube N)) (Y : Finset (Fin N)) (g : Cube N → ℝ) (z : Cube N) :
    comp W Y g z = if z ∈ W then
      ∑ i ∈ Y, (if flipAt z i ∈ W then sgn i z * g (flipAt z i) else 0) else 0 := rfl

/-- The signs give the bound by the root of the number of directions. -/
lemma nrm_comp_signed (W : Finset (Cube N)) (Y : Finset (Fin N)) (g : Cube N → ℝ) :
    nrm (comp W Y g) ≤ √Y.card * nrm g := by
  have hcut : ∀ f : Cube N → ℝ, nrm (fun z => if z ∈ W then f z else 0) ≤ nrm f := by
    intro f
    refine Real.sqrt_le_sqrt (sum_le_sum fun z _ => ?_)
    dsimp only
    split_ifs
    · exact le_rfl
    · nlinarith [sq_nonneg (f z)]
  have e : comp W Y g = fun z => if z ∈ W then
      (signed Y).mulVec (fun z => if z ∈ W then g z else 0) z else 0 := by
    funext z
    rw [comp_apply, signed_mulVec]
    split_ifs
    · refine sum_congr rfl fun i _ => ?_
      split_ifs <;> simp
    · rfl
  rw [e]
  refine (hcut _).trans ?_
  rw [nrm_signed]
  exact mul_le_mul_of_nonneg_left (hcut g) (Real.sqrt_nonneg _)

/-- The points of `S` at distance less than `J` from `x`. -/
def ball (S : Finset (Cube N)) (x : Cube N) (J : ℕ) : Finset (Cube N) :=
  S.filter fun z => dif x univ z < J

lemma mem_ball {S : Finset (Cube N)} {x z : Cube N} {J : ℕ} :
    z ∈ ball S x J ↔ z ∈ S ∧ dif x univ z < J := by simp [ball]

/-- The bound by counting the entries of the rows and columns of the two halves. -/
lemma nrm_comp_count {S : Finset (Cube N)} {n : ℕ} (hS : MaxDeg S n) (x : Cube N) (J : ℕ)
    (Y : Finset (Fin N)) (g : Cube N → ℝ) :
    nrm (comp (ball S x J) Y g) ≤ 2 * √(J * n) * nrm g := by
  classical
  set W := ball S x J with hW
  have hc0 : 0 ≤ √((J : ℝ) * n) := Real.sqrt_nonneg _
  have hc2 : √((J : ℝ) * n) ^ 2 = J * n := Real.sq_sqrt (by positivity)
  have hdeg : ∀ z ∈ W, (univ.filter fun i => flipAt z i ∈ S).card ≤ n :=
    fun z hz => hS z (mem_ball.1 hz).1
  have hlev : ∀ z ∈ W, (univ.filter fun i => z i ≠ x i).card ≤ J :=
    fun z hz => (mem_ball.1 hz).2.le
  have hfl : ∀ (y : Cube N) (i : Fin N), flipAt y i i = x i ↔ y i ≠ x i := by
    intro y i
    rw [flipAt_same]; cases y i <;> cases x i <;> simp
  set pU : Cube N → Fin N → Prop := fun z i => z ∈ W ∧ i ∈ Y ∧ flipAt z i ∈ W ∧ z i = x i with hpU
  set pD : Cube N → Fin N → Prop := fun z i => z ∈ W ∧ i ∈ Y ∧ flipAt z i ∈ W ∧ z i ≠ x i with hpD
  have hU := schur pU (a := n) (b := J) (by
      intro z
      by_cases hz : z ∈ W
      · refine le_trans (card_le_card fun i hi => ?_) (hdeg z hz)
        simp only [hpU, mem_filter, mem_univ, true_and] at hi ⊢
        exact (mem_ball.1 hi.2.2.1).1
      · simp [hpU, hz]) (by
      intro y
      by_cases hy : y ∈ W
      · refine le_trans (card_le_card fun i hi => ?_) (hlev y hy)
        simp only [hpU, mem_filter, mem_univ, true_and] at hi ⊢
        exact (hfl y i).1 hi.2.2.2
      · simp [hpU, hy]) g
  have hD := schur pD (a := J) (b := n) (by
      intro z
      by_cases hz : z ∈ W
      · refine le_trans (card_le_card fun i hi => ?_) (hlev z hz)
        simp only [hpD, mem_filter, mem_univ, true_and] at hi ⊢
        exact hi.2.2.2
      · simp [hpD, hz]) (by
      intro y
      by_cases hy : y ∈ W
      · refine le_trans (card_le_card fun i hi => ?_) (hdeg y hy)
        simp only [hpD, mem_filter, mem_univ, true_and] at hi ⊢
        exact (mem_ball.1 hi.1).1
      · simp [hpD, hy]) g
  have e : comp W Y g =
      (fun z => ∑ i, if pU z i then sgn i z * g (flipAt z i) else 0) +
      (fun z => ∑ i, if pD z i then sgn i z * g (flipAt z i) else 0) := by
    funext z
    rw [Pi.add_apply, comp_apply, ← sum_add_distrib]
    by_cases hz : z ∈ W
    · rw [if_pos hz, ← sum_filter_add_sum_filter_not univ (fun i => i ∈ Y)]
      have h0 : ∑ i ∈ univ.filter (fun i => i ∉ Y),
          ((if pU z i then sgn i z * g (flipAt z i) else 0) +
          (if pD z i then sgn i z * g (flipAt z i) else 0)) = 0 := by
        refine sum_eq_zero fun i hi => ?_
        have hi' : i ∉ Y := (mem_filter.1 hi).2
        simp [hpU, hpD, hi']
      rw [h0, add_zero]
      have hY : univ.filter (fun i => i ∈ Y) = Y := by ext i; simp
      rw [hY]
      refine sum_congr rfl fun i hi => ?_
      by_cases hf : flipAt z i ∈ W <;> by_cases hx : z i = x i <;> simp [hpU, hpD, hz, hi, hf, hx]
    · simp [hpU, hpD, hz]
  rw [e]
  refine (nrm_add_le _ _).trans ?_
  have h1 := nrm_le_of_sq (f := fun z => ∑ i, if pU z i then sgn i z * g (flipAt z i) else 0)
    (g := g) hc0 (by rw [hc2, mul_comm (J : ℝ)]; exact hU)
  have h2 := nrm_le_of_sq (f := fun z => ∑ i, if pD z i then sgn i z * g (flipAt z i) else 0)
    (g := g) hc0 (by rw [hc2]; exact hD)
  linarith

/-! ### Resolvents -/

lemma solution_bound (H : (Cube N → ℝ) →ₗ[ℝ] (Cube N → ℝ)) {L c : ℝ} (hL : 0 < L)
    (hc : ∀ g, nrm (H g) ≤ c * nrm g) {g w : Cube N → ℝ} (h : L • g - H g = w) :
    (L - c) * nrm g ≤ nrm w := by
  have e : L • g = w + H g := by rw [← h]; abel
  have h1 : L * nrm g ≤ nrm w + c * nrm g := by
    calc L * nrm g = nrm (L • g) := by rw [nrm_smul, abs_of_pos hL]
      _ = nrm (w + H g) := by rw [e]
      _ ≤ nrm w + nrm (H g) := nrm_add_le _ _
      _ ≤ _ := by linarith [hc g]
  linarith

lemma nrm_zero : nrm (0 : Cube N → ℝ) = 0 := by simp [nrm]

lemma solution_unique (H : (Cube N → ℝ) →ₗ[ℝ] (Cube N → ℝ)) {L c : ℝ} (hL : 0 < L) (hcL : c < L)
    (hc : ∀ g, nrm (H g) ≤ c * nrm g) {g : Cube N → ℝ} (h : L • g - H g = 0) : g = 0 := by
  have h1 := solution_bound H hL hc h
  rw [nrm_zero] at h1
  refine nrm_eq_zero (le_antisymm ?_ (nrm_nonneg _))
  by_contra hcon
  push Not at hcon
  have := mul_pos (sub_pos.2 hcL) hcon
  linarith

lemma exists_solution (H : (Cube N → ℝ) →ₗ[ℝ] (Cube N → ℝ)) {L c : ℝ} (hL : 0 < L) (hcL : c < L)
    (hc : ∀ g, nrm (H g) ≤ c * nrm g) (w : Cube N → ℝ) : ∃ g, L • g - H g = w := by
  have hinj : Function.Injective
      (L • (LinearMap.id : (Cube N → ℝ) →ₗ[ℝ] (Cube N → ℝ)) - H) := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro g hg
    exact solution_unique H hL hcL hc (by simpa using hg)
  obtain ⟨g, hg⟩ := LinearMap.injective_iff_surjective.1 hinj w
  exact ⟨g, by simpa using hg⟩

/-! ### The sum over the sphere -/

/-- The sum of the absolute values of `q` over the points at distance `k` from `x`. -/
def levSum (x : Cube N) (q : Cube N → ℝ) (k : ℕ) : ℝ :=
  ∑ y ∈ univ.filter (fun y => dif x univ y = k), |q y|

lemma levSum_nonneg (x : Cube N) (q : Cube N → ℝ) (k : ℕ) : 0 ≤ levSum x q k :=
  sum_nonneg fun _ _ => abs_nonneg _

lemma level_flow {S : Finset (Cube N)} {n : ℕ} (hS : MaxDeg S n) (x : Cube N) {q : Cube N → ℝ}
    (hq : ∀ z, z ∉ S → q z = 0) (l : ℕ) :
    ∑ z ∈ S.filter (fun z => dif x univ z = l), |(signed univ).mulVec q z| ≤
      n * ∑ y ∈ univ.filter (fun y => dif x univ y + 1 = l), |q y| +
        (l + 1) * levSum x q (l + 1) := by
  classical
  have h1 : ∀ z, |(signed univ).mulVec q z| ≤ ∑ i, |q (flipAt z i)| := by
    intro z
    rw [signed_mulVec]
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ => ?_)
    rw [abs_mul, abs_sgn, one_mul]
  have h2 : ∑ z ∈ S.filter (fun z => dif x univ z = l), |(signed univ).mulVec q z| ≤
      ∑ y, ((univ.filter fun i => flipAt y i ∈ S ∧ dif x univ (flipAt y i) = l).card : ℝ) *
        |q y| := by
    calc _ ≤ ∑ z ∈ S.filter (fun z => dif x univ z = l), ∑ i, |q (flipAt z i)| :=
          sum_le_sum fun z _ => h1 z
      _ = ∑ z, ∑ i, (if z ∈ S ∧ dif x univ z = l then |q (flipAt z i)| else 0) := by
          have : S.filter (fun z => dif x univ z = l) =
              univ.filter (fun z => z ∈ S ∧ dif x univ z = l) := by ext z; simp
          rw [this, sum_filter]
          refine sum_congr rfl fun z _ => ?_
          split_ifs <;> simp
      _ = ∑ i, ∑ y, (if flipAt y i ∈ S ∧ dif x univ (flipAt y i) = l then |q y| else 0) := by
          rw [sum_comm]
          refine sum_congr rfl fun i _ => ?_
          rw [← sum_flipAt i]
          exact sum_congr rfl fun y _ => by rw [flipAt_flipAt]
      _ = _ := by
          rw [sum_comm]
          refine sum_congr rfl fun y _ => ?_
          rw [← sum_filter, sum_const, nsmul_eq_mul]
  refine h2.trans ?_
  unfold levSum
  rw [mul_sum, mul_sum, sum_filter, sum_filter, ← sum_add_distrib]
  refine sum_le_sum fun y _ => ?_
  by_cases hy : y ∈ S
  · have habs := abs_nonneg (q y)
    have hstep : ∀ i, dif x univ (flipAt y i) = l →
        (y i = x i ∧ dif x univ y + 1 = l) ∨ (y i ≠ x i ∧ dif x univ y = l + 1) := by
      intro i hi
      by_cases h : y i = x i
      · left; have := dif_flip_up x (mem_univ i) h; exact ⟨h, by omega⟩
      · right; have := dif_flip_down x (mem_univ i) h; exact ⟨h, by omega⟩
    by_cases ha : dif x univ y + 1 = l
    · rw [if_pos ha, if_neg (by omega), add_zero]
      refine mul_le_mul_of_nonneg_right ?_ habs
      have : (univ.filter fun i => flipAt y i ∈ S ∧ dif x univ (flipAt y i) = l).card ≤ n := by
        refine le_trans (card_le_card fun i hi => ?_) (hS y hy)
        simp only [mem_filter, mem_univ, true_and] at hi ⊢
        exact hi.1
      exact_mod_cast this
    · by_cases hb : dif x univ y = l + 1
      · rw [if_neg ha, if_pos hb, zero_add]
        refine mul_le_mul_of_nonneg_right ?_ habs
        have : (univ.filter fun i => flipAt y i ∈ S ∧ dif x univ (flipAt y i) = l).card ≤
            l + 1 := by
          rw [← hb]
          refine card_le_card fun i hi => ?_
          simp only [mem_filter, mem_univ, true_and] at hi ⊢
          rcases hstep i hi.2 with h | h
          · exact absurd h.2 ha
          · exact h.1
        exact_mod_cast this
      · rw [if_neg ha, if_neg hb]
        have : (univ.filter fun i => flipAt y i ∈ S ∧ dif x univ (flipAt y i) = l) = ∅ := by
          refine filter_eq_empty_iff.2 fun i _ hi => ?_
          rcases hstep i hi.2 with h | h
          · exact ha h.2
          · exact hb h.2
        rw [this]; simp
  · rw [hq y hy]; simp

/-- The bound on the sum of the coefficients. -/
lemma green_sum {S : Finset (Cube N)} {n : ℕ} (hS : MaxDeg S n) (hn : 1 ≤ n) (x : Cube N)
    {J : ℕ} (hJ : 1 ≤ J) {L θ : ℝ} (hL : 0 < L) (hθ0 : 0 < θ) (hθ1 : θ < 1)
    (hyp : J * n ≤ θ ^ 2 / 4 * L ^ 2) {q : Cube N → ℝ}
    (hq0 : ∀ z, z ∉ ball S x J → q z = 0)
    (hq : ∀ z ∈ ball S x J, L * q z = (signed univ).mulVec q z + if z = x then 1 else 0) :
    ∑ y ∈ S.filter (fun z => dif x univ z = J), |(signed univ).mulVec q y| ≤
      (n / (L * √(1 - θ ^ 2))) ^ J := by
  have hqS : ∀ z, z ∉ S → q z = 0 := fun z hz => hq0 z fun h => hz (mem_ball.1 h).1
  have hz : ∀ k, J ≤ k → levSum x q k = 0 := by
    intro k hk
    refine sum_eq_zero fun y hy => ?_
    have : dif x univ y = k := (mem_filter.1 hy).2
    rw [hq0 y fun h => by have := (mem_ball.1 h).2; omega, abs_zero]
  have hlev : ∀ l, l < J → L * levSum x q l ≤
      ∑ z ∈ S.filter (fun z => dif x univ z = l), |(signed univ).mulVec q z| +
        if l = 0 then 1 else 0 := by
    intro l hl
    have h1 : levSum x q l = ∑ z ∈ S.filter (fun z => dif x univ z = l), |q z| := by
      unfold levSum
      symm
      refine sum_subset (fun z hz => by simpa using (mem_filter.1 hz).2) fun z hz hz' => ?_
      have : z ∉ S := fun h => hz' (mem_filter.2 ⟨h, (mem_filter.1 hz).2⟩)
      rw [hqS z this, abs_zero]
    have h2 : ∑ z ∈ S.filter (fun z => dif x univ z = l), (if z = x then (1 : ℝ) else 0) ≤
        if l = 0 then 1 else 0 := by
      rw [sum_ite_eq']
      by_cases h : x ∈ S.filter (fun z => dif x univ z = l)
      · have h3 := (mem_filter.1 h).2
        rw [dif_self] at h3
        rw [if_pos h, if_pos h3.symm]
      · rw [if_neg h]; split_ifs <;> norm_num
    rw [h1, mul_sum]
    refine le_trans ?_ (add_le_add_right h2 _)
    rw [← sum_add_distrib]
    refine sum_le_sum fun z hz => ?_
    have hz' := mem_filter.1 hz
    have h3 := hq z (mem_ball.2 ⟨hz'.1, by rw [hz'.2]; exact hl⟩)
    calc L * |q z| = |L * q z| := by rw [abs_mul, abs_of_pos hL]
      _ ≤ |(signed univ).mulVec q z| + |if z = x then (1 : ℝ) else 0| := by
          rw [h3]; exact abs_add_le _ _
      _ = _ := by congr 1; split_ifs <;> simp
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hrec := level_recursion (a := levSum x q) hJ hn0 hL hθ0 hθ1 hyp (levSum_nonneg x q) hz
    (by
      have h1 := hlev 0 hJ
      have h2 := level_flow hS x hqS 0
      simp at h1 h2
      linarith)
    (by
      intro k hk
      have h1 := hlev (k + 1) hk
      have h2 := level_flow hS x hqS (k + 1)
      have h3 : ∑ y ∈ univ.filter (fun y => dif x univ y + 1 = k + 1), |q y| = levSum x q k := by
        unfold levSum; simp
      rw [h3] at h2
      rw [if_neg (Nat.succ_ne_zero k), add_zero] at h1
      push_cast at h2
      rw [show (k : ℝ) + 2 = k + 1 + 1 by ring]
      exact h1.trans h2)
  have h := level_flow hS x hqS J
  obtain ⟨k, rfl⟩ : ∃ k, J = k + 1 := ⟨J - 1, by omega⟩
  have h3 : ∑ y ∈ univ.filter (fun y => dif x univ y + 1 = k + 1), |q y| = levSum x q k := by
    unfold levSum; simp
  rw [h3, hz (k + 1 + 1) (by omega), mul_zero, add_zero] at h
  exact h.trans hrec

/-! ### The maximum over the sphere -/

/-- The bound on each single coefficient. This is where the signs are used. -/
lemma green_max {S : Finset (Cube N)} {n : ℕ} (hS : MaxDeg S n) {x : Cube N} (hx : x ∈ S)
    {J : ℕ} (hJ : 1 ≤ J) {L θ : ℝ} (hL : 0 < L) (hθ1 : θ < 1)
    (hyp1 : 2 * √(J * n) ≤ θ * L) (hyp2 : θ + √J / L < 1) {q : Cube N → ℝ}
    (hq0 : ∀ z, z ∉ ball S x J → q z = 0)
    (hq : ∀ z ∈ ball S x J, L * q z = (signed univ).mulVec q z + if z = x then 1 else 0)
    {y : Cube N} (hy : dif x univ y = J) :
    |(signed univ).mulVec q y| ≤
      1 / (1 - θ - √J / L) * (√J / (L * (1 - θ))) ^ J := by
  classical
  set W := ball S x J with hW
  have hxW : x ∈ W := mem_ball.2 ⟨hx, by rw [dif_self]; omega⟩
  set Y : Finset (Fin N) := univ.filter fun i => y i ≠ x i with hY
  have hYc : Y.card = J := hy
  set ρ := √(J : ℝ) / (L * (1 - θ)) with hρ
  have hθ' : 0 < 1 - θ := by linarith
  have hsJ : 0 ≤ √(J : ℝ) := Real.sqrt_nonneg _
  have hρ0 : 0 ≤ ρ := by positivity
  have hρe : ρ * (L * (1 - θ)) = √J := by rw [hρ]; field_simp
  have hρ1 : 0 < 1 - ρ := by
    have : ρ < 1 := by
      rw [hρ, ← div_div, div_lt_one hθ']; linarith
    linarith
  set H := comp W Yᶜ with hH
  have hHn : ∀ g, nrm (H g) ≤ θ * L * nrm g := fun g =>
    (nrm_comp_count hS x J Yᶜ g).trans (mul_le_mul_of_nonneg_right hyp1 (nrm_nonneg _))
  have hcL : θ * L < L := by nlinarith
  have hHY : ∀ g, nrm (comp W Y g) ≤ √J * nrm g := fun g => by
    have := nrm_comp_signed W Y g; rwa [hYc] at this
  set δ : Cube N → ℝ := fun z => if z = x then 1 else 0 with hδ
  have hδn : nrm δ = 1 := by
    unfold nrm
    have : ∑ z, δ z ^ 2 = 1 := by
      rw [sum_eq_single x] <;> simp +contextual [hδ]
    rw [this, Real.sqrt_one]
  -- the equation for `q`
  have hqeq : L • q - H q = δ + comp W Y q := by
    have hc : ∀ (Z : Finset (Fin N)) (z : Cube N), z ∈ W →
        comp W Z q z = ∑ i ∈ Z, sgn i z * q (flipAt z i) := by
      intro Z z hz
      rw [comp_apply, if_pos hz]
      refine sum_congr rfl fun i _ => ?_
      split_ifs with h
      · rfl
      · rw [hq0 _ h, mul_zero]
    funext z
    simp only [Pi.sub_apply, Pi.smul_apply, Pi.add_apply, smul_eq_mul]
    by_cases hz : z ∈ W
    · have h1 : (signed univ).mulVec q z = comp W Y q z + H q z := by
        rw [signed_mulVec, hc _ _ hz, hH, hc _ _ hz, sum_add_sum_compl]
      have h2 := hq z hz
      rw [h1] at h2
      simp only [hδ]
      linarith
    · have hzx : z ≠ x := fun h => hz (h ▸ hxW)
      rw [hq0 z hz, hH, comp_apply, comp_apply, if_neg hz, if_neg hz]
      simp [hδ, hzx]
  -- the splitting of `q`
  have hsplit : ∀ t : ℕ, ∃ c r : Cube N → ℝ, q = c + r ∧
      (∀ z, t ≤ dif x Y z → c z = 0) ∧ nrm r ≤ ρ ^ t * nrm q := by
    intro t
    induction t with
    | zero => exact ⟨0, q, by simp, fun z _ => rfl, by simp⟩
    | succ t ih =>
      obtain ⟨c, r, hcr, hc, hr⟩ := ih
      obtain ⟨c', hc'⟩ := exists_solution H hL hcL hHn (δ + comp W Y c)
      obtain ⟨r', hr'⟩ := exists_solution H hL hcL hHn (comp W Y r)
      refine ⟨c', r', ?_, ?_, ?_⟩
      · have : q - (c' + r') = 0 := by
          refine solution_unique H hL hcL hHn ?_
          have e1 : L • (q - (c' + r')) - H (q - (c' + r')) =
              (L • q - H q) - (L • c' - H c') - (L • r' - H r') := by
            rw [map_sub, map_add, smul_sub, smul_add]; abel
          rw [e1, hqeq, hc', hr']
          nth_rewrite 1 [hcr]
          rw [map_add]; abel
        exact sub_eq_zero.1 this
      · set g : Cube N → ℝ := fun z => if t + 1 ≤ dif x Y z then c' z else 0 with hg
        have hg0 : g = 0 := by
          refine solution_unique H hL hcL hHn ?_
          have hHg : ∀ z, H g z = if t + 1 ≤ dif x Y z then H c' z else 0 := by
            intro z
            rw [hH, comp_apply, comp_apply]
            by_cases hz : z ∈ W
            · rw [if_pos hz, if_pos hz]
              have : ∀ i ∈ Yᶜ, g (flipAt z i) =
                  if t + 1 ≤ dif x Y z then c' (flipAt z i) else 0 := by
                intro i hi
                simp only [hg]
                rw [dif_flip_of_notMem x (by simpa using hi)]
              split_ifs with h
              · refine sum_congr rfl fun i hi => ?_
                rw [this i hi, if_pos h]
              · refine sum_eq_zero fun i hi => ?_
                rw [this i hi, if_neg h]; simp
            · rw [if_neg hz, if_neg hz]; simp
          funext z
          simp only [Pi.sub_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul]
          rw [hHg]
          by_cases h : t + 1 ≤ dif x Y z
          · have h1 := congrFun hc' z
            simp only [Pi.sub_apply, Pi.smul_apply, Pi.add_apply, smul_eq_mul] at h1
            have h2 : δ z = 0 := by
              have : z ≠ x := by rintro rfl; rw [dif_self] at h; omega
              simp [hδ, this]
            have h3 : comp W Y c z = 0 := by
              rw [comp_apply]
              split_ifs
              · refine sum_eq_zero fun i hi => ?_
                have : t ≤ dif x Y (flipAt z i) := by
                  by_cases hzi : z i = x i
                  · have := dif_flip_up x hi hzi; omega
                  · have := dif_flip_down x hi hzi; omega
                rw [hc _ this]; simp
              · rfl
            rw [if_pos h]
            simp only [hg, if_pos h]
            linarith
          · simp only [hg, if_neg h]; ring
        intro z hz
        have := congrFun hg0 z
        simpa only [hg, if_pos hz, Pi.zero_apply] using this
      · have h1 := solution_bound H hL hHn hr'
        have h2 : L * (1 - θ) * nrm r' ≤ L * (1 - θ) * (ρ ^ (t + 1) * nrm q) := by
          calc L * (1 - θ) * nrm r' = (L - θ * L) * nrm r' := by ring
            _ ≤ nrm (comp W Y r) := h1
            _ ≤ √J * nrm r := hHY r
            _ ≤ √J * (ρ ^ t * nrm q) := mul_le_mul_of_nonneg_left hr hsJ
            _ = L * (1 - θ) * (ρ ^ (t + 1) * nrm q) := by rw [← hρe, pow_succ]; ring
        exact le_of_mul_le_mul_left h2 (by positivity)
  -- the norm of `q`
  have hqn : L * (1 - θ) * (1 - ρ) * nrm q ≤ 1 := by
    have h1 := solution_bound H hL hHn hqeq
    have h2 := nrm_add_le δ (comp W Y q)
    have h3 := hHY q
    rw [hδn] at h2
    have : L * (1 - θ) * (1 - ρ) * nrm q = (L - θ * L) * nrm q - √J * nrm q := by
      rw [← hρe]; ring
    linarith
  obtain ⟨c, r, hcr, hc, hr⟩ := hsplit (J - 1)
  have hval : (signed univ).mulVec q y = (signed Y).mulVec r y := by
    rw [signed_mulVec, signed_mulVec]
    have h1 : ∑ i, sgn i y * q (flipAt y i) = ∑ i ∈ Y, sgn i y * q (flipAt y i) := by
      symm
      refine sum_subset (subset_univ _) fun i _ hi => ?_
      have hyi : y i = x i := by by_contra h; exact hi (by simp [hY, h])
      have := dif_flip_up x (mem_univ i) hyi
      rw [hq0 _ fun h => by have := (mem_ball.1 h).2; omega, mul_zero]
    rw [h1]
    refine sum_congr rfl fun i hi => ?_
    have hyi : y i ≠ x i := by simpa [hY] using hi
    have h2 := dif_flip_down x hi hyi
    have h3 : dif x Y y = J := by
      rw [← hYc]; unfold dif; congr 1
      exact filter_true_of_mem fun k hk => by simpa [hY] using hk
    have h4 : c (flipAt y i) = 0 := hc _ (by omega)
    have h5 := congrFun hcr (flipAt y i)
    rw [Pi.add_apply, h4, zero_add] at h5
    rw [h5]
  rw [hval]
  have h1 : |(signed Y).mulVec r y| ≤ √J * (ρ ^ (J - 1) * nrm q) := by
    refine (abs_le_nrm _ y).trans ?_
    rw [nrm_signed, hYc]
    exact mul_le_mul_of_nonneg_left hr hsJ
  refine h1.trans ?_
  have h2 : √J * (ρ ^ (J - 1) * nrm q) = ρ ^ J * (L * (1 - θ) * nrm q) := by
    obtain ⟨k, hk⟩ : ∃ k, J = k + 1 := ⟨J - 1, by omega⟩
    rw [← hρe, show ρ ^ J = ρ ^ (J - 1) * ρ by rw [← pow_succ]; congr 1; omega]; ring
  rw [h2, mul_comm (1 / _)]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have hD : 0 < 1 - θ - √J / L := by linarith
  have hDe : 1 - θ - √J / L = (1 - θ) * (1 - ρ) := by rw [hρ]; field_simp
  rw [le_div_iff₀ hD, hDe]
  have h3 : 0 ≤ nrm q := nrm_nonneg q
  calc L * (1 - θ) * nrm q * ((1 - θ) * (1 - ρ)) =
        (L * (1 - θ) * (1 - ρ) * nrm q) * (1 - θ) := by ring
    _ ≤ 1 * (1 - θ) := mul_le_mul_of_nonneg_right hqn hθ'.le
    _ ≤ 1 := by
        have : 0 ≤ θ := by
          have := Real.sqrt_nonneg ((J : ℝ) * n)
          by_contra h
          push Not at h
          have := mul_neg_of_neg_of_pos h hL
          linarith
        linarith

/-! ### Localisation -/

/-- The bound of the localisation lemma. -/
noncomputable def tau (N n J : ℕ) (θ : ℝ) : ℝ :=
  1 / (1 - θ - √((J : ℝ) / N)) * (n * √J / (N * (1 - θ) * √(1 - θ ^ 2))) ^ J

/-- Let `S` have maximum degree at most `n`, and let `v` be an eigenvector of the signed matrix for
the eigenvalue `√N` that vanishes outside `S`. Then `v x ^ 2` is at most `tau` times the square of
the norm of `v`, for every `x` in `S`. -/
theorem localisation {S : Finset (Cube N)} {n J : ℕ} {θ : ℝ} (hN : 1 ≤ N) (hS : MaxDeg S n)
    (hn : 1 ≤ n) (hJ : 1 ≤ J) (hθ0 : 0 < θ) (hθ1 : θ < 1) (hyp1 : 2 * √((J : ℝ) * n / N) ≤ θ)
    (hyp2 : θ + √((J : ℝ) / N) < 1) {v : Cube N → ℝ} (hv0 : ∀ z, z ∉ S → v z = 0)
    (hv : (signed univ).mulVec v = √N • v) :
    ∀ x ∈ S, v x ^ 2 ≤ tau N n J θ * ∑ z, v z ^ 2 := by
  classical
  intro x hx
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  set L := √(N : ℝ) with hLdef
  have hL : 0 < L := Real.sqrt_pos.2 hN0
  have hL2 : L ^ 2 = N := Real.sq_sqrt hN0.le
  have e1 : √((J : ℝ) * n / N) = √(J * n) / L := Real.sqrt_div (by positivity) _
  have e2 : √((J : ℝ) / N) = √J / L := Real.sqrt_div (by positivity) _
  rw [e1] at hyp1
  rw [e2] at hyp2
  have hyp1' : 2 * √((J : ℝ) * n) ≤ θ * L := by
    have := mul_le_mul_of_nonneg_right hyp1 hL.le
    calc 2 * √((J : ℝ) * n) = 2 * (√(J * n) / L) * L := by field_simp
      _ ≤ _ := this
  have hyp3 : (J : ℝ) * n ≤ θ ^ 2 / 4 * L ^ 2 := by
    have h1 : √((J : ℝ) * n) ^ 2 = J * n := Real.sq_sqrt (by positivity)
    have h2 := pow_le_pow_left₀ (by positivity) hyp1' 2
    rw [mul_pow, h1, mul_pow] at h2
    linarith
  set W := ball S x J with hW
  have hxW : x ∈ W := mem_ball.2 ⟨hx, by rw [dif_self]; omega⟩
  -- the row of the resolvent
  obtain ⟨q, hqs⟩ := exists_solution (comp W univ) hL (c := θ * L) (by nlinarith)
    (fun g => (nrm_comp_count hS x J univ g).trans
      (mul_le_mul_of_nonneg_right hyp1' (nrm_nonneg _))) (fun z => if z = x then 1 else 0)
  have hqz : ∀ z, L * q z - comp W univ q z = if z = x then 1 else 0 := fun z => by
    simpa using congrFun hqs z
  have hq0 : ∀ z, z ∉ W → q z = 0 := by
    intro z hz
    have h1 := hqz z
    rw [comp_apply, if_neg hz, if_neg (fun h : z = x => hz (h ▸ hxW)), sub_zero] at h1
    exact (mul_eq_zero.1 h1).resolve_left hL.ne'
  have hq : ∀ z ∈ W, L * q z = (signed univ).mulVec q z + if z = x then 1 else 0 := by
    intro z hz
    have h1 := hqz z
    have h2 : comp W univ q z = (signed univ).mulVec q z := by
      rw [comp_apply, if_pos hz, signed_mulVec]
      refine sum_congr rfl fun i _ => ?_
      split_ifs with h
      · rfl
      · rw [hq0 _ h, mul_zero]
    rw [h2] at h1
    linarith
  set ζ := (signed univ).mulVec q with hζ
  set R := S.filter fun z => dif x univ z = J with hR
  -- the value of `v` at `x`
  have hval : v x = ∑ y ∈ R, v y * ζ y := by
    have h1 : ∑ z, v z * ζ z = L * ∑ z, v z * q z := by
      rw [hζ, signed_symm, hv, mul_sum]
      exact sum_congr rfl fun z _ => by simp only [Pi.smul_apply, smul_eq_mul]; ring
    have h2 : ∀ z, v z * ζ z = L * (v z * q z) - (if z = x then v x else 0) +
        if z ∈ R then v z * ζ z else 0 := by
      intro z
      by_cases hzW : z ∈ W
      · have hzR : z ∉ R := fun h => by
          have h3 := (mem_ball.1 hzW).2
          have h4 := (mem_filter.1 h).2
          omega
        rw [if_neg hzR, add_zero]
        have h3 := hq z hzW
        by_cases hzx : z = x
        · subst hzx; rw [if_pos rfl]; rw [if_pos rfl] at h3
          linear_combination (-(v z)) * h3
        · rw [if_neg hzx]; rw [if_neg hzx] at h3
          linear_combination (-(v z)) * h3
      · have hzx : z ≠ x := fun h => hzW (h ▸ hxW)
        rw [if_neg hzx, hq0 z hzW]
        by_cases hzR : z ∈ R
        · rw [if_pos hzR]; ring
        · rw [if_neg hzR]
          by_cases hzS : z ∈ S
          · have h3 : J < dif x univ z := by
              have h4 : ¬ dif x univ z < J := fun h => hzW (mem_ball.2 ⟨hzS, h⟩)
              have h5 : dif x univ z ≠ J := fun h => hzR (mem_filter.2 ⟨hzS, h⟩)
              omega
            have h4 : ζ z = 0 := by
              rw [hζ, signed_mulVec]
              refine sum_eq_zero fun i _ => ?_
              have h5 : J ≤ dif x univ (flipAt z i) := by
                by_cases hzi : z i = x i
                · have := dif_flip_up x (mem_univ i) hzi; omega
                · have := dif_flip_down x (mem_univ i) hzi; omega
              rw [hq0 _ fun h => by have := (mem_ball.1 h).2; omega, mul_zero]
            rw [h4]; ring
          · rw [hv0 z hzS]; ring
    have h3 : ∑ z, v z * ζ z = ∑ z, (L * (v z * q z) - (if z = x then v x else 0) +
        if z ∈ R then v z * ζ z else 0) := sum_congr rfl fun z _ => h2 z
    rw [sum_add_distrib, sum_sub_distrib, ← mul_sum, h1, sum_ite_eq' univ x (fun _ => v x),
      if_pos (mem_univ x), ← sum_filter] at h3
    have h4 : univ.filter (fun z => z ∈ R) = R := by ext z; simp
    rw [h4] at h3
    linarith
  have hsum := green_sum hS hn x hJ hL hθ0 hθ1 hyp3 hq0 hq
  set M := 1 / (1 - θ - √J / L) * (√J / (L * (1 - θ))) ^ J with hM
  have hmax : ∀ y ∈ R, |ζ y| ≤ M := fun y hy =>
    green_max hS hx hJ hL hθ1 hyp1' hyp2 hq0 hq (mem_filter.1 hy).2
  have hθ' : 0 < 1 - θ := by linarith
  have hD : 0 < 1 - θ - √J / L := by linarith
  have hM0 : 0 ≤ M := by positivity
  have hζ2 : ∑ y ∈ R, ζ y ^ 2 ≤ tau N n J θ := by
    calc ∑ y ∈ R, ζ y ^ 2 ≤ ∑ y ∈ R, M * |ζ y| := by
          refine sum_le_sum fun y hy => ?_
          rw [← sq_abs, pow_two]
          exact mul_le_mul_of_nonneg_right (hmax y hy) (abs_nonneg _)
      _ = M * ∑ y ∈ R, |ζ y| := by rw [mul_sum]
      _ ≤ M * (n / (L * √(1 - θ ^ 2))) ^ J := mul_le_mul_of_nonneg_left hsum hM0
      _ = tau N n J θ := by
          unfold tau
          rw [e2, hM, mul_assoc, ← mul_pow]
          congr 2
          rw [← hL2, div_mul_div_comm]
          congr 1 <;> ring
  rw [hval]
  calc (∑ y ∈ R, v y * ζ y) ^ 2 ≤ (∑ y ∈ R, v y ^ 2) * ∑ y ∈ R, ζ y ^ 2 :=
        sum_mul_sq_le_sq_mul_sq _ _ _
    _ ≤ (∑ z, v z ^ 2) * tau N n J θ := by
        refine mul_le_mul ?_ hζ2 (sum_nonneg fun _ _ => sq_nonneg _)
          (sum_nonneg fun _ _ => sq_nonneg _)
        exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => sq_nonneg _
    _ = _ := mul_comm _ _

/-! ### The dimension argument -/

/-- The eigenspace of the signed matrix for the eigenvalue `√N`. -/
noncomputable def eigen (N : ℕ) : Submodule ℝ (Cube N → ℝ) :=
  LinearMap.ker (Matrix.toLin' (signed (univ : Finset (Fin N))) - √(N : ℝ) • LinearMap.id)

lemma mem_eigen {v : Cube N → ℝ} : v ∈ eigen N ↔ (signed univ).mulVec v = √N • v := by
  unfold eigen
  rw [LinearMap.mem_ker, LinearMap.sub_apply, sub_eq_zero, Matrix.toLin'_apply]
  rfl

lemma trace_signed (N : ℕ) : (signed (univ : Finset (Fin N))).trace = 0 := by
  unfold Matrix.trace signed
  refine sum_eq_zero fun x _ => ?_
  rw [Matrix.diag_apply, Matrix.sum_apply]
  refine sum_eq_zero fun i _ => ?_
  unfold dirMat
  rw [if_neg (flipAt_ne_self x i).symm]

/-- The eigenvalue `√N` has multiplicity `2 ^ (N - 1)`. -/
theorem finrank_eigen (hN : 1 ≤ N) : 2 * Module.finrank ℝ (eigen N) = 2 ^ N := by
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  set L := √(N : ℝ) with hLdef
  have hL : 0 < L := Real.sqrt_pos.2 hN0
  have hL2 : L * L = N := Real.mul_self_sqrt hN0.le
  set A := Matrix.toLin' (signed (univ : Finset (Fin N))) with hA
  have hAA : ∀ v, A (A v) = (N : ℝ) • v := by
    intro v
    rw [hA, Matrix.toLin'_apply, Matrix.toLin'_apply]
    funext x
    rw [signed_signed]; simp
  set f : (Cube N → ℝ) →ₗ[ℝ] (Cube N → ℝ) := (1 / 2 : ℝ) • (LinearMap.id + (1 / L) • A) with hf
  have hproj : LinearMap.IsProj (eigen N) f := by
    refine ⟨fun v => ?_, fun v hv => ?_⟩
    · rw [mem_eigen, ← Matrix.toLin'_apply, ← hA]
      simp only [hf, LinearMap.smul_apply, LinearMap.add_apply, LinearMap.id_apply, map_smul,
        map_add, hAA]
      funext x
      simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul]
      rw [show √(N : ℝ) = L from rfl, ← hL2]; field_simp; ring
    · rw [mem_eigen, ← Matrix.toLin'_apply, ← hA] at hv
      simp only [hf, LinearMap.smul_apply, LinearMap.add_apply, LinearMap.id_apply, hv]
      funext x
      simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul]
      field_simp; ring
  have h1 := hproj.trace
  rw [hf, map_smul, map_add, map_smul, LinearMap.trace_id, hA, Matrix.trace_toLin'_eq,
    trace_signed] at h1
  simp only [Module.finrank_fintype_fun_eq_card, Fintype.card_fun, Fintype.card_bool,
    Fintype.card_fin, smul_eq_mul, mul_zero, add_zero] at h1
  have h2 : (2 : ℝ) * Module.finrank ℝ (eigen N) = 2 ^ N := by
    rw [← h1]; push_cast; ring
  exact_mod_cast h2

/-- The eigenspace of the signed matrix for the eigenvalue `-√N`. -/
noncomputable def eigenNeg (N : ℕ) : Submodule ℝ (Cube N → ℝ) :=
  LinearMap.ker (Matrix.toLin' (signed (univ : Finset (Fin N))) + √(N : ℝ) • LinearMap.id)

lemma mem_eigenNeg {v : Cube N → ℝ} :
    v ∈ eigenNeg N ↔ (signed univ).mulVec v = -(√(N : ℝ) • v) := by
  unfold eigenNeg
  rw [LinearMap.mem_ker, LinearMap.add_apply, add_eq_zero_iff_eq_neg, Matrix.toLin'_apply]
  rfl

/-- The eigenvalue `-√N` has multiplicity `2 ^ (N - 1)` too. -/
theorem finrank_eigen_neg (hN : 1 ≤ N) : 2 * Module.finrank ℝ (eigenNeg N) = 2 ^ N := by
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  set L := √(N : ℝ) with hLdef
  have hL : 0 < L := Real.sqrt_pos.2 hN0
  have hL2 : L * L = N := Real.mul_self_sqrt hN0.le
  set A := Matrix.toLin' (signed (univ : Finset (Fin N))) with hA
  have hAA : ∀ v, A (A v) = (N : ℝ) • v := by
    intro v
    rw [hA, Matrix.toLin'_apply, Matrix.toLin'_apply]
    funext x
    rw [signed_signed]; simp
  set f : (Cube N → ℝ) →ₗ[ℝ] (Cube N → ℝ) := (1 / 2 : ℝ) • (LinearMap.id - (1 / L) • A) with hf
  have hproj : LinearMap.IsProj (eigenNeg N) f := by
    refine ⟨fun v => ?_, fun v hv => ?_⟩
    · rw [mem_eigenNeg, ← Matrix.toLin'_apply, ← hA]
      simp only [hf, LinearMap.smul_apply, LinearMap.sub_apply, LinearMap.id_apply, map_smul,
        map_sub, hAA]
      funext x
      simp only [Pi.smul_apply, Pi.sub_apply, Pi.neg_apply, smul_eq_mul]
      rw [show √(N : ℝ) = L from rfl, ← hL2]; field_simp; ring
    · rw [mem_eigenNeg, ← Matrix.toLin'_apply, ← hA] at hv
      simp only [hf, LinearMap.smul_apply, LinearMap.sub_apply, LinearMap.id_apply, hv]
      funext x
      simp only [Pi.smul_apply, Pi.sub_apply, Pi.neg_apply, smul_eq_mul]
      field_simp; ring
  have h1 := hproj.trace
  rw [hf, map_smul, map_sub, map_smul, LinearMap.trace_id, hA, Matrix.trace_toLin'_eq,
    trace_signed] at h1
  simp only [Module.finrank_fintype_fun_eq_card, Fintype.card_fun, Fintype.card_bool,
    Fintype.card_fin, smul_eq_mul, mul_zero, sub_zero] at h1
  have h2 : (2 : ℝ) * Module.finrank ℝ (eigenNeg N) = 2 ^ N := by
    rw [← h1]; push_cast; ring
  exact_mod_cast h2

/-- The functions that vanish outside `S`. -/
def supp (S : Finset (Cube N)) : Submodule ℝ (Cube N → ℝ) where
  carrier := {v | ∀ z, z ∉ S → v z = 0}
  add_mem' := by
    intro f g hf hg z hz
    rw [Pi.add_apply, hf z hz, hg z hz, add_zero]
  zero_mem' := fun _ _ => rfl
  smul_mem' := by
    intro c f hf z hz
    rw [Pi.smul_apply, hf z hz, smul_zero]

lemma card_le_finrank_supp (S : Finset (Cube N)) : S.card ≤ Module.finrank ℝ (supp S) := by
  classical
  let e : (S → ℝ) →ₗ[ℝ] supp S :=
    { toFun := fun g => ⟨fun z => if h : z ∈ S then g ⟨z, h⟩ else 0, fun z hz => by simp [hz]⟩
      map_add' := by
        intro f g; ext z
        by_cases h : z ∈ S <;> simp [h]
      map_smul' := by
        intro c f; ext z
        by_cases h : z ∈ S <;> simp [h] }
  have he : Function.Injective e := by
    intro f g hfg
    funext ⟨z, hz⟩
    have := congrFun (congrArg Subtype.val hfg) z
    simpa [e, hz] using this
  have := LinearMap.finrank_le_finrank_of_injective he
  simpa using this

/-- If `S` has maximum degree at most `n` and the parameters satisfy the conditions of the
localisation lemma, then the excess `|S| / 2 ^ N - 1 / 2` is at most `tau` times the density. -/
theorem excess_upper {S : Finset (Cube N)} {n J : ℕ} {θ : ℝ} (hN : 1 ≤ N) (hS : MaxDeg S n)
    (hn : 1 ≤ n) (hJ : 1 ≤ J) (hθ0 : 0 < θ) (hθ1 : θ < 1) (hyp1 : 2 * √((J : ℝ) * n / N) ≤ θ)
    (hyp2 : θ + √((J : ℝ) / N) < 1) :
    (S.card : ℝ) / 2 ^ N - 1 / 2 ≤ (S.card : ℝ) / 2 ^ N * tau N n J θ := by
  classical
  have hloc := fun (v : Cube N → ℝ) (h1 : v ∈ supp S) (h2 : v ∈ eigen N) =>
    localisation hN hS hn hJ hθ0 hθ1 hyp1 hyp2 (v := v) h1 (mem_eigen.1 h2)
  have hτ : 0 ≤ tau N n J θ := by
    have h1 : 0 < 1 - θ := by linarith
    have h2 : 0 < 1 - θ - √((J : ℝ) / N) := by linarith
    unfold tau
    positivity
  set τ := tau N n J θ with hτdef
  set V₀ : Submodule ℝ (Cube N → ℝ) := eigen N ⊓ supp S with hV₀
  have hdim : (2 : ℝ) * S.card - 2 ^ N ≤ 2 * Module.finrank ℝ V₀ := by
    have h1 := Submodule.finrank_sup_add_finrank_inf_eq (eigen N) (supp S)
    have h2 := Submodule.finrank_le (eigen N ⊔ supp S)
    rw [Module.finrank_fintype_fun_eq_card] at h2
    simp only [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin] at h2
    have h3 := finrank_eigen hN
    have h4 := card_le_finrank_supp S
    have h5 : 2 * S.card ≤ 2 ^ N + 2 * Module.finrank ℝ V₀ := by rw [hV₀]; omega
    have h6 : (2 : ℝ) * S.card ≤ 2 ^ N + 2 * Module.finrank ℝ V₀ := by exact_mod_cast h5
    linarith
  let e : EuclideanSpace ℝ (Cube N) ≃ₗ[ℝ] (Cube N → ℝ) := WithLp.linearEquiv 2 ℝ (Cube N → ℝ)
  let V : Submodule ℝ (EuclideanSpace ℝ (Cube N)) := V₀.map (e.symm : _ →ₗ[ℝ] _)
  have hVdim : Module.finrank ℝ V = Module.finrank ℝ V₀ := LinearEquiv.finrank_map_eq e.symm V₀
  let b := stdOrthonormalBasis ℝ V
  have hbV : ∀ w : V, e (w : EuclideanSpace ℝ (Cube N)) ∈ V₀ := by
    rintro ⟨w, hw⟩
    obtain ⟨u, hu, rfl⟩ := hw
    simpa using hu
  let β : Fin (Module.finrank ℝ V) → Cube N → ℝ := fun k => e (b k : EuclideanSpace ℝ (Cube N))
  have hβV : ∀ k, β k ∈ V₀ := fun k => hbV _
  have horth : ∀ k l, ∑ z, β k z * β l z = if k = l then 1 else 0 := by
    intro k l
    have h1 := (orthonormal_iff_ite.1 b.orthonormal) k l
    rw [← h1, Submodule.coe_inner, PiLp.inner_apply]
    refine sum_congr rfl fun z _ => ?_
    simp only [RCLike.inner_apply, conj_trivial]
    exact mul_comm _ _
  have hdiag : ∀ x ∈ S, ∑ k, β k x ^ 2 ≤ τ := by
    intro x hx
    set s := ∑ k, β k x ^ 2 with hs
    set v : Cube N → ℝ := ∑ k, β k x • β k with hv
    have hvV : v ∈ V₀ := Submodule.sum_mem _ fun k _ => Submodule.smul_mem _ _ (hβV k)
    have hvz : ∀ z, v z = ∑ k, β k x * β k z := by
      intro z; rw [hv, Finset.sum_apply]; rfl
    have hvx : v x = s := by
      rw [hvz, hs]; exact sum_congr rfl fun k _ => by ring
    have hvn : ∑ z, v z ^ 2 = s := by
      calc ∑ z, v z ^ 2 = ∑ z, ∑ k, ∑ l, (β k x * β l x) * (β k z * β l z) := by
            refine sum_congr rfl fun z _ => ?_
            rw [hvz, pow_two, sum_mul_sum]
            exact sum_congr rfl fun k _ => sum_congr rfl fun l _ => by ring
        _ = ∑ k, ∑ l, (β k x * β l x) * ∑ z, β k z * β l z := by
            rw [sum_comm]
            refine sum_congr rfl fun k _ => ?_
            rw [sum_comm]
            exact sum_congr rfl fun l _ => by rw [mul_sum]
        _ = s := by
            simp_rw [horth]
            rw [hs]
            refine sum_congr rfl fun k _ => ?_
            simp [pow_two]
    have h1 := hloc v hvV.2 hvV.1 x hx
    rw [hvx, hvn] at h1
    have hs0 : 0 ≤ s := sum_nonneg fun _ _ => sq_nonneg _
    rcases hs0.eq_or_lt with h | h
    · rw [← h]; exact hτ
    · refine le_of_mul_le_mul_right ?_ h
      rw [← pow_two]; exact h1
  have htot : (Module.finrank ℝ V : ℝ) ≤ S.card * τ := by
    calc (Module.finrank ℝ V : ℝ) = ∑ k, ∑ z, β k z ^ 2 := by
          have : ∀ k, ∑ z, β k z ^ 2 = 1 := fun k => by
            have := horth k k
            rw [if_pos rfl] at this
            rw [← this]; exact sum_congr rfl fun z _ => pow_two _
          simp_rw [this]; simp
      _ = ∑ z, ∑ k, β k z ^ 2 := sum_comm
      _ = ∑ z ∈ S, ∑ k, β k z ^ 2 := by
          symm
          refine sum_subset (subset_univ _) fun z _ hz => ?_
          refine sum_eq_zero fun k _ => ?_
          rw [(hβV k).2 z hz]; norm_num
      _ ≤ ∑ _z ∈ S, τ := sum_le_sum fun z hz => hdiag z hz
      _ = S.card * τ := by rw [sum_const, nsmul_eq_mul]
  rw [hVdim] at htot
  have h2N : (0 : ℝ) < 2 ^ N := by positivity
  have h1 : (S.card : ℝ) - 2 ^ N / 2 ≤ S.card * τ := by linarith
  have h2 := div_le_div_of_nonneg_right h1 h2N.le
  calc (S.card : ℝ) / 2 ^ N - 1 / 2 = (S.card - 2 ^ N / 2) / 2 ^ N := by field_simp
    _ ≤ _ := h2
    _ = _ := by ring

/-- With `J = ⌊N / (16 n)⌋ ≥ 1`, the excess is at most `4 (48 J) ^ (-J / 2)` times the density. -/
theorem excess_upper_explicit {S : Finset (Cube N)} {n J : ℕ} (hS : MaxDeg S n) (hn : 1 ≤ n)
    (hJ : J = N / (16 * n)) (hJ1 : 1 ≤ J) :
    (S.card : ℝ) / 2 ^ N - 1 / 2 ≤
      4 * ((S.card : ℝ) / 2 ^ N) * (48 * J : ℝ) ^ (-(J : ℝ) / 2) := by
  have hJN : J * (16 * n) ≤ N := by rw [hJ]; exact Nat.div_mul_le_self _ _
  have hN : 1 ≤ N := by
    rcases Nat.eq_zero_or_pos N with h | h
    · rw [h, Nat.zero_div] at hJ; omega
    · exact h
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hJ0 : (0 : ℝ) < J := by exact_mod_cast hJ1
  have hJN' : (J : ℝ) * (16 * n) ≤ N := by exact_mod_cast hJN
  have q16 : √(1 / 16 : ℝ) = 1 / 4 := by
    rw [show (1 / 16 : ℝ) = (1 / 4) ^ 2 by norm_num]; exact Real.sqrt_sq (by norm_num)
  have h1 : √((J : ℝ) * n / N) ≤ 1 / 4 := by
    rw [← q16]; refine Real.sqrt_le_sqrt ?_
    rw [div_le_iff₀ hN0]; linarith
  have h2 : √((J : ℝ) / N) ≤ 1 / 4 := by
    rw [← q16]; refine Real.sqrt_le_sqrt ?_
    rw [div_le_iff₀ hN0]; nlinarith
  have h := excess_upper hN hS hn hJ1 (θ := 1 / 2) (by norm_num) (by norm_num)
    (by linarith) (by linarith)
  refine h.trans ?_
  have hτ : tau N n J (1 / 2) ≤ 4 * (48 * J : ℝ) ^ (-(J : ℝ) / 2) := by
    unfold tau
    have hsJ : 0 < √(J : ℝ) := Real.sqrt_pos.2 hJ0
    have hsJ2 : √(J : ℝ) * √J = J := Real.mul_self_sqrt hJ0.le
    have h34 : √(1 - (1 / 2 : ℝ) ^ 2) = √3 / 2 := by
      rw [show (1 - (1 / 2 : ℝ) ^ 2) = 3 / 2 ^ 2 by norm_num, Real.sqrt_div (by norm_num),
        Real.sqrt_sq (by norm_num)]
    have h3 : 0 < √(3 : ℝ) := Real.sqrt_pos.2 (by norm_num)
    have h48 : √(48 * J : ℝ) = 4 * √3 * √J := by
      rw [show (48 * J : ℝ) = 4 ^ 2 * (3 * J) by ring, Real.sqrt_mul (by norm_num),
        Real.sqrt_sq (by norm_num), Real.sqrt_mul (by norm_num)]; ring
    have hbr : (n * √(J : ℝ) / (N * (1 - 1 / 2) * √(1 - (1 / 2 : ℝ) ^ 2))) ≤
        1 / √(48 * J : ℝ) := by
      rw [h34, h48, div_le_div_iff₀ (by positivity) (by positivity)]
      have : (n : ℝ) * √J * (4 * √3 * √J) = (J * (16 * n)) * (√3 / 4) := by
        linear_combination (4 * n * √3) * hsJ2
      rw [this]
      calc (J : ℝ) * (16 * n) * (√3 / 4) ≤ N * (√3 / 4) :=
            mul_le_mul_of_nonneg_right hJN' (by positivity)
        _ = _ := by ring
    have hpow : (1 / √(48 * J : ℝ)) ^ J = (48 * J : ℝ) ^ (-(J : ℝ) / 2) := by
      have h48' : (0 : ℝ) < 48 * J := by positivity
      rw [Real.sqrt_eq_rpow, one_div, ← Real.rpow_neg h48'.le, ← Real.rpow_natCast,
        ← Real.rpow_mul h48'.le]
      congr 1; ring
    have hfirst : 1 / (1 - 1 / 2 - √((J : ℝ) / N)) ≤ 4 := by
      rw [div_le_iff₀ (by linarith)]; linarith
    rw [← hpow]
    exact mul_le_mul hfirst (pow_le_pow_left₀ (by positivity) hbr _) (by positivity) (by norm_num)
  calc _ ≤ (S.card : ℝ) / 2 ^ N * (4 * (48 * J : ℝ) ^ (-(J : ℝ) / 2)) :=
        mul_le_mul_of_nonneg_left hτ (by positivity)
    _ = _ := by ring

/-! ### The order of the excess: upper bound -/

/-- Counting the edges between `S` and its complement from both sides. -/
lemma edge_count {S : Finset (Cube N)} {n : ℕ} (hS : MaxDeg S n) :
    (2 * (S.card : ℝ) - 2 ^ N) * N ≤ S.card * n := by
  classical
  have hsplit : ∀ x : Cube N, (degIn S x : ℝ) + degIn Sᶜ x = N := by
    intro x
    have : degIn S x + degIn Sᶜ x = N := by
      unfold degIn
      simp only [mem_compl]
      rw [card_filter_add_card_filter_not]; simp
    exact_mod_cast this
  have hcross : ∑ x ∈ S, (degIn Sᶜ x : ℝ) = ∑ x ∈ Sᶜ, (degIn S x : ℝ) := by
    have h1 : ∀ A B : Finset (Cube N), ∑ x ∈ A, (degIn B x : ℝ) =
        ∑ i, ∑ x, if x ∈ A ∧ flipAt x i ∈ B then (1 : ℝ) else 0 := by
      intro A B
      rw [sum_comm]
      have : ∀ x, ∑ i, (if x ∈ A ∧ flipAt x i ∈ B then (1 : ℝ) else 0) =
          if x ∈ A then (degIn B x : ℝ) else 0 := by
        intro x
        by_cases hx : x ∈ A <;> simp [hx, degIn]
      simp_rw [this]
      rw [← sum_filter]; simp
    rw [h1, h1]
    refine sum_congr rfl fun i _ => ?_
    rw [← sum_flipAt i]
    refine sum_congr rfl fun x _ => ?_
    rw [flipAt_flipAt]
    simp only [and_comm]
  have h1 : ∑ x ∈ S, (degIn S x : ℝ) + ∑ x ∈ S, (degIn Sᶜ x : ℝ) = S.card * N := by
    rw [← sum_add_distrib, sum_congr rfl fun x _ => hsplit x, sum_const, nsmul_eq_mul]
  have h2 : ∑ x ∈ Sᶜ, (degIn S x : ℝ) + ∑ x ∈ Sᶜ, (degIn Sᶜ x : ℝ) = Sᶜ.card * N := by
    rw [← sum_add_distrib, sum_congr rfl fun x _ => hsplit x, sum_const, nsmul_eq_mul]
  have h3 : (Sᶜ.card : ℝ) = 2 ^ N - S.card := by
    have := card_add_card_compl S
    simp only [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin] at this
    have h : (S.card : ℝ) + Sᶜ.card = 2 ^ N := by exact_mod_cast this
    linarith
  have h4 : 0 ≤ ∑ x ∈ Sᶜ, (degIn Sᶜ x : ℝ) := sum_nonneg fun _ _ => Nat.cast_nonneg _
  have h5 : ∑ x ∈ S, (degIn S x : ℝ) ≤ S.card * n := by
    rw [← nsmul_eq_mul, ← sum_const]
    exact sum_le_sum fun x hx => by exact_mod_cast hS x hx
  rw [h3] at h2
  rw [hcross] at h1
  linarith

lemma density_le_one (S : Finset (Cube N)) : (S.card : ℝ) / 2 ^ N ≤ 1 := by
  rw [div_le_one (by positivity)]
  have := card_le_univ S
  simp only [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin] at this
  exact_mod_cast this

/-- For `r = N / n ≥ 2`, twice the excess of a set of maximum degree at most `n` is at most
`r ^ (-r / 128)`. -/
theorem order_upper {S : Finset (Cube N)} {n : ℕ} (hS : MaxDeg S n) (hn : 1 ≤ n)
    (hnN : 2 * n ≤ N) :
    2 * ((S.card : ℝ) / 2 ^ N - 1 / 2) ≤ ((N : ℝ) / n) ^ (-((N : ℝ) / n) / 128) := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hN0 : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  set r : ℝ := (N : ℝ) / n with hr
  have hrn : r * n = N := by rw [hr]; field_simp
  have hr2 : 2 ≤ r := by rw [hr, le_div_iff₀ hn0]; exact_mod_cast hnN
  have hr0 : 0 < r := by linarith
  have h2N : (0 : ℝ) < 2 ^ N := by positivity
  have hp := density_le_one S
  rcases le_or_gt r 128 with h | h
  · have h1 := edge_count hS
    have h2 : 2 * ((S.card : ℝ) / 2 ^ N - 1 / 2) ≤ 1 / r := by
      rw [le_div_iff₀ hr0]
      refine le_of_mul_le_mul_right ?_ (mul_pos h2N hn0)
      calc 2 * ((S.card : ℝ) / 2 ^ N - 1 / 2) * r * (2 ^ N * n) =
            (2 * (S.card : ℝ) - 2 ^ N) * (r * n) := by field_simp
        _ ≤ S.card * n := by rw [hrn]; exact h1
        _ ≤ 1 * (2 ^ N * n) := by
            rw [one_mul]
            exact mul_le_mul_of_nonneg_right ((div_le_one h2N).1 hp) hn0.le
    refine h2.trans ?_
    rw [one_div, ← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
  · set J := N / (16 * n) with hJ
    have h1 : (N : ℝ) < (J + 1) * (16 * n) := by
      have : N < (J + 1) * (16 * n) := by
        rw [hJ, mul_comm]; exact Nat.lt_mul_div_succ N (by omega)
      exact_mod_cast this
    have h2 : r < 16 * (J + 1) := by
      rw [hr, div_lt_iff₀ hn0]; linarith
    have h3 : r / 32 ≤ J := by linarith
    have hJ1 : 1 ≤ J := by
      have : (0 : ℝ) < J := by linarith
      exact_mod_cast this
    have h4 := excess_upper_explicit hS hn hJ hJ1
    have h5 : (48 * J : ℝ) ^ (-(J : ℝ) / 2) ≤ r ^ (-r / 64) := by
      calc (48 * J : ℝ) ^ (-(J : ℝ) / 2) ≤ r ^ (-(J : ℝ) / 2) :=
            Real.rpow_le_rpow_of_nonpos hr0 (by linarith) (by linarith)
        _ ≤ _ := Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
    have h6 : r ^ (-r / 64) = r ^ (-r / 128) * r ^ (-r / 128) := by
      rw [← Real.rpow_add hr0]; congr 1; ring
    have h7 : r ^ (-r / 128) ≤ 1 / 8 := by
      calc r ^ (-r / 128) ≤ r ^ (-1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
        _ = 1 / r := by rw [Real.rpow_neg_one, one_div]
        _ ≤ _ := one_div_le_one_div_of_le (by norm_num) (by linarith)
    have h8 : 0 < r ^ (-r / 128) := Real.rpow_pos_of_pos hr0 _
    have h9 : 0 < (48 * J : ℝ) ^ (-(J : ℝ) / 2) := Real.rpow_pos_of_pos (by linarith) _
    have h10 : 4 * ((S.card : ℝ) / 2 ^ N) * (48 * J : ℝ) ^ (-(J : ℝ) / 2) ≤
        4 * r ^ (-r / 64) :=
      mul_le_mul (by linarith) h5 h9.le (by norm_num)
    rw [h6] at h10
    nlinarith

/-! ### The largest excess -/

open Classical in
/-- The largest number of vertices of a set of maximum degree at most `n` in the `N`-cube. -/
noncomputable def maxSize (N n : ℕ) : ℕ :=
  ((univ : Finset (Finset (Cube N))).filter fun S => MaxDeg S n).sup Finset.card

/-- `exc(N,n)`: the largest excess of a set of maximum degree at most `n` in the `N`-cube. -/
noncomputable def exc (N n : ℕ) : ℝ := (maxSize N n : ℝ) / 2 ^ N - 1 / 2

open Classical in
lemma card_le_maxSize {N n : ℕ} {S : Finset (Cube N)} (hS : MaxDeg S n) :
    S.card ≤ maxSize N n := by
  unfold maxSize
  exact Finset.le_sup (f := Finset.card) (mem_filter.2 ⟨mem_univ S, hS⟩)

open Classical in
lemma exists_maxSize (N n : ℕ) : ∃ S : Finset (Cube N), MaxDeg S n ∧ S.card = maxSize N n := by
  have hne : ((univ : Finset (Finset (Cube N))).filter fun S => MaxDeg S n).Nonempty :=
    ⟨∅, mem_filter.2 ⟨mem_univ _, fun x hx => absurd hx (Finset.notMem_empty x)⟩⟩
  obtain ⟨S, hS, h⟩ := Finset.exists_mem_eq_sup _ hne Finset.card
  exact ⟨S, (mem_filter.1 hS).2, h.symm⟩

/-- The excess of every set of maximum degree at most `n` is at most `exc N n`. -/
theorem excess_le_exc {N n : ℕ} {S : Finset (Cube N)} (hS : MaxDeg S n) :
    (S.card : ℝ) / 2 ^ N - 1 / 2 ≤ exc N n := by
  unfold exc
  have h : (S.card : ℝ) ≤ maxSize N n := by exact_mod_cast card_le_maxSize hS
  have h2 : (0 : ℝ) < 2 ^ N := by positivity
  linarith [div_le_div_of_nonneg_right h h2.le]

/-- Some set of maximum degree at most `n` has excess `exc N n`. -/
theorem exists_excess_eq_exc (N n : ℕ) :
    ∃ S : Finset (Cube N), MaxDeg S n ∧ (S.card : ℝ) / 2 ^ N - 1 / 2 = exc N n := by
  obtain ⟨S, hS, h⟩ := exists_maxSize N n
  exact ⟨S, hS, by unfold exc; rw [h]⟩

/-- Theorem A(a) for `exc`. -/
theorem exc_upper_explicit {N n J : ℕ} (hn : 1 ≤ n) (hJ : J = N / (16 * n)) (hJ1 : 1 ≤ J) :
    exc N n ≤ 4 * (1 / 2 + exc N n) * (48 * J : ℝ) ^ (-(J : ℝ) / 2) := by
  obtain ⟨S, hS, h⟩ := exists_excess_eq_exc N n
  have h1 := excess_upper_explicit hS hn hJ hJ1
  have e : (1 / 2 + ((S.card : ℝ) / 2 ^ N - 1 / 2)) = (S.card : ℝ) / 2 ^ N := by ring
  rw [← h, e]
  exact h1

/-- The upper bound of Theorem A for `exc`, with `c = 1 / 128`: for `r = N / n ≥ 2` we have
`2 exc(N,n) ≤ r ^ (-r / 128)`. -/
theorem exc_upper {N n : ℕ} (hn : 1 ≤ n) (hnN : 2 * n ≤ N) :
    2 * exc N n ≤ ((N : ℝ) / n) ^ (-((N : ℝ) / n) / 128) := by
  obtain ⟨S, hS, h⟩ := exists_excess_eq_exc N n
  rw [← h]
  exact order_upper hS hn hnN

/-! ### Boolean functions -/

/-- `-1` to the number of ones of `x` in `T`. -/
def chi (T : Finset (Fin N)) (x : Cube N) : ℝ := ∏ i ∈ T, if x i then -1 else 1

/-- The sensitivity of `f` at `x`: the number of coordinates whose change alters `f x`. -/
noncomputable def sens (f : Cube N → ℝ) (x : Cube N) : ℕ :=
  (univ.filter fun i => f (flipAt x i) ≠ f x).card

/-- The Fourier coefficient of `f` at `T`. -/
noncomputable def fourier (f : Cube N → ℝ) (T : Finset (Fin N)) : ℝ :=
  (∑ x, f x * chi T x) / 2 ^ N

lemma chi_eq (T : Finset (Fin N)) (x : Cube N) : chi T x = 1 ∨ chi T x = -1 := by
  unfold chi
  induction T using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [prod_insert ha]
    rcases ih with h | h <;> rw [h] <;> cases x a <;> simp

lemma chi_flipAt (x : Cube N) (i : Fin N) : chi univ (flipAt x i) = - chi univ x := by
  unfold chi
  rw [← mul_prod_erase _ _ (mem_univ i), ← mul_prod_erase _ _ (mem_univ i), flipAt_same]
  have : ∏ k ∈ univ.erase i, (if flipAt x i k then (-1 : ℝ) else 1) =
      ∏ k ∈ univ.erase i, (if x k then (-1 : ℝ) else 1) :=
    prod_congr rfl fun k hk => by rw [flipAt_ne _ (ne_of_mem_erase hk)]
  rw [this]
  cases x i <;> simp

open Classical in
/-- For `f` with values `1` and `-1` let `S` be the set of the points where `f` agrees with the
parity character. The degree of a point of `S` in `S` is the sensitivity of `f` at the point, the
same holds for the complement, and the top Fourier coefficient of `f` is twice the excess of `S`. -/
theorem sensitivity_degree {f : Cube N → ℝ} (hf : ∀ x, f x = 1 ∨ f x = -1)
    {S : Finset (Cube N)} (hS : S = univ.filter fun x => f x = chi univ x) :
    (∀ x ∈ S, degIn S x = sens f x) ∧ (∀ x ∈ Sᶜ, degIn Sᶜ x = sens f x) ∧
      fourier f univ = 2 * ((S.card : ℝ) / 2 ^ N - 1 / 2) := by
  have hmem : ∀ x, x ∈ S ↔ f x = chi univ x := fun x => by simp [hS]
  refine ⟨fun x hx => ?_, fun x hx => ?_, ?_⟩
  · unfold degIn sens
    congr 1
    refine filter_congr fun i _ => ?_
    have h1 := (hmem x).1 hx
    rw [hmem, chi_flipAt, ← h1]
    rcases hf x with h | h <;> rcases hf (flipAt x i) with h' | h' <;> rw [h, h'] <;> norm_num
  · unfold degIn sens
    congr 1
    refine filter_congr fun i _ => ?_
    have h1 : ¬ f x = chi univ x := fun h => (mem_compl.1 hx) ((hmem x).2 h)
    rw [mem_compl, hmem, chi_flipAt]
    rcases hf x with h | h <;> rcases hf (flipAt x i) with h' | h' <;>
      rcases chi_eq univ x with h'' | h'' <;> rw [h, h''] at h1 <;> rw [h, h', h''] <;>
      first | (norm_num at h1; done) | norm_num
  · have h1 : ∀ x, f x * chi univ x = 2 * (if x ∈ S then 1 else 0) - 1 := by
      intro x
      by_cases hx : x ∈ S
      · rw [if_pos hx, (hmem x).1 hx]
        rcases chi_eq univ x with h | h <;> rw [h] <;> norm_num
      · rw [if_neg hx]
        have h2 : ¬ f x = chi univ x := fun h => hx ((hmem x).2 h)
        rcases hf x with h | h <;> rcases chi_eq univ x with h' | h' <;> rw [h, h'] at h2 <;>
          rw [h, h'] <;> first | (norm_num at h2; done) | norm_num
    unfold fourier
    simp_rw [h1]
    rw [sum_sub_distrib, ← mul_sum]
    simp only [sum_boole, filter_mem_eq_inter, univ_inter, sum_const, card_univ, Fintype.card_fun,
      Fintype.card_bool, Fintype.card_fin, nsmul_eq_mul, mul_one, Nat.cast_pow, Nat.cast_ofNat]
    field_simp

/-- The bound on the top coefficient needs low sensitivity only where `f` agrees with the parity
character. -/
theorem top_coefficient {f : Cube N → ℝ} (hf : ∀ x, f x = 1 ∨ f x = -1) {s J : ℕ} (hs : 1 ≤ s)
    (h : ∀ x, f x = chi univ x → sens f x ≤ s) (hJ : J = N / (16 * s)) (hJ1 : 1 ≤ J) :
    fourier f univ ≤ 8 * (48 * J : ℝ) ^ (-(J : ℝ) / 2) := by
  classical
  obtain ⟨h1, -, h3⟩ := sensitivity_degree hf rfl
  set S := univ.filter fun x => f x = chi univ x with hS
  have hdeg : MaxDeg S s := fun x hx => by rw [h1 x hx]; exact h x (mem_filter.1 hx).2
  have h4 := excess_upper_explicit hdeg hs hJ hJ1
  have h5 : 0 ≤ (48 * J : ℝ) ^ (-(J : ℝ) / 2) := by positivity
  rw [h3]
  nlinarith [density_le_one S]

/-- The same for the weaker form of the bound. -/
theorem top_coefficient_order {f : Cube N → ℝ} (hf : ∀ x, f x = 1 ∨ f x = -1) {s : ℕ}
    (hs : 1 ≤ s) (h : ∀ x, f x = chi univ x → sens f x ≤ s) (hsN : 2 * s ≤ N) :
    fourier f univ ≤ ((N : ℝ) / s) ^ (-((N : ℝ) / s) / 128) := by
  classical
  obtain ⟨h1, -, h3⟩ := sensitivity_degree hf rfl
  set S := univ.filter fun x => f x = chi univ x with hS
  have hdeg : MaxDeg S s := fun x hx => by rw [h1 x hx]; exact h x (mem_filter.1 hx).2
  rw [h3]
  exact order_upper hdeg hs hsN

/-- Fixing the coordinates outside `T` reduces every coefficient to top coefficients. -/
lemma coefficient_of_top {f : Cube N → ℝ} (hf : ∀ x, f x = 1 ∨ f x = -1) {s : ℕ}
    (h : ∀ x, sens f x ≤ s) (T : Finset (Fin N)) {B : ℝ}
    (hB : ∀ g : Cube T.card → ℝ, (∀ u, g u = 1 ∨ g u = -1) → (∀ u, sens g u ≤ s) →
      fourier g univ ≤ B) : |fourier f T| ≤ B := by
  classical
  let e := T.equivFin
  let G : (Cube T.card × ({i // i ∉ T} → Bool)) ≃ Cube N :=
    (Equiv.prodCongr (Equiv.arrowCongr e.symm (Equiv.refl Bool)) (Equiv.refl _)).trans
      (Equiv.piEquivPiSubtypeProd (fun i => i ∈ T) (fun _ => Bool)).symm
  have hG1 : ∀ u w i (hi : i ∈ T), G (u, w) i = u (e ⟨i, hi⟩) := by
    intro u w i hi
    simp [G, Equiv.piEquivPiSubtypeProd, hi, Equiv.arrowCongr]
  have hG2 : ∀ u w i (hi : i ∉ T), G (u, w) i = w ⟨i, hi⟩ := by
    intro u w i hi
    simp [G, Equiv.piEquivPiSubtypeProd, hi]
  have hflip : ∀ u w k, flipAt (G (u, w)) (e.symm k : Fin N) = G (flipAt u k, w) := by
    intro u w k
    funext i
    by_cases hi : i ∈ T
    · rw [hG1 _ _ _ hi]
      by_cases hk : i = (e.symm k : Fin N)
      · subst hk
        rw [flipAt_same, hG1 _ _ _ (e.symm k).2]
        simp [flipAt_same]
      · have hk' : e ⟨i, hi⟩ ≠ k := by
          rintro rfl; exact hk (by simp)
        rw [flipAt_ne _ hk, flipAt_ne _ hk', hG1 _ _ _ hi]
    · have hk : i ≠ (e.symm k : Fin N) := by rintro rfl; exact hi (e.symm k).2
      rw [flipAt_ne _ hk, hG2 _ _ _ hi, hG2 _ _ _ hi]
  have hchi : ∀ u w, chi T (G (u, w)) = chi univ u := by
    intro u w
    unfold chi
    rw [← prod_coe_sort T, ← Equiv.prod_comp e]
    exact prod_congr rfl fun i _ => by rw [hG1 _ _ _ i.2]
  have hsens : ∀ w u, sens (fun u => f (G (u, w))) u ≤ s := by
    intro w u
    refine le_trans ?_ (h (G (u, w)))
    unfold sens
    refine card_le_card_of_injOn (fun k => (e.symm k : Fin N)) ?_ ?_
    · intro k hk
      have := (mem_filter.1 (mem_coe.1 hk)).2
      refine mem_coe.2 (mem_filter.2 ⟨mem_univ _, ?_⟩)
      rwa [hflip]
    · intro k _ l _ hkl
      exact e.symm.injective (Subtype.ext hkl)
  have h2T : (0 : ℝ) < 2 ^ T.card := by positivity
  have hw : ∀ w, |∑ u, f (G (u, w)) * chi univ u| ≤ 2 ^ T.card * B := by
    intro w
    have h1 := hB (fun u => f (G (u, w))) (fun u => hf _) (hsens w)
    have h2 := hB (fun u => - f (G (u, w)))
      (fun u => by rcases hf (G (u, w)) with h | h <;> rw [h] <;> norm_num)
      (fun u => by
        refine le_trans (le_of_eq ?_) (hsens w u)
        unfold sens; simp only [ne_eq, neg_inj])
    unfold fourier at h1 h2
    rw [div_le_iff₀ h2T] at h1 h2
    simp only [neg_mul, sum_neg_distrib] at h2
    rw [abs_le]
    constructor <;> linarith
  have hsum : ∑ x, f x * chi T x = ∑ w, ∑ u, f (G (u, w)) * chi univ u := by
    rw [← Equiv.sum_comp G, Fintype.sum_prod_type_right]
    exact sum_congr rfl fun w _ => sum_congr rfl fun u _ => by rw [hchi]
  have hcard : (2 : ℝ) ^ T.card * Fintype.card ({i // i ∉ T} → Bool) = 2 ^ N := by
    have := Fintype.card_congr G
    rw [Fintype.card_prod] at this
    simp only [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin] at this ⊢
    exact_mod_cast this
  unfold fourier
  rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ N), div_le_iff₀ (by positivity), hsum]
  calc |∑ w, ∑ u, f (G (u, w)) * chi univ u| ≤ ∑ w, |∑ u, f (G (u, w)) * chi univ u| :=
        abs_sum_le_sum_abs _ _
    _ ≤ ∑ _w : ({i // i ∉ T} → Bool), 2 ^ T.card * B := sum_le_sum fun w _ => hw w
    _ = B * 2 ^ N := by
        rw [sum_const, card_univ, nsmul_eq_mul, ← hcard]; ring

/-- If `f` has sensitivity at most `s` everywhere and `J = ⌊|T| / (16 s)⌋ ≥ 1`, then the coefficient
of `f` at `T` is at most `8 (48 J) ^ (-J / 2)` in absolute value. -/
theorem coefficient_bound {f : Cube N → ℝ} (hf : ∀ x, f x = 1 ∨ f x = -1) {s J : ℕ} (hs : 1 ≤ s)
    (h : ∀ x, sens f x ≤ s) (T : Finset (Fin N)) (hJ : J = T.card / (16 * s)) (hJ1 : 1 ≤ J) :
    |fourier f T| ≤ 8 * (48 * J : ℝ) ^ (-(J : ℝ) / 2) :=
  coefficient_of_top hf h T fun _ hg hgs => top_coefficient hg hs (fun u _ => hgs u) hJ hJ1

/-- If `f` has sensitivity at most `s` everywhere and `|T| ≥ 2 s`, then the coefficient of `f` at
`T` is at most `(|T| / s) ^ (-|T| / (128 s))` in absolute value. -/
theorem coefficient_order {f : Cube N → ℝ} (hf : ∀ x, f x = 1 ∨ f x = -1) {s : ℕ} (hs : 1 ≤ s)
    (h : ∀ x, sens f x ≤ s) (T : Finset (Fin N)) (hT : 2 * s ≤ T.card) :
    |fourier f T| ≤ ((T.card : ℝ) / s) ^ (-((T.card : ℝ) / s) / 128) :=
  coefficient_of_top hf h T fun _ hg hgs => top_coefficient_order hg hs (fun u _ => hgs u) hT

end Hypercube

#print axioms Hypercube.localisation
#print axioms Hypercube.finrank_eigen
#print axioms Hypercube.finrank_eigen_neg
#print axioms Hypercube.nrm_signed
#print axioms Hypercube.excess_upper
#print axioms Hypercube.excess_le_exc
#print axioms Hypercube.exists_excess_eq_exc
#print axioms Hypercube.exc_upper_explicit
#print axioms Hypercube.exc_upper
#print axioms Hypercube.excess_upper_explicit
#print axioms Hypercube.order_upper
#print axioms Hypercube.sensitivity_degree
#print axioms Hypercube.top_coefficient
#print axioms Hypercube.top_coefficient_order
#print axioms Hypercube.coefficient_bound
#print axioms Hypercube.coefficient_order
