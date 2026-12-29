import Mathlib

/-!
The definition of the degree by coordinates agrees with the degree in the hypercube graph, and the
signed matrix has the absolute values of the adjacency matrix of this graph.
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

/-- The hypercube graph: two points are adjacent if they differ in exactly one coordinate. -/
def cubeGraph (N : ℕ) : SimpleGraph (Cube N) where
  Adj x y := hammingDist x y = 1
  symm := ⟨fun x y h => by rwa [hammingDist_comm]⟩
  loopless := ⟨by intro x h; simp at h⟩

variable {N : ℕ}

lemma flipAt_same (x : Cube N) (i : Fin N) : flipAt x i i = !x i := by simp [flipAt]

lemma flipAt_ne (x : Cube N) {i k : Fin N} (h : k ≠ i) : flipAt x i k = x k := by
  simp [flipAt, h]

lemma flipAt_injective (x : Cube N) : Function.Injective (flipAt x) := by
  intro i j h
  by_contra hij
  have := congrFun h i
  rw [flipAt_same, flipAt_ne _ hij] at this
  cases hx : x i <;> simp [hx] at this

lemma adj_iff (x y : Cube N) : (cubeGraph N).Adj x y ↔ ∃ i, y = flipAt x i := by
  change (univ.filter fun i => x i ≠ y i).card = 1 ↔ _
  rw [card_eq_one]
  refine exists_congr fun i => ⟨fun h => ?_, fun h => ?_⟩
  · funext k
    have hk : k ∈ univ.filter (fun i => x i ≠ y i) ↔ k ∈ ({i} : Finset (Fin N)) := by rw [h]
    simp only [mem_filter, mem_univ, true_and, mem_singleton] at hk
    by_cases hki : k = i
    · subst hki
      have := hk.2 rfl
      rw [flipAt_same]
      cases hx : x k <;> cases hy : y k <;> simp_all
    · rw [flipAt_ne _ hki]
      by_contra hne
      exact hki (hk.1 (Ne.symm hne))
  · subst h
    ext k
    simp only [mem_filter, mem_univ, true_and, mem_singleton]
    by_cases hki : k = i
    · subst hki; rw [flipAt_same]; cases x k <;> simp
    · rw [flipAt_ne _ hki]; simp [hki]

open Classical in
/-- `degIn S x` is the number of the points of `S` that are adjacent to `x` in the cube. -/
theorem degIn_eq (S : Finset (Cube N)) (x : Cube N) :
    degIn S x = (S.filter fun y => (cubeGraph N).Adj x y).card := by
  unfold degIn
  refine card_bij (fun i _ => flipAt x i) ?_ ?_ ?_
  · intro i hi
    exact mem_filter.2 ⟨(mem_filter.1 hi).2, (adj_iff _ _).2 ⟨i, rfl⟩⟩
  · intro i _ j _ h; exact flipAt_injective x h
  · intro y hy
    obtain ⟨i, rfl⟩ := (adj_iff _ _).1 (mem_filter.1 hy).2
    exact ⟨i, by simpa using (mem_filter.1 hy).1, rfl⟩

open Classical in
/-- `MaxDeg S n` says that every vertex of the subgraph induced by `S` has degree at most `n`. -/
theorem maxDeg_iff (S : Finset (Cube N)) (n : ℕ) :
    MaxDeg S n ↔ ∀ v : (S : Set (Cube N)), ((cubeGraph N).induce (S : Set (Cube N))).degree v ≤ n := by
  have h : ∀ v : (S : Set (Cube N)),
      ((cubeGraph N).induce (S : Set (Cube N))).degree v = degIn S v := by
    intro v
    rw [degIn_eq, ← SimpleGraph.card_neighborFinset_eq_degree]
    refine card_bij (fun w _ => (w : Cube N)) ?_ ?_ ?_
    · intro w hw
      have := (SimpleGraph.mem_neighborFinset _ _ _).1 hw
      exact mem_filter.2 ⟨mem_coe.1 w.2, this⟩
    · intro w _ w' _ h; exact Subtype.ext h
    · intro y hy
      refine ⟨⟨y, mem_coe.2 (mem_filter.1 hy).1⟩, ?_, rfl⟩
      exact (SimpleGraph.mem_neighborFinset _ _ _).2 (mem_filter.1 hy).2
  constructor
  · intro hS v; rw [h]; exact hS v (mem_coe.1 v.2)
  · intro hS x hx
    have := hS ⟨x, mem_coe.2 hx⟩
    rwa [h] at this

lemma abs_sgn (i : Fin N) (x : Cube N) : |sgn i x| = 1 := by
  unfold sgn
  rw [abs_prod]
  refine prod_eq_one fun k _ => ?_
  split_ifs <;> simp

open Classical in
/-- The signed matrix is the adjacency matrix of the cube up to signs. -/
theorem abs_signed (x y : Cube N) :
    |signed univ x y| = if (cubeGraph N).Adj x y then 1 else 0 := by
  unfold signed
  rw [Matrix.sum_apply]
  by_cases h : (cubeGraph N).Adj x y
  · obtain ⟨i, rfl⟩ := (adj_iff _ _).1 h
    rw [if_pos h, sum_eq_single i]
    · unfold dirMat; rw [if_pos rfl, abs_sgn]
    · intro j _ hj
      unfold dirMat
      rw [if_neg fun e => hj (flipAt_injective x e).symm]
    · simp
  · rw [if_neg h, sum_eq_zero, abs_zero]
    intro i _
    unfold dirMat
    rw [if_neg fun e => h ((adj_iff _ _).2 ⟨i, e⟩)]

end Hypercube

#print axioms Hypercube.degIn_eq
#print axioms Hypercube.maxDeg_iff
#print axioms Hypercube.abs_signed
