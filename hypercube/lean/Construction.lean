import Mathlib

/-!
Sets of slightly more than half of the vertices of the hypercube that have low maximum degree
together with their complements: unions of cosets of shortened extended Hamming codes in the blocks,
a disjunction over the blocks, and the parity.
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

/-- `1` if `x` has an even number of ones, and `-1` otherwise. -/
def par {ι : Type*} [Fintype ι] (x : ι → Bool) : ℝ := ∏ i, if x i then -1 else 1

section basic

variable {ι : Type*} [DecidableEq ι]

lemma flipAt_same (x : ι → Bool) (i : ι) : flipAt x i i = !x i := by simp [flipAt]

lemma flipAt_ne (x : ι → Bool) {i k : ι} (h : k ≠ i) : flipAt x i k = x k := by
  simp [flipAt, h]

variable [Fintype ι]

lemma par_flipAt (x : ι → Bool) (i : ι) : par (flipAt x i) = - par x := by
  unfold par
  rw [← mul_prod_erase _ _ (mem_univ i), ← mul_prod_erase _ _ (mem_univ i), flipAt_same]
  have : ∏ k ∈ univ.erase i, (if flipAt x i k then (-1 : ℝ) else 1) =
      ∏ k ∈ univ.erase i, (if x k then (-1 : ℝ) else 1) :=
    prod_congr rfl fun k hk => by rw [flipAt_ne _ (ne_of_mem_erase hk)]
  rw [this]
  cases x i <;> simp

omit [DecidableEq ι] in
lemma par_eq (x : ι → Bool) : par x = 1 ∨ par x = -1 := by
  classical
  unfold par
  induction (univ : Finset ι) using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [prod_insert ha]
    rcases ih with h | h <;> rw [h] <;> cases x a <;> simp

lemma sum_par [Nonempty ι] : ∑ x : ι → Bool, par x = 0 := by
  obtain ⟨i⟩ := ‹Nonempty ι›
  have h : ∑ x : ι → Bool, par (flipAt x i) = ∑ x : ι → Bool, par x := by
    refine Function.Bijective.sum_comp (e := fun x => flipAt x i) ?_ par
    refine Function.Involutive.bijective fun x => ?_
    funext k
    by_cases h : k = i
    · subst h; simp [flipAt_same]
    · simp [flipAt_ne _ h]
  simp_rw [par_flipAt] at h
  rw [sum_neg_distrib] at h
  linarith

end basic

/-! ### The Boolean step -/

section step

variable {m : ℕ} {K : Fin m → ℕ}

/-- The block with number `j` of a point. -/
def block (x : (Σ j, Fin (K j)) → Bool) (j : Fin m) : Fin (K j) → Bool := fun i => x ⟨j, i⟩

lemma block_flipAt_same (x : (Σ j, Fin (K j)) → Bool) (j : Fin m) (i : Fin (K j)) :
    block (flipAt x ⟨j, i⟩) j = flipAt (block x j) i := by
  funext k
  by_cases h : k = i
  · subst h; simp [block, flipAt_same]
  · rw [flipAt_ne _ h, block, flipAt_ne]
    · rfl
    · simpa using h

lemma block_flipAt_ne (x : (Σ j, Fin (K j)) → Bool) {j j' : Fin m} (i : Fin (K j)) (h : j' ≠ j) :
    block (flipAt x ⟨j, i⟩) j' = block x j' := by
  funext k
  rw [block, flipAt_ne]
  · rfl
  · intro e; exact h (congrArg Sigma.fst e)

lemma par_block (x : (Σ j, Fin (K j)) → Bool) : par x = ∏ j, par (block x j) := by
  unfold par block
  rw [Fintype.prod_sigma]

lemma sum_prod_block (f : ∀ j, (Fin (K j) → Bool) → ℝ) :
    ∑ x : (Σ j, Fin (K j)) → Bool, ∏ j, f j (block x j) = ∏ j, ∑ u, f j u := by
  rw [Finset.prod_univ_sum, Fintype.piFinset_univ]
  exact Fintype.sum_equiv (Equiv.piCurry fun _ _ => Bool) _ _ fun x => rfl

open Classical in
/-- `-1` if no block of `x` lies in its piece, and `1` otherwise. -/
noncomputable def pieceSign (P : ∀ j, Finset (Fin (K j) → Bool)) (x : (Σ j, Fin (K j)) → Bool) :
    ℝ := if ∀ j, block x j ∉ P j then -1 else 1

lemma class_degree (P : ∀ j, Finset (Fin (K j) → Bool)) {b n : ℕ}
    (hnbr : ∀ j u, degIn (P j) u ≤ b) (hb : m * b ≤ n) (hK : ∀ j, K j ≤ n)
    (x : (Σ j, Fin (K j)) → Bool) :
    (univ.filter fun i => par (flipAt x i) * pieceSign P (flipAt x i) =
      par x * pieceSign P x).card ≤ n := by
  classical
  have hdiff : ∀ i, par (flipAt x i) * pieceSign P (flipAt x i) = par x * pieceSign P x →
      pieceSign P (flipAt x i) = - pieceSign P x := by
    intro i h
    rw [par_flipAt] at h
    rcases par_eq x with h1 | h1 <;> rw [h1] at h <;> linarith
  by_cases hx : ∀ j, block x j ∉ P j
  · refine le_trans (card_le_card (t := univ.sigma fun j =>
      univ.filter fun i => flipAt (block x j) i ∈ P j) ?_) ?_
    · rintro ⟨j, i⟩ hi
      have h := hdiff _ (mem_filter.1 hi).2
      simp only [mem_sigma, mem_univ, true_and, mem_filter]
      by_contra hcon
      have : ∀ j', block (flipAt x ⟨j, i⟩) j' ∉ P j' := by
        intro j'
        by_cases hj : j' = j
        · subst hj; rwa [block_flipAt_same]
        · rw [block_flipAt_ne _ _ hj]; exact hx j'
      rw [pieceSign, pieceSign, if_pos this, if_pos hx] at h
      norm_num at h
    · rw [card_sigma]
      calc ∑ j, (univ.filter fun i => flipAt (block x j) i ∈ P j).card
          ≤ ∑ _j : Fin m, b := sum_le_sum fun j _ => hnbr j (block x j)
        _ = m * b := by simp
        _ ≤ n := hb
  · have hx' := hx
    push Not at hx'
    obtain ⟨j, hj⟩ := hx'
    refine le_trans (card_le_card (t := univ.image fun i : Fin (K j) =>
      (⟨j, i⟩ : Σ j, Fin (K j))) ?_) ?_
    · rintro ⟨j', i⟩ hi
      have h := hdiff _ (mem_filter.1 hi).2
      by_cases hjj : j = j'
      · subst hjj; simp
      · exfalso
        have : ¬ ∀ k, block (flipAt x ⟨j', i⟩) k ∉ P k := by
          intro hall
          refine hall j ?_
          rwa [block_flipAt_ne _ _ hjj]
        rw [pieceSign, pieceSign, if_neg this, if_neg hx] at h
        norm_num at h
    · exact card_image_le.trans (by simpa using hK j)

/-- From pieces of even points in the blocks such that every point of a block has at most `b`
neighbours in the piece, a set is built that has maximum degree at most `n` together with its
complement, and whose size exceeds one half by the product of the sizes of the pieces. -/
theorem boolean_step (hm : 1 ≤ m) (P : ∀ j, Finset (Fin (K j) → Bool)) {b n : ℕ}
    (hK1 : ∀ j, 1 ≤ K j) (heven : ∀ j, ∀ u ∈ P j, par u = 1)
    (hnbr : ∀ j u, degIn (P j) u ≤ b) (hb : m * b ≤ n) (hK : ∀ j, K j ≤ n) :
    ∃ S : Finset ((Σ j, Fin (K j)) → Bool), MaxDeg S n ∧ MaxDeg Sᶜ n ∧
      (S.card : ℝ) = 2 ^ (∑ j, K j) / 2 + ∏ j, ((P j).card : ℝ) := by
  classical
  set g : ((Σ j, Fin (K j)) → Bool) → ℝ := fun x => par x * pieceSign P x with hg
  have hgval : ∀ x, g x = 1 ∨ g x = -1 := by
    intro x
    rcases par_eq x with h | h <;> simp only [hg, h, pieceSign] <;> split_ifs <;> norm_num
  have hdeg : ∀ c : ℝ, MaxDeg (univ.filter fun x => g x = c) n := by
    intro c x hx
    have hc : g x = c := by simpa using hx
    refine le_trans (card_le_card ?_) (class_degree P hnbr hb hK x)
    intro i hi
    simp only [mem_filter, mem_univ, true_and] at hi ⊢
    exact hi.trans hc.symm
  have hcompl : ∀ c : ℝ, c = 1 ∨ c = -1 →
      (univ.filter fun x => g x = c)ᶜ = univ.filter fun x => g x = -c := by
    intro c hc
    ext x
    simp only [mem_compl, mem_filter, mem_univ, true_and]
    rcases hc with rfl | rfl <;> rcases hgval x with h | h <;> rw [h] <;> norm_num
  have : Nonempty (Σ j, Fin (K j)) := ⟨⟨⟨0, hm⟩, ⟨0, hK1 _⟩⟩⟩
  have hsum : ∑ x, g x = -2 * ∏ j, (-((P j).card : ℝ)) := by
    have h1 : ∀ x, g x = par x - 2 * ∏ j, (if block x j ∉ P j then par (block x j) else 0) := by
      intro x
      by_cases hx : ∀ j, block x j ∉ P j
      · have : ∏ j, (if block x j ∉ P j then par (block x j) else 0) = par x := by
          rw [par_block]; exact prod_congr rfl fun j _ => if_pos (hx j)
        rw [this]; simp only [hg, pieceSign, if_pos hx]; ring
      · have hx' := hx
        push Not at hx'
        obtain ⟨j, hj⟩ := hx'
        rw [prod_eq_zero (mem_univ j) (by simp [hj])]
        simp only [hg, pieceSign, if_neg hx]; ring
    simp_rw [h1]
    rw [sum_sub_distrib, sum_par, ← mul_sum,
      sum_prod_block (fun j u => if u ∉ P j then par u else 0)]
    have h2 : ∀ j, ∑ u, (if u ∉ P j then par u else 0) = -((P j).card : ℝ) := by
      intro j
      have : Nonempty (Fin (K j)) := ⟨⟨0, hK1 j⟩⟩
      have : ∀ u, (if u ∉ P j then par u else 0) = par u - if u ∈ P j then 1 else 0 := by
        intro u
        by_cases hu : u ∈ P j
        · simp [hu, heven j u hu]
        · simp [hu]
      simp_rw [this]
      rw [sum_sub_distrib, sum_par]; simp
    simp_rw [h2]; ring
  have hcard : ∀ c : ℝ, c = 1 ∨ c = -1 →
      ((univ.filter fun x => g x = c).card : ℝ) = 2 ^ (∑ j, K j) / 2 + c * (∑ x, g x) / 2 := by
    intro c hc
    have h1 : ∀ x, (if g x = c then (1 : ℝ) else 0) = 1 / 2 + c * g x / 2 := by
      intro x
      rcases hc with rfl | rfl <;> rcases hgval x with h | h <;> rw [h] <;> norm_num
    have h2 : ((univ.filter fun x => g x = c).card : ℝ) = ∑ x, (if g x = c then (1 : ℝ) else 0) := by
      simp
    rw [h2]
    simp_rw [h1]
    rw [sum_add_distrib, ← sum_div, ← sum_div, ← mul_sum]
    simp [Fintype.card_sigma]
  have hsign : ∏ j, (-((P j).card : ℝ)) = ∏ j, ((P j).card : ℝ) ∨
      ∏ j, (-((P j).card : ℝ)) = -∏ j, ((P j).card : ℝ) := by
    have : ∏ j, (-((P j).card : ℝ)) = (-1) ^ m * ∏ j, ((P j).card : ℝ) := by
      rw [prod_neg]; simp
    rw [this]
    rcases neg_one_pow_eq_or ℝ m with h | h <;> rw [h] <;> simp
  rcases hsign with h | h
  · refine ⟨univ.filter fun x => g x = -1, hdeg _, ?_, ?_⟩
    · rw [hcompl _ (Or.inr rfl)]; exact hdeg _
    · rw [hcard _ (Or.inr rfl), hsum, h]; ring
  · refine ⟨univ.filter fun x => g x = 1, hdeg _, ?_, ?_⟩
    · rw [hcompl _ (Or.inl rfl)]; exact hdeg _
    · rw [hcard _ (Or.inl rfl), hsum, h]; ring

end step

/-! ### The pieces -/

/-- Bits as elements of the field with two elements. -/
def bit : Bool ≃ ZMod 2 where
  toFun b := if b then 1 else 0
  invFun z := decide (z = 1)
  left_inv := by decide
  right_inv := by decide

lemma prod_sign_eq {ι : Type*} [DecidableEq ι] (u : ι → Bool) (s : Finset ι) :
    ∏ i ∈ s, (if u i then (-1 : ℝ) else 1) = if ∑ i ∈ s, bit (u i) = 0 then 1 else -1 := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [prod_insert ha, sum_insert ha, ih]
    have h2 : ∀ z : ZMod 2, z = 0 ∨ z = 1 := by decide
    have e1 : bit true = 1 := rfl
    have e0 : bit false = 0 := rfl
    have e2 : (1 : ZMod 2) + 1 = 0 := by decide
    rcases h2 (∑ i ∈ s, bit (u i)) with h | h <;> rw [h] <;> cases u a <;> simp [e1, e0, e2]

/-- A union of `b` cosets of a shortened extended Hamming code of length `K`. -/
theorem exists_piece {K a b : ℕ} (h1 : a + 1 ≤ K) (h2 : K ≤ 2 ^ a) (hb : b ≤ 2 ^ a) :
    ∃ P : Finset (Fin K → Bool), (∀ u ∈ P, par u = 1) ∧ (∀ u, degIn P u ≤ b) ∧
      P.card * 2 ^ (a + 1) = b * 2 ^ K := by
  classical
  have hV : Fintype.card (Fin a → ZMod 2) = 2 ^ a := by simp [ZMod.card]
  obtain ⟨T, hT0, hT⟩ : ∃ T : Finset (Fin a → ZMod 2),
      insert 0 (univ.image fun k : Fin a => (Pi.single k 1 : Fin a → ZMod 2)) ⊆ T ∧
        T.card = K := by
    have h : (insert 0 (univ.image fun k : Fin a => (Pi.single k 1 : Fin a → ZMod 2))).card ≤
        K := by
      refine (card_insert_le _ _).trans ?_
      have := card_image_le (s := (univ : Finset (Fin a)))
        (f := fun k : Fin a => (Pi.single k 1 : Fin a → ZMod 2))
      simp only [card_univ, Fintype.card_fin] at this
      omega
    obtain ⟨T, h3, -, h4⟩ := Finset.exists_subsuperset_card_eq (subset_univ _) h
      (by rw [card_univ, hV]; exact h2)
    exact ⟨T, h3, h4⟩
  let e := (T.equivFinOfCardEq hT).symm
  let h : Fin K → (Fin a → ZMod 2) := fun i => (e i : Fin a → ZMod 2)
  have hinj : Function.Injective h := fun i j hij => e.injective (Subtype.ext hij)
  have hrange : ∀ v ∈ T, ∃ i, h i = v := fun v hv => ⟨e.symm ⟨v, hv⟩, by simp [h]⟩
  let w : Fin K → ZMod 2 × (Fin a → ZMod 2) := fun i => (1, h i)
  let φ : (Fin K → ZMod 2) →ₗ[ZMod 2] ZMod 2 × (Fin a → ZMod 2) :=
    Fintype.linearCombination (ZMod 2) w
  have hφ : ∀ u, φ u = ∑ i, u i • w i := fun u => Fintype.linearCombination_apply _ _ _
  have hsurj : Function.Surjective φ := by
    rw [← LinearMap.range_eq_top, eq_top_iff]
    have hw : ∀ i, w i ∈ LinearMap.range φ := fun i =>
      ⟨Pi.single i 1, by rw [hφ]; simp [Pi.single_apply, ite_smul]⟩
    rintro ⟨c, v⟩ -
    obtain ⟨i0, hi0⟩ := hrange 0 (hT0 (by simp))
    have hk : ∀ k : Fin a, ∃ i, h i = Pi.single k 1 := fun k => hrange _ (hT0 (by simp))
    choose ik hik using hk
    have : ((c, v) : ZMod 2 × (Fin a → ZMod 2)) = (c - ∑ k, v k) • w i0 + ∑ k, v k • w (ik k) := by
      refine Prod.ext ?_ ?_
      · simp [w, Prod.fst_sum]
      · simp only [w, Prod.snd_add, Prod.smul_snd, Prod.snd_sum, hi0, hik, smul_zero, zero_add]
        funext l
        simp [Finset.sum_apply, Pi.single_apply]
    rw [this]
    exact add_mem (Submodule.smul_mem _ _ (hw _))
      (Submodule.sum_mem _ fun k _ => Submodule.smul_mem _ _ (hw _))
  let β : (Fin K → Bool) ≃ (Fin K → ZMod 2) := Equiv.piCongrRight fun _ => bit
  have hβ : ∀ u i, β u i = bit (u i) := fun u i => rfl
  have hflip : ∀ u i, φ (β (flipAt u i)) = φ (β u) + w i := by
    intro u i
    have : β (flipAt u i) = β u + Pi.single i 1 := by
      funext k
      rw [Pi.add_apply, hβ, hβ]
      by_cases hki : k = i
      · subst hki
        rw [flipAt_same, Pi.single_eq_same]
        cases u k <;> decide
      · rw [flipAt_ne _ hki, Pi.single_eq_of_ne hki, add_zero]
    rw [this, map_add]
    congr 1
    rw [hφ]; simp [Pi.single_apply, ite_smul]
  obtain ⟨Γ, -, hΓ⟩ := Finset.exists_subset_card_eq
    (s := (univ : Finset (Fin a → ZMod 2))) (n := b) (by rw [card_univ, hV]; exact hb)
  refine ⟨univ.filter fun u => (φ (β u)).1 = 0 ∧ (φ (β u)).2 ∈ Γ, ?_, ?_, ?_⟩
  · intro u hu
    have hu1 := (mem_filter.1 hu).2.1
    rw [hφ, Prod.fst_sum] at hu1
    unfold par
    rw [prod_sign_eq, if_pos]
    simpa [w, hβ] using hu1
  · intro u
    rw [← hΓ]
    refine card_le_card_of_injOn (fun i => (φ (β (flipAt u i))).2) ?_ ?_
    · intro i hi
      have := (mem_filter.1 (mem_coe.1 hi)).2
      exact (mem_filter.1 this).2.2
    · intro i _ j _ hij
      simp only [hflip, Prod.snd_add] at hij
      exact hinj (add_left_cancel hij)
  · set c := (univ.filter fun g : Fin K → ZMod 2 => φ g = 0).card with hc
    have hfib : ∀ y, (univ.filter fun g : Fin K → ZMod 2 => φ g = y).card = c := by
      intro y
      exact AddMonoidHom.card_fiber_eq_of_mem_range φ.toAddMonoidHom (hsurj y) (hsurj 0)
    have hall : 2 ^ K = 2 ^ (a + 1) * c := by
      have := card_eq_sum_card_fiberwise (f := φ) (s := (univ : Finset (Fin K → ZMod 2)))
        (t := univ) (fun _ _ => by simp)
      simp_rw [hfib] at this
      rw [sum_const, card_univ, card_univ, Fintype.card_prod, hV] at this
      simp only [Fintype.card_fun, ZMod.card, Fintype.card_fin, smul_eq_mul] at this
      rw [this, pow_succ]; ring
    have hP : (univ.filter fun u => (φ (β u)).1 = 0 ∧ (φ (β u)).2 ∈ Γ).card = b * c := by
      have h3 : (univ.filter fun u => (φ (β u)).1 = 0 ∧ (φ (β u)).2 ∈ Γ).card =
          (univ.filter fun g => (φ g).1 = 0 ∧ (φ g).2 ∈ Γ).card := by
        refine card_bij (fun u _ => β u) ?_ ?_ ?_
        · intro u hu; simpa using hu
        · intro u _ u' _ huu; exact β.injective huu
        · intro g hg; exact ⟨β.symm g, by simpa using hg, by simp⟩
      rw [h3, card_eq_sum_card_fiberwise (f := fun g => (φ g).2) (t := Γ)
        (fun g hg => by simpa using (mem_filter.1 (mem_coe.1 hg)).2.2), ← hΓ, ← smul_eq_mul,
        ← sum_const]
      refine sum_congr rfl fun γ hγ => ?_
      rw [← hfib (0, γ), filter_filter]
      congr 1
      ext g
      simp only [mem_filter, mem_univ, true_and, Prod.ext_iff]
      constructor
      · rintro ⟨⟨h1, -⟩, h2⟩; exact ⟨h1, h2⟩
      · rintro ⟨h1, h2⟩; exact ⟨⟨h1, h2 ▸ hγ⟩, h2⟩
    rw [hP, hall]; ring

/-! ### The sets in the cube -/

lemma transport {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] (e : ι ≃ κ)
    {n : ℕ} (S : Finset (ι → Bool)) (h : MaxDeg S n) (h' : MaxDeg Sᶜ n) :
    ∃ S' : Finset (κ → Bool), MaxDeg S' n ∧ MaxDeg S'ᶜ n ∧ S'.card = S.card := by
  classical
  have hflip : ∀ (x : κ → Bool) (i : ι), (flipAt x (e i)) ∘ e = flipAt (x ∘ e) i := by
    intro x i
    funext k
    by_cases hk : k = i
    · subst hk; simp [flipAt_same]
    · rw [flipAt_ne _ hk, Function.comp, flipAt_ne _ (fun h => hk (e.injective h))]; rfl
  have key : ∀ S : Finset (ι → Bool), MaxDeg S n →
      MaxDeg (univ.filter fun x : κ → Bool => x ∘ e ∈ S) n := by
    intro S h x hx
    refine le_trans (le_of_eq ?_) (h (x ∘ e) (by simpa using hx))
    refine (card_bij (fun i _ => e i) ?_ ?_ ?_).symm
    · intro i hi
      simp only [mem_filter, mem_univ, true_and] at hi ⊢
      rwa [hflip]
    · intro i _ j _ hij; exact e.injective hij
    · intro k hk
      refine ⟨e.symm k, ?_, by simp⟩
      simp only [mem_filter, mem_univ, true_and] at hk ⊢
      rw [← hflip]; simpa using hk
  refine ⟨univ.filter fun x : κ → Bool => x ∘ e ∈ S, key S h, ?_, ?_⟩
  · have : (univ.filter fun x : κ → Bool => x ∘ e ∈ S)ᶜ =
        univ.filter fun x : κ → Bool => x ∘ e ∈ Sᶜ := by ext x; simp
    rw [this]; exact key _ h'
  · refine card_bij (fun x _ => x ∘ e) ?_ ?_ ?_
    · intro x hx; simpa using hx
    · intro x _ y _ hxy
      funext k
      have := congrFun hxy (e.symm k)
      simpa using this
    · intro y hy
      refine ⟨y ∘ e.symm, ?_, ?_⟩
      · have : (y ∘ e.symm) ∘ e = y := by funext k; simp
        simpa [this] using hy
      · funext k; simp

/-- The construction with blocks of given sizes `K j` and exponents `a j`. -/
theorem construction_blocks {N m b n : ℕ} (hm : 1 ≤ m) (K a : Fin m → ℕ) (hN : ∑ j, K j = N)
    (h1 : ∀ j, a j + 1 ≤ K j) (h2 : ∀ j, K j ≤ 2 ^ a j) (hb : ∀ j, b ≤ 2 ^ a j)
    (hmb : m * b ≤ n) (hK : ∀ j, K j ≤ n) :
    ∃ S : Finset (Cube N), MaxDeg S n ∧ MaxDeg Sᶜ n ∧
      (S.card : ℝ) / 2 ^ N - 1 / 2 = ∏ j, ((b : ℝ) / 2 ^ (a j + 1)) := by
  choose P hP1 hP2 hP3 using fun j => exists_piece (h1 j) (h2 j) (hb j)
  obtain ⟨S, hS, hS', hc⟩ := boolean_step hm P (fun j => by have := h1 j; omega) hP1 hP2 hmb hK
  have hcard : Fintype.card (Σ j, Fin (K j)) = N := by simp [Fintype.card_sigma, hN]
  obtain ⟨S', h, h', hcc⟩ := transport (Fintype.equivFinOfCardEq hcard) S hS hS'
  refine ⟨S', h, h', ?_⟩
  rw [hcc, hc, hN, add_div]
  have h3 : ∀ j, ((P j).card : ℝ) = (b : ℝ) / 2 ^ (a j + 1) * 2 ^ K j := by
    intro j
    have : ((P j).card : ℝ) * 2 ^ (a j + 1) = b * 2 ^ K j := by exact_mod_cast hP3 j
    field_simp
    linarith
  have h4 : (2 : ℝ) ^ N = ∏ j, (2 : ℝ) ^ K j := by rw [prod_pow_eq_pow_sum, hN]
  have h5 : (2 : ℝ) ^ N ≠ 0 := by positivity
  have h6 : ∏ j, ((P j).card : ℝ) = (∏ j, ((b : ℝ) / 2 ^ (a j + 1))) * 2 ^ N := by
    rw [h4, ← prod_mul_distrib]; exact prod_congr rfl fun j _ => h3 j
  rw [h6]
  field_simp
  ring

/-- For powers of two `2 ≤ m ≤ K` there is a set in the cube of dimension `m K` that has maximum
degree at most `K` together with its complement and has excess exactly `(2 m) ^ (-m)`. -/
theorem construction_exact {m K s t : ℕ} (hm : m = 2 ^ s) (hK : K = 2 ^ t) (h2 : 2 ≤ m)
    (hmK : m ≤ K) :
    ∃ S : Finset (Cube (m * K)), MaxDeg S K ∧ MaxDeg Sᶜ K ∧
      (S.card : ℝ) / 2 ^ (m * K) - 1 / 2 = 1 / (2 * m : ℝ) ^ m := by
  have hst : s ≤ t := by
    rw [hm, hK] at hmK
    exact (Nat.pow_le_pow_iff_right (by norm_num)).1 hmK
  have hmb : m * 2 ^ (t - s) = K := by rw [hm, hK, ← pow_add]; congr 1; omega
  obtain ⟨S, h, h', hc⟩ := construction_blocks (N := m * K) (m := m) (b := 2 ^ (t - s)) (n := K)
    (by omega) (fun _ => K) (fun _ => t) (by simp) (fun _ => by rw [hK]; exact Nat.lt_two_pow_self)
    (fun _ => hK.le) (fun _ => Nat.pow_le_pow_right (by norm_num) (by omega)) hmb.le
    (fun _ => le_rfl)
  refine ⟨S, h, h', ?_⟩
  rw [hc, prod_const, card_univ, Fintype.card_fin, ← one_div_pow]
  congr 1
  have : (m : ℝ) * 2 ^ (t - s) = 2 ^ t := by
    exact_mod_cast hmb.trans hK
  have hm0 : (m : ℝ) ≠ 0 := by positivity
  push_cast
  rw [pow_succ, ← this]
  field_simp

/-- For `n ^ 2 ≥ N > n ≥ 1` and `m = ⌈N / n⌉` there is a set in the cube of dimension `N` that has
maximum degree at most `n` together with its complement and has excess at least
`(⌊n / m⌋ / (4 ⌈N / m⌉)) ^ m`. -/
theorem construction {N n m : ℕ} (hn : 1 ≤ n) (hnN : n < N) (hN : N ≤ n ^ 2)
    (hm : m = ⌈(N : ℝ) / n⌉₊) :
    ∃ S : Finset (Cube N), MaxDeg S n ∧ MaxDeg Sᶜ n ∧
      ((⌊(n : ℝ) / m⌋₊ : ℝ) / (4 * ⌈(N : ℝ) / m⌉₊)) ^ m ≤ (S.card : ℝ) / 2 ^ N - 1 / 2 := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hm1 : 1 ≤ m := by
    rw [hm, Nat.one_le_ceil_iff]
    have : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
    positivity
  have hmn : m ≤ n := by
    rw [hm, Nat.ceil_le, div_le_iff₀ hn0]
    have : (N : ℝ) ≤ (n : ℝ) ^ 2 := by exact_mod_cast hN
    linarith [this, sq (n : ℝ)]
  have hNmn : N ≤ m * n := by
    have h := Nat.le_ceil ((N : ℝ) / n)
    rw [← hm, div_le_iff₀ hn0] at h
    exact_mod_cast h
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm1
  set b := n / m with hb
  set q := N / m with hq
  set r := N % m with hr
  have hfl : ⌊(n : ℝ) / m⌋₊ = b := Nat.floor_div_eq_div n m
  have hqr : m * q + r = N := Nat.div_add_mod N m
  have hrm : r < m := Nat.mod_lt _ hm1
  have hb1 : 1 ≤ b := (Nat.one_le_div_iff hm1).2 hmn
  have hbq : b ≤ q := Nat.div_le_div_right hnN.le
  let K : Fin m → ℕ := fun j => if (j : ℕ) < r then q + 1 else q
  have hKq : ∀ j, q ≤ K j := by intro j; simp only [K]; split_ifs <;> omega
  have hKc : ∀ j, K j ≤ ⌈(N : ℝ) / m⌉₊ := by
    intro j
    have hN' : (N : ℝ) = m * q + r := by exact_mod_cast hqr.symm
    simp only [K]
    split_ifs with hj
    · rw [Nat.add_one_le_ceil_iff, lt_div_iff₀ hm0, hN']
      have : (0 : ℝ) < r := by exact_mod_cast (by omega : 0 < r)
      linarith
    · have : (q : ℝ) ≤ (N : ℝ) / m := by
        rw [le_div_iff₀ hm0, hN']
        have : (0 : ℝ) ≤ r := Nat.cast_nonneg _
        linarith
      exact_mod_cast this.trans (Nat.le_ceil _)
  have hcn : ⌈(N : ℝ) / m⌉₊ ≤ n := by
    rw [Nat.ceil_le, div_le_iff₀ hm0]
    have : (N : ℝ) ≤ m * n := by exact_mod_cast hNmn
    linarith
  have hsum : ∑ j, K j = N := by
    have : ∀ j : Fin m, K j = q + if (j : ℕ) < r then 1 else 0 := by
      intro j; simp only [K]; split_ifs <;> rfl
    simp_rw [this]
    rw [sum_add_distrib, sum_const, card_univ, Fintype.card_fin, smul_eq_mul,
      Fin.sum_univ_eq_sum_range (fun j => if j < r then 1 else 0) m, ← sum_filter, sum_const,
      smul_eq_mul, mul_one]
    have : (range m).filter (fun j => j < r) = range r := by ext j; simp; omega
    rw [this, card_range]; exact hqr
  have hK1 : ∀ j, 1 ≤ K j := fun j => (hb1.trans hbq).trans (hKq j)
  let a : Fin m → ℕ := fun j => Nat.clog 2 (K j)
  have ha1 : ∀ j, K j ≤ 2 ^ a j := fun j => Nat.le_pow_clog (by norm_num) _
  have ha2 : ∀ j, a j = 0 ∨ 2 ^ (a j - 1) < K j := by
    intro j
    rcases Nat.lt_or_ge 1 (K j) with h | h
    · right; exact Nat.pow_pred_clog_lt_self 2 h
    · left; exact Nat.clog_of_right_le_one h 2
  have ha3 : ∀ j, a j + 1 ≤ K j := by
    intro j
    rcases ha2 j with h | h
    · rw [h]; exact hK1 j
    · have := Nat.lt_two_pow_self (n := a j - 1); omega
  have ha4 : ∀ j, 2 ^ (a j + 1) ≤ 4 * K j := by
    intro j
    rcases ha2 j with h | h
    · rw [h]; have := hK1 j; norm_num; omega
    · rcases Nat.eq_zero_or_pos (a j) with h0 | h0
      · rw [h0]; have := hK1 j; norm_num; omega
      · have : 2 ^ (a j + 1) = 4 * 2 ^ (a j - 1) := by
          rw [show a j + 1 = 2 + (a j - 1) by omega, pow_add]; norm_num
        omega
  obtain ⟨S, h, h', hc⟩ := construction_blocks (b := b) (n := n) hm1 K a hsum ha3 ha1
    (fun j => (hbq.trans (hKq j)).trans (ha1 j)) (Nat.mul_div_le n m)
    (fun j => (hKc j).trans hcn)
  refine ⟨S, h, h', ?_⟩
  rw [hc, hfl]
  have : ((b : ℝ) / (4 * ⌈(N : ℝ) / m⌉₊)) ^ m =
      ∏ _j : Fin m, ((b : ℝ) / (4 * ⌈(N : ℝ) / m⌉₊)) := by
    rw [prod_const, card_univ, Fintype.card_fin]
  rw [this]
  refine prod_le_prod₀ (fun j _ => by positivity) fun j _ => ?_
  refine div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by positivity) ?_
  have : 2 ^ (a j + 1) ≤ 4 * ⌈(N : ℝ) / m⌉₊ := (ha4 j).trans (Nat.mul_le_mul_left 4 (hKc j))
  exact_mod_cast this

/-- In the same range the excess is at least `(8 m) ^ (-m)`. -/
theorem construction_lower {N n m : ℕ} (hn : 1 ≤ n) (hnN : n < N) (hN : N ≤ n ^ 2)
    (hm : m = ⌈(N : ℝ) / n⌉₊) :
    ∃ S : Finset (Cube N), MaxDeg S n ∧ MaxDeg Sᶜ n ∧
      1 / (8 * m : ℝ) ^ m ≤ (S.card : ℝ) / 2 ^ N - 1 / 2 := by
  obtain ⟨S, h, h', hc⟩ := construction hn hnN hN hm
  refine ⟨S, h, h', le_trans ?_ hc⟩
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hN0 : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hm1 : 1 ≤ m := by rw [hm, Nat.one_le_ceil_iff]; positivity
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm1
  have hmn : m ≤ n := by
    rw [hm, Nat.ceil_le, div_le_iff₀ hn0]
    have : (N : ℝ) ≤ (n : ℝ) ^ 2 := by exact_mod_cast hN
    linarith [this, sq (n : ℝ)]
  have hcn : ⌈(N : ℝ) / m⌉₊ ≤ n := by
    rw [Nat.ceil_le, div_le_iff₀ hm0]
    have h := Nat.le_ceil ((N : ℝ) / n)
    rw [← hm, div_le_iff₀ hn0] at h
    linarith
  have hc0 : 0 < ⌈(N : ℝ) / m⌉₊ := Nat.ceil_pos.2 (by positivity)
  have hfl : (n : ℝ) / (2 * m) ≤ ⌊(n : ℝ) / m⌋₊ := by
    have h1 : (1 : ℝ) ≤ (n : ℝ) / m := by
      rw [le_div_iff₀ hm0, one_mul]; exact_mod_cast hmn
    have h2 : 1 ≤ ⌊(n : ℝ) / m⌋₊ := (Nat.one_le_floor_iff _).2 h1
    have h3 : (1 : ℝ) ≤ ⌊(n : ℝ) / m⌋₊ := by exact_mod_cast h2
    have h4 := Nat.lt_floor_add_one ((n : ℝ) / m)
    have : (n : ℝ) / (2 * m) = (n : ℝ) / m / 2 := by field_simp
    rw [this]; linarith
  rw [← one_div_pow]
  refine pow_le_pow_left₀ (by positivity) ?_ _
  have hc1 : (0 : ℝ) < ⌈(N : ℝ) / m⌉₊ := by exact_mod_cast hc0
  have hcn' : (⌈(N : ℝ) / m⌉₊ : ℝ) ≤ n := by exact_mod_cast hcn
  calc 1 / (8 * (m : ℝ)) = (n : ℝ) / (2 * m) / (4 * n) := by field_simp; norm_num
    _ ≤ (⌊(n : ℝ) / m⌋₊ : ℝ) / (4 * n) := div_le_div_of_nonneg_right hfl (by positivity)
    _ ≤ _ := div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by positivity) (by linarith)

/-! ### The order of the excess: lower bound -/

/-- For `√N ≤ n ≤ N / 2` and `r = N / n` there is a set that has maximum degree at most `n` together
with its complement and has excess at least `r ^ (-(15 / 2) r)`. -/
theorem order_lower {N n : ℕ} (hn : 1 ≤ n) (hN : N ≤ n ^ 2) (hnN : 2 * n ≤ N) :
    ∃ S : Finset (Cube N), MaxDeg S n ∧ MaxDeg Sᶜ n ∧
      ((N : ℝ) / n) ^ (-(15 / 2) * ((N : ℝ) / n)) ≤ (S.card : ℝ) / 2 ^ N - 1 / 2 := by
  obtain ⟨S, h, h', hc⟩ := construction_lower hn (by omega) hN rfl
  refine ⟨S, h, h', le_trans ?_ hc⟩
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  set r : ℝ := (N : ℝ) / n with hr
  have hr2 : 2 ≤ r := by rw [hr, le_div_iff₀ hn0]; exact_mod_cast hnN
  have hr0 : 0 < r := by linarith
  set m := ⌈r⌉₊ with hm
  have hm1 : (m : ℝ) < r + 1 := Nat.ceil_lt_add_one hr0.le
  have hm2 : r ≤ m := Nat.le_ceil r
  have h8 : (0 : ℝ) < 8 * m := by linarith
  have h16 : (16 : ℝ) ≤ r ^ 4 := by
    have := pow_le_pow_left₀ (by norm_num) hr2 4
    norm_num at this ⊢; exact this
  have h5 : 12 * r ≤ r ^ (5 : ℝ) := by
    have : r ^ (5 : ℝ) = r ^ 4 * r := by
      rw [show (5 : ℝ) = ((5 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]; ring
    rw [this]; exact mul_le_mul_of_nonneg_right (by linarith) hr0.le
  have e : 1 / (8 * m : ℝ) ^ m = (8 * m : ℝ) ^ (-(m : ℝ)) := by
    rw [Real.rpow_neg h8.le, Real.rpow_natCast, one_div]
  rw [e]
  calc r ^ (-(15 / 2) * r) = (r ^ (5 : ℝ)) ^ (-(3 / 2) * r) := by
        rw [← Real.rpow_mul hr0.le]; congr 1; ring
    _ ≤ (12 * r) ^ (-(3 / 2) * r) :=
        Real.rpow_le_rpow_of_nonpos (by positivity) h5 (by linarith)
    _ ≤ (12 * r) ^ (-(m : ℝ)) :=
        Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
    _ ≤ (8 * m : ℝ) ^ (-(m : ℝ)) :=
        Real.rpow_le_rpow_of_nonpos h8 (by linarith) (by linarith)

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

/-- The excess of every set of maximum degree at most `n` is at most `exc N n`. -/
theorem excess_le_exc {N n : ℕ} {S : Finset (Cube N)} (hS : MaxDeg S n) :
    (S.card : ℝ) / 2 ^ N - 1 / 2 ≤ exc N n := by
  unfold exc
  have h : (S.card : ℝ) ≤ maxSize N n := by exact_mod_cast card_le_maxSize hS
  have h2 : (0 : ℝ) < 2 ^ N := by positivity
  linarith [div_le_div_of_nonneg_right h h2.le]

/-- Theorem A(b) for `exc`: for `n ^ 2 ≥ N > n` and `m = ⌈N / n⌉` we have
`exc(N,n) ≥ (8 m) ^ (-m)`. -/
theorem exc_lower_explicit {N n m : ℕ} (hn : 1 ≤ n) (hnN : n < N) (hN : N ≤ n ^ 2)
    (hm : m = ⌈(N : ℝ) / n⌉₊) : 1 / (8 * m : ℝ) ^ m ≤ exc N n := by
  obtain ⟨S, h, -, hc⟩ := construction_lower hn hnN hN hm
  exact le_trans hc (excess_le_exc h)

/-- The lower bound of Theorem A for `exc`, with `C = 15 / 2`: for `√N ≤ n ≤ N / 2` and
`r = N / n` we have `exc(N,n) ≥ r ^ (-(15 / 2) r)`. -/
theorem exc_lower {N n : ℕ} (hn : 1 ≤ n) (hN : N ≤ n ^ 2) (hnN : 2 * n ≤ N) :
    ((N : ℝ) / n) ^ (-(15 / 2) * ((N : ℝ) / n)) ≤ exc N n := by
  obtain ⟨S, h, -, hc⟩ := order_lower hn hN hnN
  exact le_trans hc (excess_le_exc h)

/-! ### A Boolean function with a large coefficient -/

/-- `-1` to the number of ones of `x` in `T`. -/
def chi {N : ℕ} (T : Finset (Fin N)) (x : Cube N) : ℝ := ∏ i ∈ T, if x i then -1 else 1

/-- The sensitivity of `f` at `x`: the number of coordinates whose change alters `f x`. -/
noncomputable def sens {N : ℕ} (f : Cube N → ℝ) (x : Cube N) : ℕ :=
  (univ.filter fun i => f (flipAt x i) ≠ f x).card

/-- The Fourier coefficient of `f` at `T`. -/
noncomputable def fourier {N : ℕ} (f : Cube N → ℝ) (T : Finset (Fin N)) : ℝ :=
  (∑ x, f x * chi T x) / 2 ^ N

/-- For `2 s ≤ |T| ≤ s ^ 2` some function with values `1` and `-1` has sensitivity at most `s` at
every point and at `T` a coefficient of at least `(|T| / s) ^ (-(15 / 2) |T| / s)`. -/
theorem coefficient_lower {N s : ℕ} (hs : 1 ≤ s) (T : Finset (Fin N)) (h2 : 2 * s ≤ T.card)
    (hT : T.card ≤ s ^ 2) :
    ∃ f : Cube N → ℝ, (∀ x, f x = 1 ∨ f x = -1) ∧ (∀ x, sens f x ≤ s) ∧
      ((T.card : ℝ) / s) ^ (-(15 / 2) * ((T.card : ℝ) / s)) ≤ fourier f T := by
  classical
  obtain ⟨S, h, h', hc⟩ := order_lower hs hT h2
  let e := T.equivFin
  let ρ : Cube N → Cube T.card := fun x k => x (e.symm k : Fin N)
  let g : Cube T.card → ℝ := fun u => if u ∈ S then par u else - par u
  have hg : ∀ u, g u = 1 ∨ g u = -1 := by
    intro u
    simp only [g]
    rcases par_eq u with h | h <;> rw [h] <;> split_ifs <;> norm_num
  have hρ1 : ∀ x k, ρ (flipAt x (e.symm k : Fin N)) = flipAt (ρ x) k := by
    intro x k
    funext l
    by_cases hl : l = k
    · subst hl; simp only [ρ]; rw [flipAt_same, flipAt_same]
    · rw [flipAt_ne _ hl]
      exact flipAt_ne _ fun h => hl (e.symm.injective (Subtype.ext h))
  have hρ2 : ∀ x i, i ∉ T → ρ (flipAt x i) = ρ x := by
    intro x i hi
    funext l
    exact flipAt_ne _ fun h => hi (h ▸ (e.symm l).2)
  have hgs : ∀ u, (univ.filter fun k => g (flipAt u k) ≠ g u).card ≤ s := by
    intro u
    have hp : par u ≠ 0 := by rcases par_eq u with h | h <;> rw [h] <;> norm_num
    by_cases hu : u ∈ S
    · refine le_trans (card_le_card fun k hk => ?_) (h u hu)
      simp only [mem_filter, mem_univ, true_and, g] at hk ⊢
      by_contra hcon
      rw [if_neg hcon, if_pos hu, par_flipAt] at hk
      exact hk (neg_neg _)
    · refine le_trans (card_le_card fun k hk => ?_) (h' u (mem_compl.2 hu))
      simp only [mem_filter, mem_univ, true_and, g, mem_compl] at hk ⊢
      intro hcon
      rw [if_pos hcon, if_neg hu, par_flipAt] at hk
      exact hk rfl
  refine ⟨fun x => g (ρ x), fun x => hg _, fun x => ?_, ?_⟩
  · refine le_trans ?_ (hgs (ρ x))
    unfold sens
    refine le_trans (card_le_card (t := (univ.filter fun k => g (flipAt (ρ x) k) ≠ g (ρ x)).image
      fun k => (e.symm k : Fin N)) ?_) card_image_le
    intro i hi
    have hi' := (mem_filter.1 hi).2
    by_cases hiT : i ∈ T
    · refine mem_image.2 ⟨e ⟨i, hiT⟩, ?_, by simp⟩
      refine mem_filter.2 ⟨mem_univ _, ?_⟩
      rw [← hρ1]; simpa using hi'
    · exact absurd (congrArg g (hρ2 x i hiT)) hi'
  · have hchi : ∀ x, chi T x = par (ρ x) := by
      intro x
      unfold chi par
      rw [← prod_coe_sort T, ← Equiv.prod_comp e]
      exact prod_congr rfl fun i _ => by simp [ρ]
    have hval : ∀ u, g u * par u = 2 * (if u ∈ S then 1 else 0) - 1 := by
      intro u
      simp only [g]
      rcases par_eq u with h | h <;> rw [h] <;> split_ifs <;> norm_num
    let G : (Cube T.card × ({i // i ∉ T} → Bool)) ≃ Cube N :=
      (Equiv.prodCongr (Equiv.arrowCongr e.symm (Equiv.refl Bool)) (Equiv.refl _)).trans
        (Equiv.piEquivPiSubtypeProd (fun i => i ∈ T) (fun _ => Bool)).symm
    have hG : ∀ u w, ρ (G (u, w)) = u := by
      intro u w
      funext k
      simp [ρ, G, Equiv.piEquivPiSubtypeProd, Equiv.arrowCongr]
    have hcard : (2 : ℝ) ^ T.card * Fintype.card ({i // i ∉ T} → Bool) = 2 ^ N := by
      have := Fintype.card_congr G
      rw [Fintype.card_prod] at this
      simp only [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin] at this ⊢
      exact_mod_cast this
    have hsum : ∑ x, g (ρ x) * chi T x =
        Fintype.card ({i // i ∉ T} → Bool) * (2 * (S.card : ℝ) - 2 ^ T.card) := by
      simp_rw [hchi]
      rw [← Equiv.sum_comp G, Fintype.sum_prod_type_right]
      simp_rw [hG, hval]
      rw [sum_const, card_univ, nsmul_eq_mul, sum_sub_distrib, ← mul_sum]
      simp
    have hc0 : (0 : ℝ) < Fintype.card ({i // i ∉ T} → Bool) := by
      exact_mod_cast Fintype.card_pos
    have hf : fourier (fun x => g (ρ x)) T = 2 * ((S.card : ℝ) / 2 ^ T.card - 1 / 2) := by
      unfold fourier
      rw [hsum, ← hcard]
      field_simp
    rw [hf]
    have : (0 : ℝ) ≤ ((T.card : ℝ) / s) ^ (-(15 / 2) * ((T.card : ℝ) / s)) := by positivity
    linarith

end Hypercube

#print axioms Hypercube.boolean_step
#print axioms Hypercube.exists_piece
#print axioms Hypercube.construction_exact
#print axioms Hypercube.construction
#print axioms Hypercube.construction_lower
#print axioms Hypercube.order_lower
#print axioms Hypercube.excess_le_exc
#print axioms Hypercube.exc_lower_explicit
#print axioms Hypercube.exc_lower
#print axioms Hypercube.coefficient_lower
