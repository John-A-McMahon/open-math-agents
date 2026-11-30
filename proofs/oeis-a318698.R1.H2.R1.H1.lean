import OMAReductions.R_oeis_a318698_R1_H2_R1
import Mathlib.Data.Finset.Lattice.Fold

namespace OMA.StepH1_a318698

open OMA.S_oeis_a318698

lemma digit_lt {n d : ℕ} (h : d ∈ digits n) : d < 10 := by
  unfold digits at h
  split_ifs at h with h0
  · simp at h
    omega
  · exact Nat.digits_lt_base (by norm_num) h

lemma digits_ne_nil (n : ℕ) : digits n ≠ [] := by
  unfold digits
  split_ifs with h
  · simp
  · exact Nat.digits_ne_nil_iff_ne_zero.mpr h

lemma exists_eligible (seen : Finset ℕ) (prev parity : ℕ) :
    ∃ x, eligible seen prev parity x := by
  obtain ⟨d, hd⟩ := List.exists_mem_of_ne_nil _ (digits_ne_nil prev)
  have hd10 := digit_lt hd
  obtain ⟨k, hk⟩ : ∃ k, k = seen.sup id + 1 := ⟨_, rfl⟩
  refine ⟨parity % 2 + 10 * (d + 10 * k), ?_, ?_, ?_⟩
  · intro hm
    have := Finset.le_sup (f := id) hm
    simp only [id] at this
    omega
  · omega
  · refine ⟨d, hd, ?_⟩
    have h1 : digits (parity % 2 + 10 * (d + 10 * k))
        = Nat.digits 10 (parity % 2 + 10 * (d + 10 * k)) := by
      unfold digits
      rw [if_neg (by omega)]
    rw [h1, Nat.digits_add 10 (by norm_num) _ _ (by omega) (by omega),
      Nat.digits_add 10 (by norm_num) _ _ hd10 (by omega)]
    simp

lemma next_spec (seen : Finset ℕ) (prev parity : ℕ) :
    eligible seen prev parity (next seen prev parity) ∧
    ∀ y, eligible seen prev parity y → next seen prev parity ≤ y := by
  classical
  have h := exists_eligible seen prev parity
  unfold next
  rw [dif_pos h]
  exact ⟨Nat.find_spec h, fun y hy => Nat.find_min' h hy⟩

lemma state_succ (n : ℕ) : state 1 (n + 1) =
    (next (state 1 n).2 (state 1 n).1 (n + 1 + 1),
      insert (next (state 1 n).2 (state 1 n).1 (n + 1 + 1)) (state 1 n).2) := by
  rfl

lemma a_succ (n : ℕ) : a 1 (n + 1) = next (state 1 n).2 (a 1 n) (n + 1 + 1) := by
  show (state 1 (n + 1)).1 = _
  rw [state_succ]
  rfl

lemma mem_seen (n x : ℕ) : x ∈ (state 1 n).2 ↔ ∃ i ≤ n, a 1 i = x := by
  induction n with
  | zero =>
    have h0 : state 1 0 = (1, {1}) := rfl
    have ha : a 1 0 = 1 := rfl
    rw [h0]
    constructor
    · intro h
      simp at h
      exact ⟨0, le_refl _, by rw [ha, h]⟩
    · rintro ⟨i, hi, e⟩
      have : i = 0 := by omega
      subst this
      simp [← e, ha]
  | succ n ih =>
    rw [state_succ, Finset.mem_insert, ih,
      show next (state 1 n).2 (state 1 n).1 (n + 1 + 1) = a 1 (n + 1) from (a_succ n).symm]
    constructor
    · rintro (h | ⟨i, hi, e⟩)
      · exact ⟨n + 1, le_refl _, h.symm⟩
      · exact ⟨i, by omega, e⟩
    · rintro ⟨i, hi, e⟩
      rcases Nat.lt_or_ge i (n + 1) with h | h
      · exact Or.inr ⟨i, by omega, e⟩
      · have : i = n + 1 := by omega
        subst this
        exact Or.inl e.symm

lemma not_seen (m i : ℕ) (h : i ≤ m) : a 1 (m + 1) ≠ a 1 i := by
  intro heq
  have hel := (next_spec (state 1 m).2 (a 1 m) (m + 1 + 1)).1
  rw [← a_succ m] at hel
  exact hel.1 ((mem_seen m _).2 ⟨i, h, heq.symm⟩)

theorem inj : Function.Injective (a 1) := by
  intro i j h
  rcases lt_trichotomy i j with hij | hij | hij
  · obtain ⟨m, rfl⟩ : ∃ m, j = m + 1 := ⟨j - 1, by omega⟩
    exact absurd h.symm (not_seen m i (by omega))
  · exact hij
  · obtain ⟨m, rfl⟩ : ∃ m, i = m + 1 := ⟨i - 1, by omega⟩
    exact absurd h (not_seen m j (by omega))

end OMA.StepH1_a318698

theorem OMA.solution : OMA.R_oeis_a318698_R1_H2_R1.H1 := by
  exact OMA.StepH1_a318698.inj
