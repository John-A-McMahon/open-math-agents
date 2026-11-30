import OMAReductions.R_oeis_a373613_R1_H2_R1

open OMA.S_oeis_a373613

lemma subset_sum_of_no_gaps (s : Finset ℕ)
    (hgap : ∀ d ∈ s, d ≤ 1 + ∑ e ∈ s.filter (fun e => e < d), e)
    (m : ℕ) (hm : m ≤ ∑ e ∈ s, e) :
    ∃ t ⊆ s, ∑ e ∈ t, e = m := by
  induction s using Finset.induction_on_max generalizing m with
  | empty =>
      have hm0 : m = 0 := by simpa using hm
      subst m
      exact ⟨∅, Finset.Subset.refl _, by simp⟩
  | insert a s hmax ih =>
      have ha : a ∉ s := by
        intro h
        exact (Nat.lt_irrefl a) (hmax a h)
      have hs : ∀ d ∈ s, d ≤ 1 + ∑ e ∈ s.filter (fun e => e < d), e := by
        intro d hd
        have had : ¬ a < d := by have := hmax d hd; omega
        simpa [Finset.filter_insert, had] using hgap d (Finset.mem_insert_of_mem hd)
      have hagap : a ≤ 1 + ∑ e ∈ s, e := by
        have hf : s.filter (fun e => e < a) = s := Finset.filter_true_of_mem hmax
        simpa [Finset.filter_insert, hf] using hgap a (Finset.mem_insert_self a s)
      have hsum : m ≤ a + ∑ e ∈ s, e := by simpa [Finset.sum_insert, ha] using hm
      by_cases hms : m ≤ ∑ e ∈ s, e
      · obtain ⟨t, ht, heq⟩ := ih hs m hms
        exact ⟨t, fun x hx => Finset.mem_insert_of_mem (ht hx), heq⟩
      · have ham : a ≤ m := by omega
        have hrem : m - a ≤ ∑ e ∈ s, e := by omega
        obtain ⟨t, ht, heq⟩ := ih hs (m - a) hrem
        have hat : a ∉ t := fun h => ha (ht h)
        refine ⟨insert a t, Finset.insert_subset_insert a ht, ?_⟩
        rw [Finset.sum_insert hat, heq]
        omega

theorem OMA.solution : OMA.R_oeis_a373613_R1_H2_R1.H1 := by
  intro p hp hgap
  refine ⟨hp, ?_⟩
  intro m hm
  apply subset_sum_of_no_gaps p.divisors hgap m
  have hself : p ∈ p.divisors := Nat.mem_divisors_self p (Nat.ne_of_gt hp)
  have hsum : p ≤ ∑ e ∈ p.divisors, e :=
    Finset.single_le_sum (f := fun e : ℕ => e) (fun _ _ => Nat.zero_le _) hself
  omega

