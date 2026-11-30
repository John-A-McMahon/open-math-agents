import OMAReductions.R_OeisA303656_conjecture_R1_H2_R1

/-! The two-square transfer follows from Mathlib's prime-factor criterion. -/

theorem OMA.solution : OMA.R_OeisA303656_conjecture_R1_H2_R1.H1 := by
  intro m hm
  exact Nat.eq_sq_add_sq_iff.mpr hm
