import OMAReductions.R_oeis_a399669_R3

theorem OMA.solution : OMA.R_oeis_a399669_R3.H2 := by
  intro n hn _ _ hp
  exact ⟨7, 2*n-5, by decide, hp, by omega, by decide, by omega⟩
