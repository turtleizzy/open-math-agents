import Dec27NormSquareFrame

/-! A limitation of the two cubic equations for a prescribed representation. -/

namespace ThreeCubesResearch.NormSquare.Mob

private instance : Fact (Nat.Prime 59) := ⟨by norm_num⟩

def Last (z : ℤ) := z=1 ∨ z=3 ∨ z=37

private theorem finite_check :
    ∀ t : ZMod 59, g 41 1 t 1≠0 ∧ g 41 3 t 1≠0 ∧ g 41 37 t 1≠0 := by
  decide +kernel

private theorem anisotropic {z : ℤ} (hz : Last z) {a c : ZMod 59}
    (h : g 41 (z:ZMod 59) a c=0) : a=0 ∧ c=0 := by
  by_cases hc : c=0
  · have hk : 5*41+3*(z:ZMod 59) ≠ 0 := by
      rcases hz with rfl|rfl|rfl <;> push_cast <;> decide
    have ha : a^3=0 := by
      apply (mul_eq_zero.mp (show (5*41+3*(z:ZMod 59))*a^3=0 by
        simpa [g,hc] using h)).resolve_left hk
    exact ⟨by by_contra h0; exact pow_ne_zero 3 h0 ha,hc⟩
  · have h' : g 41 (z:ZMod 59) (a/c) 1=0 := by
      unfold g at h ⊢
      field_simp
      linear_combination h
    obtain ⟨h1,h2,h3⟩ := finite_check (a/c)
    rcases hz with rfl|rfl|rfl <;> push_cast at h' <;> contradiction

private theorem local_pair {z a c : ℤ} (hz : Last z) (hd : 59 ∣ g 41 z a c) :
    59 ∣ a ∧ 59 ∣ c := by
  have hm : ((g 41 z a c:ℤ):ZMod 59)=0 :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ 59).mpr hd
  unfold g at hm
  push_cast at hm
  obtain ⟨ha,hc⟩ := anisotropic (a:=a) (c:=c) hz hm
  exact ⟨(ZMod.intCast_zmod_eq_zero_iff_dvd _ 59).mp ha,
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ 59).mp hc⟩

def relation (z a b c d : ℤ) :=
  g 41 z a c+50681*g 41 z b d+3*50681*(b+2*d)*det a b c d

private theorem shrink {z a b c d : ℤ} (hz : Last z) (h : relation z a b c d=0) :
    ∃ A B C D : ℤ, a=59*A ∧ b=59*B ∧ c=59*C ∧ d=59*D ∧ relation z A B C D=0 := by
  unfold relation at h
  have hp : 59 ∣ g 41 z a c :=
    ⟨-859*g 41 z b d-3*859*(b+2*d)*det a b c d,by linear_combination h⟩
  obtain ⟨⟨A,rfl⟩,⟨C,rfl⟩⟩ := local_pair hz hp
  have hb : 59^2 ∣ 50681*g 41 z b d := by
    refine ⟨-59*g 41 z A C-3*859*(b+2*d)*det A b C d,?_⟩
    unfold g det at h ⊢
    linear_combination h
  obtain ⟨⟨B,rfl⟩,⟨D,rfl⟩⟩ := local_pair (a:=b) (c:=d) hz (by omega)
  refine ⟨A,B,C,D,rfl,rfl,rfl,rfl,?_⟩
  unfold relation
  unfold det g at h ⊢
  apply mul_left_cancel₀ (by norm_num : (59:ℤ)^3≠0)
  linear_combination h

theorem no_frame {z a b c d : ℤ} (hz : Last z) (h : Frame 50681 41 z a b c d) :
    det a b c d=0 := by
  have hr : relation z a b c d=0 := h.right
  clear h
  generalize hn : (det a b c d).natAbs=r
  induction r using Nat.strong_induction_on generalizing a b c d with
  | h r ih =>
    by_contra hd
    obtain ⟨A,B,C,D,rfl,rfl,rfl,rfl,h'⟩ := shrink hz hr
    have hmul : det (59*A) (59*B) (59*C) (59*D) = 3481*det A B C D := by
      unfold det
      ring
    rw [hmul,Int.natAbs_mul] at hn
    rw [hmul] at hd
    have hD := right_ne_zero_of_mul hd
    have hpos := Int.natAbs_pos.mpr hD
    norm_num at hn
    exact hD (ih _ (by omega : (det A B C D).natAbs < r) h' rfl)

theorem counterexample : (3:ℤ)^3+37^3+1^3=50681 ∧ (3:ℤ)+37+1=41 ∧
    ∀ z : ℤ, Last z → ¬ ∃ a b c d : ℤ, Frame 50681 41 z a b c d ∧ det a b c d≠0 := by
  refine ⟨by norm_num,by norm_num,?_⟩
  rintro z hz ⟨a,b,c,d,h,hd⟩
  exact hd (no_frame hz h)

#print axioms counterexample

end ThreeCubesResearch.NormSquare.Mob
