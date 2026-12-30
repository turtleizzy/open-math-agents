import Dec30NXBForm

/-! Elementary reduction of a primitive representation by indefinite integral forms. -/

namespace ThreeCubesResearch.NX

set_option maxHeartbeats 2000000

namespace Toric.Binary

variable {n D r a b c : ℤ}

def Signed (n a b c : ℤ) : Prop := Rep n a b c ∨ Rep (-n) a b c

theorem reduce (d : 0<D) (u : ∀ z : ℤ, z^2≠D) (h : 4*n∣r^2-D) :
    ∃ a b c : ℤ, 0<a ∧ 0≤b ∧ b≤a ∧ c≤ -a ∧ 4*a^2≤D ∧ b^2-4*a*c=D ∧
      Signed n a b c := by
  classical
  let P (i : ℕ) := ∃ a b c : ℤ, b^2-4*a*c=D ∧ Rep n a b c ∧ a.natAbs=i
  have ex : ∃ i, P i := by
    obtain ⟨j,o⟩ := h
    exact ⟨_,n,r,j,by omega,⟨1,0,⟨1,0,by norm_num⟩,by simp [value]⟩,rfl⟩
  obtain ⟨x,y,z,k,p,l⟩ := Nat.find_spec ex
  have xn : x≠0 := by
    rintro rfl
    exact u y (by simpa using k)
  obtain ⟨B,C,i,j,q,w⟩ := p.center xn
  have g := Nat.find_min' ex (show P C.natAbs from
    ⟨C,B,x,by linear_combination q+k,w.swap,rfl⟩)
  rw [←l] at g
  have gc : |x|≤|C| := by simpa only [Int.natCast_natAbs] using (Int.ofNat_le.mpr g)
  have o : ∃ t, B^2-4*|x| *t=D ∧ |x|≤|t| ∧ Signed n |x| B t := by
    rcases lt_or_gt_of_ne xn with a|a
    · rw [abs_of_neg a] at gc ⊢
      exact ⟨-C,by linear_combination q+k,by simpa using gc,.inr w.flip⟩
    rw [abs_of_pos a] at gc ⊢
    exact ⟨C,q.trans k,gc,.inl w⟩
  obtain ⟨t,f,m,e⟩ := o
  have a := abs_pos.mpr xn
  have l' : t≤ -|x| := by
    rcases le_total t 0 with s|s
    · rw [abs_of_nonpos s] at m
      omega
    rw [abs_of_nonneg s] at m
    nlinarith [mul_le_mul_of_nonneg_left m a.le]
  exact ⟨_,_,_,a,i,j,l',by nlinarith [mul_le_mul_of_nonneg_left l' a.le],f,e⟩

theorem Signed.change (h : Signed n a b c) {A B C s t u v : ℤ}
    (j : Change a b c A B C s t u v) : Signed n A B C :=
  h.imp j.transport j.transport

theorem Signed.neg (h : Signed n a b c) : Signed n (-a) (-b) (-c) := by
  rcases h with q|q
  · exact .inr q.scale_neg
  exact .inl (by simpa using q.scale_neg)

#print axioms reduce
#print axioms Signed.change
end Toric.Binary

end ThreeCubesResearch.NX
