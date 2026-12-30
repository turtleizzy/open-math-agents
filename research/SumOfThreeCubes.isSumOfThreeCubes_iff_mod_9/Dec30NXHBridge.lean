import Dec30NXHSign

/-! Assembly of the primitive starting points, with no local multiplier except in four residue classes modulo twenty-seven. -/

namespace ThreeCubesResearch.NX

set_option maxHeartbeats 2000000

namespace Toric

variable {n s a b c d : ℤ}

theorem Local.tripled (h : Local n a) (t : 3 ∣ n) : Local (3*n) a := by
  have z : 3*n ∣ n^2 := by rw [sq];exact mul_dvd_mul t (dvd_refl n)
  intro k
  obtain ⟨u,r⟩ := h (2*k)
  rw [pow_mul] at r
  exact ⟨u,(pow_dvd_pow_of_dvd z k).trans r⟩

theorem Scaled.tripled (h : Scaled n s a b c d) (t : 3 ∣ n) : Scaled (3*n) s a b c d :=
  ⟨⟨h.1.1,h.1.2.tripled t⟩,⟨h.2.1.1,h.2.1.2.tripled t⟩,h.2.2.1,h.2.2.2.tripled t⟩

theorem scale_one (n : ℤ) : Scaled n 1=Full n := by
  funext a b c d
  simp [Scaled]

theorem prime_three_start (h : n%9=1 ∨ n%9=2 ∨ n%9=7 ∨ n%9=8) :
    ∃ a b c d, Mixed n a b c d ∧ Scaled (3*n) 1 a b c d := by
  by_cases q : n%9=1 ∨ n%9=2
  · rw [scale_one]
    exact High.start q
  obtain ⟨a,b,c,d,p,r⟩ := High.start (n:= -n) (by omega)
  rw [← scale_one] at r
  have e := r.minus
  rw [mul_neg,neg_neg] at e
  have u := p.minus
  rw [neg_neg] at u
  exact ⟨_,_,_,_,u,e⟩

def Exceptional (n : ℤ) :=
  n%27=6 ∨ n%27=12 ∨ n%27=15 ∨ n%27=21

theorem regular_start (z : n≠0) (h : ¬(n≡4 [ZMOD 9] ∨ n≡5 [ZMOD 9])) (k : ¬Exceptional n) :
    ∃ a b c d, Mixed n a b c d ∧ Scaled (3*n) 1 a b c d := by
  by_cases t : 3 ∣ n
  · by_cases u : 9 ∣ n
    · obtain ⟨a,b,c,d,p,r⟩ := full_start u z
      rw [← scale_one] at r
      exact ⟨_,_,_,_,p,r.tripled t⟩
    obtain ⟨w,e,hw⟩ := once_w t u
    have s : w%9=1 := by unfold Exceptional at k;omega
    obtain ⟨a,b,c,d,p,r⟩ := scaled_start e hw (Degree42.one s)
    exact ⟨_,_,_,_,p,r.tripled t⟩
  exact prime_three_start (by unfold Int.ModEq at h;norm_num at h;omega)

theorem exceptional_start (k : Exceptional n) :
    ∃ s, n ∣ s-1 ∧ IsCoprime s (3*n) ∧
      ∃ a b c d, Mixed n a b c d ∧ Scaled (3*n) s a b c d := by
  unfold Exceptional at k
  have t : 3 ∣ n := by omega
  obtain ⟨w,e,hw⟩ := once_w t (by omega)
  let s := w^2+(w-1)^2
  have i : 3*w ∣ s-1 := by
    obtain ⟨v,hv⟩ : 3 ∣ w-1 := by omega
    exact ⟨2*v,by unfold s;linear_combination 2*w*hv⟩
  have j : n ∣ s-1 := by rcases e with rfl|rfl;exact i;simpa using i
  obtain ⟨l,hl⟩ := j
  have c : IsCoprime s n := ⟨1,-l,by linear_combination hl⟩
  obtain ⟨a,b,r,d,p,q⟩ := scaled_start e hw (Degree42.scale hw)
  exact ⟨s,⟨l,hl⟩,(c.of_isCoprime_of_dvd_right t).mul_right c,_,_,_,_,p,q.tripled t⟩

#print axioms prime_three_start
#print axioms regular_start
#print axioms exceptional_start
end Toric

end ThreeCubesResearch.NX
