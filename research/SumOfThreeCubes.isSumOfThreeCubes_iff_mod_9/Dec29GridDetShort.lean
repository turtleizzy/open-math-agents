import Dec29GridDetDyadic

/-! A sharp strict inequality on the integer congruence class. -/
namespace ThreeCubesResearch.GridDet

variable {m n a b g : ℤ} {k : ℕ}

theorem short_iff (hm : m=2^k) (hp : 4 ≤ m) (hn : n≠0)
    (ha : m∣a-1) (hb : 2*m∣b) (hg : (2*m)^2∣g) :
    cost n a b g < 27*(m-1)^6 ↔ a=1 ∧ b=0 ∧ g=0 := by
  have hx : 1 < m := by omega
  constructor
  · intro h
    obtain ⟨he,hj,hl⟩ := close hx ha hb hg h
    obtain ⟨rfl,rfl⟩ := no_second hm hx hn ha hb ((dvd_pow_self _ (by decide : 2≠0)).trans hg)
      he hj hl
    simp only [J,zero_pow (by decide : 3≠0),mul_zero,sub_zero,abs_pow] at hl
    have hu := (show Odd 3 by decide).pow_lt_pow.mp hl
    refine ⟨?_,rfl,rfl⟩
    by_contra hh
    have hd := abs_dvd (sub_ne_zero.mpr hh) ha
    have hh' := hd.trans (abs_sub a 1)
    rw [abs_one,abs_of_pos (by omega : 0 < m)] at hh'
    omega
  rintro ⟨rfl,rfl,rfl⟩
  have ht : (1:ℤ)^6 < (m-1)^6 := by gcongr;omega
  norm_num [cost,Y,J] at ht ⊢
  omega

theorem endpoint (m n : ℤ) : cost n (1-m) 0 0=27*(m-1)^6 := by
  unfold cost Y J
  ring

#print axioms short_iff
#print axioms endpoint

end ThreeCubesResearch.GridDet
