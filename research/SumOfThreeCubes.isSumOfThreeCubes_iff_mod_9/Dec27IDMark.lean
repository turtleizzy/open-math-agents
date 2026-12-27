import FormalConjectures.Wikipedia.SumOfThreeCubes

/-! Four-cube witnesses collapse to a pair in the middle of a positive
definite pencil. The squared norms have no primitivity restrictions. -/

namespace ThreeCubesResearch.ID

variable {p q c K X Y : ℤ}

def Mark (p q c K : ℤ) : Prop :=
  ∃ x y : ℤ, p*x^2 + q*y^2 = c*(K+p*q)

private theorem extract (hc : c ≠ 0) (hs : p+q=c)
    (h : p*X^2+q*Y^2 = c*(K+p*q)) (hd : c ∣ X-Y) :
    ∃ A m : ℤ, K+p*q=A^2+p*q*m^2 := by
  obtain ⟨m,hm⟩ := hd
  refine ⟨Y+p*m,m,?_⟩
  apply mul_left_cancel₀ hc
  rw [←h,show X=Y+c*m by omega,←hs]
  ring

theorem mark_iff (pc : Prime c) (hp : 0 < p) (hq : 0 < q) (hs : p+q=c) :
    Mark p q c K ↔ ∃ A m : ℤ, K+p*q=A^2+p*q*m^2 := by
  constructor
  · rintro ⟨x,y,h⟩
    have hd : c∣p*((x-y)*(x+y)) := by
      refine ⟨K+p*q-y^2,?_⟩
      linear_combination h-y^2*hs
    have np : ¬c∣p := by
      intro hh
      have := Int.le_of_dvd hp hh
      omega
    rcases pc.dvd_mul.mp ((pc.dvd_mul.mp hd).resolve_left np) with hd'|hd'
    · exact extract pc.ne_zero hs h hd'
    exact extract (X:=x) (Y:=-y) pc.ne_zero hs (by simpa only [neg_sq] using h)
      (by simpa only [sub_neg_eq_add] using hd')
  · rintro ⟨a,m,h⟩
    refine ⟨a+q*m,a-p*m,?_⟩
    rw [h,←hs]
    ring

private theorem square_four (a : ℤ) : a^2%4=0 ∨ a^2%4=1 := by
  have : a^2 % 4 = (a % 4)^2 % 4 := by rw [sq,Int.mul_emod,sq]
  rw [this]
  have ha := Int.emod_nonneg a (by decide : (4:ℤ)≠0)
  have hb := Int.emod_lt_of_pos a (by decide : (0:ℤ)<4)
  interval_cases a%4 <;> decide

theorem mark_gap (pc : Prime c) (hp : 0 < p) (hq : 0 < q) (hs : p+q=c)
    (hr : p*q % 4=2) (hk : K%4=1) (hb : K<8*p*q) :
    Mark p q c K ↔ ∃ A : ℤ, K=A^2 := by
  rw [mark_iff pc hp hq hs]
  constructor
  · rintro ⟨a,m,h⟩
    have hm : m^2%4=1 := by
      have he := congrArg (fun u : ℤ => u%4) h
      rw [Int.add_emod K _,Int.add_emod (a^2) _,Int.mul_emod (p*q) (m^2),hr,hk] at he
      have h4 := square_four a
      have := square_four m
      omega
    have hm' : m^2<9 := by
      by_contra! hn
      have h9 := mul_le_mul_of_nonneg_left hn (mul_pos hp hq).le
      nlinarith [sq_nonneg a]
    have hm1 : m^2=1 := by
      have h1 : -3 < m := by nlinarith
      have h2 : m < 3 := by nlinarith
      interval_cases m <;> first | rfl | norm_num at hm
    rw [hm1,mul_one] at h
    exact ⟨a,by omega⟩
  rintro ⟨a,rfl⟩
  exact ⟨a,1,by ring⟩

theorem gap_sharp :
    Mark 2 9 11 145 ∧ (¬∃ a : ℤ, (145:ℤ)=a^2) ∧ (145:ℤ)=8*2*9+1 := by
  refine ⟨⟨28,-5,by decide⟩,?_,by decide⟩
  rintro ⟨a,ha⟩
  have : a≤ -13 ∨ (-12≤a ∧ a≤12) ∨ 13≤a := by omega
  rcases this with h|h|h <;> nlinarith

#print axioms mark_gap
end ThreeCubesResearch.ID
