import Dec30VTChange
import Dec30VTFundamental
import FormalConjectures.Wikipedia.SumOfThreeCubes

/-! An exact signed criterion requiring a genuine change of class beyond an arbitrary prefix. -/
namespace ThreeCubesResearch.VT.Index

open NX.Toric SumOfThreeCubes

set_option maxHeartbeats 1800000

variable {n : ℤ} {L : ℕ}

def Bounded (n : ℤ) := ∃ x y z : ℤ, x^3+y^3+z^3=n ∧
  |x^3|≤|n| ∧ |y^3|≤|n| ∧ |z^3|≤|n|

def Goal (n : ℤ) (L : ℕ) :=
  (∃ x y : ℤ, x^3+y^3=n) ∨ Bounded n ∨
  ∃ g m : ℤ, 0<g ∧ n=g^3*m ∧ Change m L

theorem sign_bound {a b c d : ℤ} (z : d≠0) (e : a+b+c=n)
    (i : ¬a*d<0) (j : ¬b*d<0) (k : ¬c*d<0) :
    |a|≤|n| ∧ |b|≤|n| ∧ |c|≤|n| := by
  rcases lt_or_gt_of_ne z with l|l
  · have x : a≤0 := not_lt.mp (fun h => i (mul_neg_of_pos_of_neg h l))
    have y : b≤0 := not_lt.mp (fun h => j (mul_neg_of_pos_of_neg h l))
    have v : c≤0 := not_lt.mp (fun h => k (mul_neg_of_pos_of_neg h l))
    rw [abs_of_nonpos x,abs_of_nonpos y,abs_of_nonpos v,abs_of_nonpos (by omega : n≤0)]
    omega
  have x : 0≤a := not_lt.mp (fun h => i (mul_neg_of_neg_of_pos h l))
  have y : 0≤b := not_lt.mp (fun h => j (mul_neg_of_neg_of_pos h l))
  have v : 0≤c := not_lt.mp (fun h => k (mul_neg_of_neg_of_pos h l))
  rw [abs_of_nonneg x,abs_of_nonneg y,abs_of_nonneg v,abs_of_nonneg (by omega : 0≤n)]
  omega

theorem either (h : Good n) (L : ℕ) : Bounded n ∨ Change n L := by
  obtain ⟨a,b,c,d,r,p,z,y⟩ := h
  have hz : n≠0 := by rintro rfl;exact zero_false r z
  obtain ⟨x,w,t,hx,hw,ht⟩ := r.ratio z p y
  by_cases i : a*d<0
  · have m : Mixed n b c a d := by
      obtain ⟨u,v,s,q⟩ := p
      exact ⟨⟨by linear_combination r.level,by linear_combination r.cube⟩,
        ⟨v,s,u,by linear_combination q⟩,z,i⟩
    exact Or.inr (change_of_mixed hz m ⟨w,hw⟩ ⟨t,ht⟩ ⟨x,hx⟩ L)
  by_cases j : b*d<0
  · have m : Mixed n a c b d := by
      obtain ⟨u,v,s,q⟩ := p
      exact ⟨⟨by linear_combination r.level,by linear_combination r.cube⟩,
        ⟨u,s,v,by linear_combination q⟩,z,j⟩
    exact Or.inr (change_of_mixed hz m ⟨x,hx⟩ ⟨t,ht⟩ ⟨w,hw⟩ L)
  by_cases k : c*d<0
  · exact Or.inr (change_of_mixed hz ⟨r,p,z,k⟩ ⟨x,hx⟩ ⟨w,hw⟩ ⟨t,ht⟩ L)
  left
  refine ⟨x,w,t,?_⟩
  rw [←hx,←hw,←ht]
  exact ⟨r.level,sign_bound z r.level i j k⟩

theorem bounded_scale {m g : ℤ} (e : n=g^3*m) (h : Bounded m) : Bounded n := by
  obtain ⟨x,y,z,q,u,v,t⟩ := h
  refine ⟨g*x,g*y,g*z,by linear_combination g^3*q-e,?_⟩
  rw [e,mul_pow,mul_pow,mul_pow,abs_mul,abs_mul,abs_mul,abs_mul]
  have w := abs_nonneg (g^3)
  exact ⟨mul_le_mul_of_nonneg_left u w,mul_le_mul_of_nonneg_left v w,
    mul_le_mul_of_nonneg_left t w⟩

theorem signed (n : ℤ) (L : ℕ) : Goal n L ↔ IsSumOfThreeCubes n := by
  constructor
  · rintro (⟨x,y,h⟩|⟨x,y,z,h,_⟩|⟨g,m,_,h,q⟩)
    · exact ⟨x,y,0,by simpa using h.symm⟩
    · exact ⟨x,y,z,h.symm⟩
    obtain ⟨x,y,z,e⟩ := q.solve
    exact ⟨g*x,g*y,g*z,by linear_combination h-g^3*e⟩
  rintro ⟨x,y,z,h⟩
  rcases (NX.Toric.criterion n).mp ⟨x,y,z,h.symm⟩ with i|⟨g,m,p,e,k⟩
  · exact Or.inl i
  rcases either k L with u|u
  · exact Or.inr (Or.inl (bounded_scale e u))
  exact Or.inr (Or.inr ⟨g,m,p,e,u⟩)

theorem criterion (L : ℕ) :
    (∀ n : ℤ, IsSumOfThreeCubes n ↔ ¬(n≡4 [ZMOD 9] ∨ n≡5 [ZMOD 9])) ↔
    ∀ n : ℤ, Allowed n → Goal n L := by
  constructor
  · exact fun h n z => (signed n L).mpr ((h n).mpr z.2)
  intro h n
  refine ⟨mod_9_of_isSumOfThreeCubes n,fun u => ?_⟩
  by_cases z : n=0
  · exact ⟨0,0,0,by simp [z]⟩
  exact (signed n L).mp (h n ⟨z,u⟩)

#print axioms signed
#print axioms criterion

end ThreeCubesResearch.VT.Index
