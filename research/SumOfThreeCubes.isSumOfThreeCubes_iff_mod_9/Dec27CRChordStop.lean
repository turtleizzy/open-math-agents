import Dec27CRChordRoot

/-! The inverse with U=(u,-u,1) is not universal among integral triples. -/
namespace ThreeCubesResearch.CubicReturn.Chord

theorem witness {x y z : ℤ} {u : ℚ} (h : From u x y z) :
    ∃ a b : ℤ, 0<b ∧ b^2∣x+y ∧ a∣z^2-1 ∧ eqn (x+y) (x-y) z a b := by
  obtain ⟨e,f⟩ := root_bound h
  have hb : (0:ℤ)<u.den := by exact_mod_cast u.den_pos
  refine ⟨u.num,u.den,hb,e,f,(fraction (a:=u.num) hb.ne' x y z).mp ?_⟩
  rw [Int.cast_natCast,Rat.num_div_den]
  exact h

private theorem first {u : ℚ} (h : From u 2 2 5) : False := by
  obtain ⟨a,b,hb,e,_,f⟩ := witness (x:=2) (y:=2) (z:=5) (by norm_num; exact h)
  have b2 := Int.le_of_dvd (by decide : (0:ℤ)<2+2) e
  have h2 : b≤2 := by by_contra! k; nlinarith
  have r : (4*a^2+5*b^2)^2=33*b^4 := by
    unfold eqn at f
    apply mul_left_cancel₀ (by decide : (3:ℤ) ≠ 0)
    linear_combination f
  generalize 4*a^2+5*b^2=t at r
  interval_cases b
  · rcases le_or_gt t 5 with ht|ht
    · by_cases k : t< -5 <;> nlinarith
    · nlinarith
  · rcases le_or_gt t 22 with ht|ht
    · by_cases k : t< -22 <;> nlinarith
    · nlinarith

private theorem second {u : ℚ} (h : From u 5 2 2) : False := by
  obtain ⟨a,b,hb,e,g,f⟩ := witness (x:=5) (y:=2) (z:=2) (by norm_num; exact h)
  have b2 := Int.le_of_dvd (by decide : (0:ℤ)<5+2) e
  have h2 : b≤2 := by by_contra! k; nlinarith
  have h1 : b=1 := by
    by_contra k
    have : b=2 := by omega
    rw [this] at e
    norm_num at e
  subst b
  have p := Int.le_of_dvd (by decide : (0:ℤ)<2^2-1) ((abs_dvd ..).mpr g)
  obtain ⟨l,r⟩ := abs_le.mp p
  norm_num at l r
  interval_cases a <;> norm_num [eqn] at f

theorem excluded : (2:ℤ)^3+2^3+5^3=141 ∧
    ∀ u : ℚ, ¬From u 2 2 5 ∧ ¬From u 2 5 2 ∧ ¬From u 5 2 2 := by
  refine ⟨by decide,fun u => ⟨first,?_,second⟩⟩
  intro h
  apply second (u:= -u)
  rw [inverse] at h ⊢
  unfold quartic at h ⊢
  linear_combination h

#print axioms witness
#print axioms excluded

end ThreeCubesResearch.CubicReturn.Chord
