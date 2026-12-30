import Dec30NXBClass

/-! The orientation modulo nine and a primitive pair with odd first coordinate. -/

namespace ThreeCubesResearch.NX

set_option maxHeartbeats 2000000

namespace Toric.Binary

abbrev Params (u v e : ℤ) := (u=1 ∧ v=5 ∧ e=1) ∨ (u=5 ∧ v=1 ∧ e= -1)

structure Pair (w u v e x y : ℤ) : Prop where
  par : Params u v e
  p : IsCoprime x y
  eq : value u (-25) (8*v) x y=e*(3*w)
  odd : x%2=1

variable {w u v e x y r : ℤ}

theorem orient (h : w%9=4) (i : 4*(3*w)∣r^2-465) :
    ∃ u v e, Params u v e ∧ Rep (e*(3*w)) u (-25) (8*v) := by
  have z : ((-(3*w):ℤ):ZMod 9)=6 := by
    rw [←Int.cast_ofNat (n:=6),ZMod.intCast_eq_intCast_iff']
    norm_num
    omega
  rcases alternatives i with (p|p)|(p|p)
  · exact ⟨1,5,1,.inl ⟨rfl,rfl,rfl⟩,by simpa using p⟩
  · obtain ⟨x,y,_,q⟩ := p
    unfold value at q
    have a := (congrArg (Int.cast (R:=ZMod 9)) q).trans z
    push_cast at a
    exact False.elim ((show ∀ s t : ZMod 9,
      1*s^2+(-25)*s*t+40*t^2≠6 by decide +kernel) _ _ a)
  · exact ⟨5,1,-1,.inr ⟨rfl,rfl,rfl⟩,by simpa using p.scale_neg⟩
  obtain ⟨x,y,_,q⟩ := p
  unfold value at q
  have a := (congrArg (Int.cast (R:=ZMod 9)) q).trans z
  push_cast at a
  exact False.elim ((show ∀ s t : ZMod 9,
    (-5)*s^2+25*s*t+(-8)*t^2≠6 by decide +kernel) _ _ a)

theorem start (h : w%9=4) (i : 4*(3*w)∣r^2-465) :
    ∃ u v e x y, Pair w u v e x y := by
  obtain ⟨u,v,e,q,x,y,p,t⟩ := orient h i
  by_cases a : x%2=1
  · exact ⟨_,_,_,_,_,q,p,t,a⟩
  have b : y%2=1 := by
    by_contra f
    obtain ⟨l,m,k⟩ := p
    have d : (2:ℤ)∣1 := by
      rw [←k]
      exact dvd_add (dvd_mul_of_dvd_right (by omega) _) (dvd_mul_of_dvd_right (by omega) _)
    omega
  obtain ⟨l,m,k⟩ := p
  refine ⟨_,_,_,5*v*y-x,y,q,⟨-l,m+5*v*l,by linear_combination k⟩,?_,?_⟩
  · unfold value at t ⊢
    rcases q with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩ <;> linear_combination t
  rcases q with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩ <;> omega

#print axioms orient
#print axioms start
end Toric.Binary

end ThreeCubesResearch.NX
