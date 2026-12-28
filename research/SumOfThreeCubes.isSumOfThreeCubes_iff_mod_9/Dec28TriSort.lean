import Dec28TriHeight

/-! Ordering witnesses and finding a primitive representation after removing a cube factor. -/
namespace ThreeCubesResearch.ThreeNorms

open Compress SumOfThreeCubes

variable {n x y z : ℤ}

theorem Range.of_eq (e : n=x^3+y^3+z^3) (a : |z|≤|y|) (b : |y|≤|x|) :
    Range n x y z := by
  refine ⟨a,b,?_⟩
  rw [e]
  have u := abs_add_le (x^3) (y^3)
  have v := abs_add_le (x^3+y^3) (z^3)
  rw [abs_pow,abs_pow] at u
  rw [abs_pow] at v
  linarith [pow_le_pow_left₀ (abs_nonneg y) b 3,pow_le_pow_left₀ (abs_nonneg z) (a.trans b) 3]

theorem sorted (h : IsSumOfThreeCubes n) :
    ∃ x y z : ℤ, n=x^3+y^3+z^3 ∧ |z|≤|y| ∧ |y|≤|x| := by
  obtain ⟨x,y,z,rfl⟩ := h
  rcases le_total |y| |x| with a|a
  · rcases le_total |z| |y| with b|b
    · exact ⟨x,y,z,rfl,b,a⟩
    rcases le_total |z| |x| with c|c
    · exact ⟨x,z,y,by ring,b,c⟩
    exact ⟨z,x,y,by ring,a,c⟩
  rcases le_total |z| |x| with b|b
  · exact ⟨y,x,z,by ring,b,a⟩
  rcases le_total |z| |y| with c|c
  · exact ⟨y,z,x,by ring,b,c⟩
  exact ⟨z,y,x,by ring,a,c⟩

theorem strip (hn : n≠0) (h : IsSumOfThreeCubes n) :
    ∃ d x y z : ℤ, 0<d ∧ n=d^3*(x^3+y^3+z^3) ∧ |z|≤|y| ∧ |y|≤|x| ∧ Primitive x y z := by
  induction n using WellFounded.induction (measure (fun n : ℤ => n.natAbs)).wf with
  | h n ih =>
    obtain ⟨x,y,z,e,hy,hx⟩ := sorted h
    by_cases g : Primitive x y z
    · exact ⟨1,x,y,z,by decide,by simpa using e,hy,hx,g⟩
    unfold Primitive at g
    push Not at g
    obtain ⟨p,hp,⟨a,ha⟩,⟨b,hb⟩,⟨c,hc⟩,_⟩ := g
    let m := a^3+b^3+c^3
    have f : n=(p:ℤ)^3*m := by rw [e,ha,hb,hc];unfold m;ring
    have hm : m≠0 := fun s => hn (by rw [f,s,mul_zero])
    have lt : m.natAbs<n.natAbs := by
      rw [f,Int.natAbs_mul,Int.natAbs_pow,Int.natAbs_natCast]
      exact lt_mul_of_one_lt_left (Int.natAbs_pos.mpr hm)
        (one_lt_pow₀ hp.one_lt (by decide))
    obtain ⟨d,u,v,w,hd,t,h₁,h₂,h₃⟩ := ih m lt hm ⟨a,b,c,rfl⟩
    have pp : 0<(p:ℤ) := by exact_mod_cast hp.pos
    exact ⟨p*d,u,v,w,mul_pos pp hd,by rw [f,t,mul_pow,mul_assoc],h₁,h₂,h₃⟩

#print axioms strip

end ThreeCubesResearch.ThreeNorms
