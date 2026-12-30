import Dec30NXKCommon

/-! These polynomial sections can give three individual integer cubes at 3w with 3 prime to w only when w is a cube. -/

namespace ThreeCubesResearch.NX
open Polynomial

set_option maxHeartbeats 2000000

namespace Klein

theorem cube_gcd {x y z w : ℤ} (hw : ¬3 ∣ w) (h : x^3+y^3+z^3=3*w)
    (a : w ∣ x^3) (b : w ∣ y^3) (c : w ∣ z^3)
    (e : y≠0) : ∃ r : ℤ, w=r^3 := by
  have wn : w≠0 := by intro q;exact hw (q ▸ dvd_zero _)
  obtain ⟨g,i,j,k,_,rfl,rfl,rfl,p⟩ := Toric.normalize e x z
  obtain ⟨u,v,t,r⟩ := p.cube
  have q : w ∣ g^3 := by
    rw [show g^3=u*(g*i)^3+v*(g*j)^3+t*(g*k)^3 by linear_combination -g^3*r]
    exact dvd_add (dvd_add (dvd_mul_of_dvd_right a _) (dvd_mul_of_dvd_right b _))
      (dvd_mul_of_dvd_right c _)
  obtain ⟨m,hm⟩ := q
  have gm : ¬3 ∣ m := by
    rintro ⟨l,hl⟩
    have gp : 3 ∣ g^3 := ⟨w*l,by linear_combination hm+w*hl⟩
    obtain ⟨f,rfl⟩ := (show Prime (3:ℤ) by norm_num).dvd_of_dvd_pow gp
    apply hw
    refine ⟨3*((f*i)^3+(f*j)^3+(f*k)^3),?_⟩
    apply mul_left_cancel₀ (show (3:ℤ)≠0 by norm_num)
    linear_combination -h
  have m3 : m ∣ 3 := by
    refine ⟨i^3+j^3+k^3,?_⟩
    apply mul_left_cancel₀ wn
    linear_combination -h+(i^3+j^3+k^3)*hm
  obtain ⟨k,hk⟩ := m3
  have un := (show Prime (3:ℤ) by norm_num).irreducible.isUnit_or_isUnit hk
  have z : IsUnit m := by
    rcases un with h|h
    · exact h
    exfalso
    rcases Int.isUnit_iff.mp h with i|i
    · apply gm
      exact ⟨1,by rw [i] at hk;omega⟩
    apply gm
    exact ⟨-1,by rw [i] at hk;omega⟩
  rcases Int.isUnit_iff.mp z with ha|ha
  · exact ⟨g,by linear_combination -hm-w*ha⟩
  exact ⟨-g,by linear_combination hm+w*ha⟩

variable {a b c : ℤ[X]} {w : ℤ}

theorem Section.exact (s : Section a b c) (hw : ¬3 ∣ w) {x y z : ℤ}
    (i : w^3*a.eval w*b.eval w^2=x^3)
    (j : b.eval w*c.eval w^2=y^3)
    (k : c.eval w*a.eval w^2=z^3) : ∃ r : ℤ, w=r^3 := by
  have p : Toric.ModCube 9 (w^3*a.eval w*b.eval w^2) := ⟨x,by rw [i,sub_self];simp⟩
  have q : Toric.ModCube 9 (b.eval w*c.eval w^2) := ⟨y,by rw [j,sub_self];simp⟩
  have r : Toric.ModCube 9 (c.eval w*a.eval w^2) := ⟨z,by rw [k,sub_self];simp⟩
  obtain ⟨t,ht⟩ : X ∣ c := by
    have h : X-C (0:ℤ) ∣ c := Polynomial.dvd_iff_isRoot.mpr (s.vanish hw p q r)
    simpa using h
  have row := s.row w
  unfold Rows at row
  have l := row.level
  obtain ⟨⟨m,hm⟩,⟨n,hn⟩⟩ := equal_mod l hw p q r
  have l' : x^3+y^3+z^3=3*w := by rw [←i,←j,←k];exact l
  refine cube_gcd hw l' ?_ ?_ ?_ ?_
  · exact ⟨w^2*a.eval w*b.eval w^2,by linear_combination -i⟩
  · rw [ht,eval_mul,eval_X] at j
    exact ⟨b.eval w*w*t.eval w^2,by linear_combination -j⟩
  · rw [ht,eval_mul,eval_X] at k
    exact ⟨t.eval w*a.eval w^2,by linear_combination -k⟩
  intro he
  rw [he] at j
  apply hw
  refine ⟨m-n,?_⟩
  apply mul_left_cancel₀ (show (3:ℤ)≠0 by norm_num)
  linear_combination -l+hm-hn+3*j

#print axioms cube_gcd
#print axioms Section.exact
end Klein

end ThreeCubesResearch.NX
