import Dec30VTPrime
import Dec30NXKappa

/-! On a coprime row, cubing the third entry alone recovers all three integer cubes. -/
namespace ThreeCubesResearch.VT

open NX.Toric

set_option maxHeartbeats 1700000

def Cube (x : ℤ) := ∃ y : ℤ, x=y^3

theorem exact_root {x y z : ℤ} (h : x*y^3=z^3) (v : y≠0) : Cube x := by
  have i : (x:ℚ)=((z:ℚ)/y)^3 := by
    rw [div_pow,eq_div_iff (pow_ne_zero _ (by exact_mod_cast v : (y:ℚ)≠0))]
    exact_mod_cast h
  exact ⟨_,by simpa only [Rat.num_pow,Rat.num_intCast] using congrArg Rat.num i⟩

theorem one_cube {A B C D n : ℤ} (h : Row n A B C D) (d : D≠0) (a : IsCoprime A B)
    (c : Cube C) : Cube A ∧ Cube B := by
  obtain ⟨z,w⟩ := c
  have v : z≠0 := by intro y;exact (h.nz d).2.2 (by rw [w,y];norm_num)
  obtain ⟨y,g⟩ := exact_root (show A*B*z^3=D^3 by rw [←w,h.cube]) v
  exact Int.eq_pow_of_mul_eq_pow_odd a (by decide) g

namespace Chart.Ready

variable {n U V x : ℤ} {p : Chart n} (h : p.Ready U V)

include h

theorem third : Cube (p.C U V) ↔ Cube (p.P U V) ∧ Cube (p.b^2*V) := by
  have row := p.row U V
  constructor
  · intro c
    obtain ⟨⟨u,i⟩,v,j⟩ := one_cube row h.nonzero h.coprime c
    obtain ⟨a,b,_⟩ := row.nz h.nonzero
    exact ⟨exact_root i (fun e => a (by simp [A,e])),
      exact_root j (fun e => b (by simp [B,e]))⟩
  rintro ⟨⟨a,i⟩,b,j⟩
  have c : p.A U V=(a*U)^3 := by unfold A;rw [i,mul_pow]
  have d : p.B U V=(b*p.W U V)^3 := by unfold B;rw [j,mul_pow]
  obtain ⟨an,bn,_⟩ := row.nz h.nonzero
  have k : a*U*(b*p.W U V)≠0 := by
    intro z
    have l := mul_ne_zero an bn
    rw [c,d,←mul_pow,z] at l
    simp at l
  exact exact_root (z:=p.D U V) (by rw [mul_pow,←c,←d,mul_comm,row.cube]) k

theorem test : Cube (p.C U V) ↔ Trivial (p.A U V) (p.B U V) := by
  have row := p.row U V
  constructor
  · intro c
    obtain ⟨⟨a,i⟩,b,j⟩ := one_cube row h.nonzero h.coprime c
    have b0 : b≠0 := by intro e;exact (row.nz h.nonzero).2.1 (by simp [j,e])
    refine ⟨(a:ℚ)/b,?_⟩
    rw [i,j]
    push_cast
    field_simp
  intro e
  obtain ⟨_,_,z,_,_,i⟩ := row.ratio h.nonzero h.primitive e
  exact ⟨z,i⟩

theorem recover (c : Cube (p.C U V)) : ∃ x y z : ℤ, x^3+y^3+z^3=n*(p.Q U V)^2 :=
  (p.row U V).solve h.nonzero h.primitive (h.test.mp c)

theorem solve (q : p.Q U V=1) (c : Cube (p.C U V)) :
    ∃ x y z : ℤ, x^3+y^3+z^3=n := by
  simpa only [q,one_pow,mul_one] using h.recover c

#print axioms third
#print axioms test
#print axioms solve

end Chart.Ready

end ThreeCubesResearch.VT
