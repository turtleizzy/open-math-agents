import Dec30VTWeight

/-! A stronger congruence for whole orbits. Centered representatives are unique up to swapping A and B. -/
namespace ThreeCubesResearch.VT.Index

open NX.Toric PellGrid

set_option maxHeartbeats 2400000

variable {n u v K x y e a b c A B C : ℤ} {P : Test}

namespace Space

theorem sharpen {m U V d : ℤ}
    (h : U^2-d*V^2=1) (w : 2*m ∣ U-1) (z : 2*m ∣ V) :
    2*m^2 ∣ U-1 := by
  obtain ⟨l,t⟩ := w
  obtain ⟨j,rfl⟩ := z
  have t' : U=1+2*m*l := by linear_combination t
  rw [t'] at h
  refine ⟨d*j^2-l^2,?_⟩
  apply mul_left_cancel₀ (by decide : (2:ℤ)≠0)
  linear_combination h+2*t

theorem motion (r : ell u v≠0)
    (h : X n u v C=(1+2*(ell u v*v*n*K)^2*x)*X n u v c+
      discr u v*(2*(ell u v*v*n*K)*y)*Y v a b) :
    2*(ell u v*v^2*n*K)∣C-c := by
  refine ⟨n*K*x*X n u v c+v*y*(a-b),?_⟩
  apply mul_left_cancel₀ r
  unfold X Y discr ell at *
  linear_combination h

theorem unique (x : |a| < |e|) (y : |b| < |e|) (z : 2*e∣a-b) : a=b := by
  by_contra t
  have l := Nat.le_of_dvd (Int.natAbs_pos.mpr (sub_ne_zero.mpr t))
    (Int.natAbs_dvd_natAbs.mpr z)
  have k : |2*e| ≤ |a-b| := by simpa using (show ((2*e).natAbs:ℤ) ≤ (a-b).natAbs by exact_mod_cast l)
  rw [abs_mul,abs_of_pos (by decide : (0:ℤ)<2)] at k
  have q := abs_sub_le a 0 b
  rw [sub_zero,zero_sub,abs_neg] at q
  linarith only [k,q,x,y]

theorem equal (l : a+b=A+B) (m : a*b=A*B) :
    (a=A ∧ b=B) ∨ (a=B ∧ b=A) := by
  have t : (a-A)*(a-B)=0 := by linear_combination a*l-m
  rcases mul_eq_zero.mp t with h|h
  · left; constructor <;> omega
  right; constructor <;> omega

end Space

variable (s : Seed n P)

def radius := ell s.u s.v*s.v^2*n*s.K

def Small (j : ℕ) := |(point s j).c| < |radius s|

theorem rigid (j : ℕ) : 2*radius s∣(point s j).c-s.c := by
  induction j with
  | zero => rw [(start s).2.2,sub_self]; exact dvd_zero _
  | succ j ih =>
    let o := point s j
    let g := point s (j+1)
    let m := ell s.u s.v*s.v*n*s.K
    have t : 2*ell s.u s.v*s.v*(n*s.K)=2*m := by unfold m;ring
    have z := s.hV
    have w := s.hU
    rw [t] at z w
    obtain ⟨x,w⟩ := Space.sharpen s.norm w z
    obtain ⟨y,z⟩ := z
    have q : X n s.u s.v g.c=s.U*X n s.u s.v o.c+discr s.u s.v*s.V*Y s.v o.a o.b := by
      rw [g.x,o.x,o.y]
      rfl
    rw [show s.U=1+2*m^2*x by omega,z] at q
    have k : 2*radius s∣g.c-o.c := Space.motion s.signs.1.ne' q
    simpa only [o,g,sub_add_sub_cancel] using dvd_add k ih

theorem center {i j : ℕ} (x : Small s i) (y : Small s j) :
    (point s i).c=(point s j).c ∧
    (((point s i).a=(point s j).a ∧ (point s i).b=(point s j).b) ∨
    ((point s i).a=(point s j).b ∧ (point s i).b=(point s j).a)) := by
  let o := point s i
  let g := point s j
  have d : 2*radius s∣o.c-g.c := by
    simpa only [sub_sub_sub_cancel_right] using dvd_sub (rigid s i) (rigid s j)
  have c : o.c=g.c := Space.unique x y d
  refine ⟨c,Space.equal ?_ ?_⟩
  · change o.a+o.b=g.a+g.b
    linarith only [o.mixed.row.level,g.mixed.row.level,c]
  apply mul_left_cancel₀ (pow_ne_zero 3 s.pos.ne')
  rw [←mul_assoc,←mul_assoc,sphere s i,sphere s j,c]

#print axioms rigid
#print axioms center

end ThreeCubesResearch.VT.Index
