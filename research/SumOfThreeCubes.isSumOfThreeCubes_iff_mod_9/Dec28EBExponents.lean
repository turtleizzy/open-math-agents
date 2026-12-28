import Dec28EBShift

namespace ThreeCubesResearch.QuadraticContact

local notation "v" => padicValRat 3
local instance : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩

variable {p w x y D R T : ℚ} {i j k : ℤ}

theorem orderU {S z : ℚ} (r : E S i) (b : E z j) (g : 2≤j) (l : j < i) :
    E (U (S-1) (S-2) (z+1)) j := by
  have e0 := r.lower (j:=j+1) (by omega)
  have e1' := (r.pow 2).lower (j:=j+1) (by omega)
  have e2' := ((e8.mul r).mul b).lower (j:=j+1) (by omega)
  have e3' := ((e4.mul r).mul (b.pow 2)).lower (j:=j+1) (by omega)
  have c : H (10:ℚ) 0 := by simpa using integral 10
  have e4' := (c.mul (b.pow 2).high).lower (j:=j+1) (by omega)
  have e5' := (e6.mul (b.pow 3)).lower (j:=j+1) (by omega)
  have t := ((((e0.add e1').add e2').add e3').add e4').add e5'
  exact (((e2.mul b).plus t (by omega)).shift (by omega : _ = j)).ofEq (by unfold U;ring)

theorem orderW (d : E D 0) (t : H T 0) : E (W D T) 0 := by
  have a := (e9.high.mul (t.pow 2)).lower (j:=1) (by decide)
  have b := (e3.high.mul d.high).mul t
  exact (((d.pow 2).neg.after (a.add b) (by decide))).ofEq (by unfold W;ring)

structure Shape (p T : ℚ) (s h : ℤ) : Prop where
  regular : E p 0
  minus : H (p+1) 1
  top : E (p^3+1) s
  bottom : E (p^3-1) 0
  line : E T 0
  near : E (T-1) h
  size : 2≤h
  gap : h<s
  step : h=2 ∨ s=h+1
  uval : E (U (p^3) (p^3-1) T) h
  vval : E (V (p^3) (p^3-1) T) (2*h+1)

theorem shape (np : p≠0) (kp : 0≤v p) (ns : p^3+1≠0) (u : U (p^3) (p^3-1) T≠0)
    (f : F (p^3) (p^3-1) T=0) : ∃ s h : ℤ, Shape p T s h := by
  obtain ⟨nd,nt⟩ := regular (pow_ne_zero 3 np) f u
  have r := ((order np).pow 3).lower (j:=0) (by omega)
  have d := r.sub e1.high
  have kp' := integral_T r d f (order nt)
  have a := (order np).shift (unit_p (order np) (order nt) kp kp' f)
  have dd := (order nd).shift (unit_D (order nd) (order nt) (a.pow 3)
    ((order nd).full d) kp' f)
  have hi := unit_line a dd ((order nt).lower kp') f
  have t := (e1.plus hi (by decide)).ofEq (show 1+(T-1)=T by ring)
  obtain ⟨q,y⟩ := unitPlus a dd
  have z := order ns
  obtain ⟨j,b,g,l,w⟩ := spacing z hi (z.full y)
    (show F (p^3+1-1) (p^3+1-2) (T-1+1)=0 by
      rw [show p^3+1-1=p^3 by ring,show p^3+1-2=p^3-1 by ring,sub_add_cancel];exact f)
  have ju := orderU z b g l
  rw [show p^3+1-1=p^3 by ring,show p^3+1-2=p^3-1 by ring,sub_add_cancel] at ju
  refine ⟨_,_,a,q,z,dd,t,b,g,l,w,ju,?_⟩
  have nw := orderW dd t.high
  have e := identity (p^3) T
  rw [f] at e
  have eq := sub_eq_zero.mp e
  have m := (e3.mul (ju.pow 2)).ofEq eq
  have nv := (mul_ne_zero_iff.mp m.ne).2
  have h := (nw.mul (order nv)).same m
  exact (order nv).shift (by omega)

#print axioms shape

end ThreeCubesResearch.QuadraticContact
