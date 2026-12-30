import Dec30PellGridRoots

/-! Existence of the split coordinates from a square root of the Pell discriminant at any good split prime. -/
namespace ThreeCubesResearch.PellGrid

open NX.Toric

set_option maxHeartbeats 1600000

variable {n : ℤ} {P : Test}

namespace Seed
variable (s : Seed n P)

variable {p : ℕ} [Fact p.Prime]

structure Split (p : ℕ) [Fact p.Prime] (r : ZMod p) where
  x : ZMod p
  y : ZMod p
  w : ZMod p
  start : ZMod p
  good : s.Good p
  level : (n:ZMod p)≠0
  rn : r≠0
  rr : r^2=(discr s.u s.v:ZMod p)
  xn : x≠0
  yn : y≠0
  different : x≠y
  wn : w≠0
  es : x+y= -1
  pr : x*y=w^3
  l : (ell s.u s.v:ZMod p)=(s.v:ZMod p)^3*(x-y)^2
  e : r=(s.v:ZMod p)^2*(x-y)
  sn : start≠0
  first : value r (s.walk 0)=2*(s.v:ZMod p)^3*n*x*start
  second : value (-r) (s.walk 0)*start=2*(s.v:ZMod p)^3*n*y

theorem split (g : s.Good p) (nn : (n:ZMod p)≠0) (un : (s.u:ZMod p)≠0)
    {r : ZMod p} (rr : r^2=(discr s.u s.v:ZMod p)) :
    Nonempty (s.Split p r) := by
  have eq : r^2=(s.v:ZMod p)*ell s.u s.v := by rw [rr];simp [discr,ell]
  have rn : r≠0 := by
    intro e
    rw [e,zero_pow (by decide : (2:ℕ)≠0)] at eq
    exact mul_ne_zero g.vp g.lp eq.symm
  obtain ⟨x,y,w,xn,yn,ne,wn,es,pr,e,l,h⟩ :=
    roots un g.vp (by simp [ell]) eq g.two rn
  have a : value r (s.walk 0)*value (-r) (s.walk 0)=4*(s.v:ZMod p)^6*n^2*(x*y) := by
    have j : ((s.walk 0).1:ZMod p)^2-(discr s.u s.v:ZMod p)*(s.walk 0).2^2=
        4*(s.v:ZMod p)^3*s.u^3*n^2 := by
      simpa using congrArg (fun z : ℤ => (z:ZMod p)) (s.orbit 0).1
    unfold value
    rw [pr]
    rw [← e] at j
    linear_combination j - ((s.walk 0).2:ZMod p)^2*rr
  obtain ⟨z,zn,i,j⟩ := anchor g.vp nn xn yn g.two a
  exact ⟨⟨x,y,w,z,g,nn,rn,rr,xn,yn,ne,wn,es,pr,l,h,zn,i,j⟩⟩

#print axioms split
end Seed

end ThreeCubesResearch.PellGrid
