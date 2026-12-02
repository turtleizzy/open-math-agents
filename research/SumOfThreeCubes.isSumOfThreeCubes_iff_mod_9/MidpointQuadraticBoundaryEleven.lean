import MidpointRealChamber

/-! A residue class at eleven that excludes non-diagonal conjugate traces
on the Fermat boundary for extensions of residual degree at most two. -/
namespace ThreeCubesResearch.MidpointQuadraticBoundaryEleven

theorem no_mixed_traces {K : Type*} [Field K] (char : (11:K)=0)
    {k l x y z : K} (degree : l^121=l)
    (one : (l+3)*x=k+3) (two : 3*(l-1)*y=l*k-1) (three : 8*z=l+3*k)
    (sum : 28*(x+y+z)=27*k) (pairs : 28*(x*y+x*z+y*z)=9*k^2) : False := by
  have hz : z=-k - 4*l := by
    linear_combination (7)*three + (2*k + l - 5*z)*char
  have hs : x+y=4*l := by
    linear_combination (2)*sum + (-1)*hz + (5*k - 5*x - 5*y - 5*z)*char
  have hx : x=k*l + 3*k - l^2 + l + 8 := by
    linear_combination (3)*one + (1)*two + (3 - 3*l)*hs + (-l^2 + l - x)*char
  have hy : y=-k*l - 3*k + l^2 + 3*l - 8 := by
    linear_combination (1)*hs + (-1)*hx
  rw [hx] at one
  rw [hx,hy,hz] at pairs
  have hf : k*l^2 - 5*k*l - 3*k - l^3 - 2*l^2 - 1=0 := by
    linear_combination (1)*one + (-k*l - k - l - 2)*char
  have hg : -4*k^2 + 3*k - 4*l^2 + 3*l + 1=0 := by
    linear_combination (1)*pairs + (-5*k + 5*l)*hf + (3*k^2*l^2 + 13*k^2*l + 22*k^2 - 6*k*l^3 - 19*k*l^2 + 37*k*l + 122*k + 3*l^4 + 6*l^3 - 8*l^2 - 40*l + 163)*char
  have root : l^6 - l^5 - 3*l^4 + 4*l^3 + 3*l^2 + 3*l - 5=0 := by
    linear_combination (4*l^4 - 40*l^3 + 76*l^2 + 120*l + 36)*hg + (16*k*l^2 - 80*k*l - 48*k + 16*l^3 + 20*l^2 + 60*l + 52)*hf + (3*l^6 - 11*l^5 + 47*l^4 + 44*l^3 - 15*l^2 - 15*l + 1)*char
  have pow8 : l^8=3*l^5 + 5*l^4 + l^2 + 4*l - 2 := by
    rw [show 8=4+4 by decide,pow_add]
    linear_combination (l^2 + l + 4)*root + (-2*l^3 - l^2 - l + 2)*char
  have pow16 : l^16=4*l^5 - 5*l^4 + 3*l^3 - 5*l^2 + l - 4 := by
    rw [show 16=8+8 by decide,pow_add,pow8]
    linear_combination (-2*l^4 - 5*l^3 + 3*l^2 + 2*l + 5)*root + (l^10 + 3*l^9 + l^8 + 6*l^6 + 4*l^5 - l^4 - 5*l^3 + l^2 - 2*l + 3)*char
  have pow32 : l^32=l^5 - 5*l^4 + 3*l^3 + 4*l^2 - 2 := by
    rw [show 32=16+16 by decide,pow_add,pow16]
    linear_combination (5*l^4 - 2*l^3 - 4*l^2 - l + 3)*root + (l^10 - 3*l^9 + 6*l^8 - 9*l^7 + 4*l^6 - 6*l^5 + 12*l^4 - 4*l^3 + l^2 - 2*l + 3)*char
  have pow64 : l^64=-3*l^5 - l^4 - 2*l^3 + 2*l^2 - l - 4 := by
    rw [show 64=32+32 by decide,pow_add,pow32]
    linear_combination (l^4 + 2*l^3 + 3*l^2 + 5*l + 5)*root + (-l^9 + 3*l^8 - 2*l^7 - 3*l^6 + 2*l^5 + 2*l^4 - 4*l^3 - 3*l^2 + l + 3)*char
  have pow96 : l^96=4*l^5 + 2*l^4 - 5*l^3 + 2*l^2 - 4*l + 1 := by
    rw [show 96=64+32 by decide,pow_add,pow64,pow32]
    linear_combination (-3*l^4 - 4*l^2 + 5*l + 3)*root + (l^9 - l^8 - 2*l^6 + 4*l^5 + l^4 - 2*l^3 - 6*l^2 + 2*l + 2)*char
  have pow112 : l^112=5*l^5 - 3*l^4 + 3*l^3 - 2*l^2 + 2*l := by
    rw [show 112=96+16 by decide,pow_add,pow96,pow16]
    linear_combination (5*l^4 + 4*l^3 + l^2 + l + 3)*root + (l^10 - l^9 + l^7 - 7*l^6 + l^5 - 2*l^4 + 4*l^3 - 2*l^2 + l + 1)*char
  have pow120 : l^120=-4*l^5 - 2*l^4 - 2*l^3 + 4*l^2 + 2*l - 3 := by
    rw [show 120=112+8 by decide,pow_add,pow112,pow8]
    linear_combination (4*l^4 - 2*l^3 + 4*l^2 - 4*l - 5)*root + (l^10 + 2*l^9 + 2*l^6 - 4*l^5 + 3*l^4 + 5*l^2 - l - 2)*char
  have pow121 : l^121=5*l^5 - 3*l^4 - 2*l^3 + 3*l^2 - 2*l + 2 := by
    rw [show 121=120+1 by decide,pow_add,pow_one,pow120]
    linear_combination (-4)*root + (-l^5 - l^4 + 2*l^3 + l^2 + l - 2)*char
  rw [pow121] at degree
  apply one_ne_zero (α:=K)
  linear_combination (-l^4 + 5*l^3 - l^2 + 4*l - 2)*root + (-2*l^5 + 2*l^4 + l^3 + l^2 - 2*l + 1)*degree + (l^10 - 2*l^9 + 2*l^7 - l^6 - 4*l^4 + 3*l^3 - 2*l^2 + 3*l - 1)*char

theorem richmond_class (n : ZMod 11) :
    let t := 3*n
    let D := t^2-t+1
    let a := (t+1)*D
    let b := 3*t-a
    let c := 3*t*(1-t)
    3*D≠0 ∧ ∃ S : ZMod 11,S≠0 ∧ S^2=9*(b+9*c)^2-12*(b^2+3*c^2)*28 := by
  fin_cases n <;> decide +kernel

#print axioms no_mixed_traces
#print axioms richmond_class
end ThreeCubesResearch.MidpointQuadraticBoundaryEleven
