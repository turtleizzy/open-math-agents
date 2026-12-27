import FormalConjectures.Wikipedia.SumOfThreeCubes

/-! Transfers from split cubic forms to a sum of three integer cubes.
The third parameter can be shifted while preserving the split factors. -/

namespace ThreeCubesResearch.ID

variable {n a t c l d u v m : ℤ}

/-- The polynomial identity behind the transfer, allowing an arbitrary shift. -/
theorem shift_discriminant (a t c l d : ℤ) :
    4*(t-3*a^2*c)^3 + c*(c^2+3*((6*a^3+l)*c-3*a*t)^2) =
    4*t^3+c*((d*c)^2-(3*a*t+3*l*c)^2) +
      c^3*(1+36*a^3*l+12*l^2-d^2) := by ring

theorem split_shift (hd : d^2 = 1+36*a^3*l+12*l^2)
    (h : 4*n=4*t^3+c*((d*c)^2-(3*a*t+3*l*c)^2))
    (hp : c ≡ a*t+l*c [ZMOD 2]) :
    SumOfThreeCubes.IsSumOfThreeCubes n := by
  let x := t-3*a^2*c
  let A := (6*a^3+l)*c-3*a*t
  have hmain : 4*x^3+c*(c^2+3*A^2)=4*n := by
    unfold x A
    rw [shift_discriminant a t c l d, ← h, hd]
    ring
  let y := (c+A)/2
  have he : A=2*y-c := by
    change c % 2 = (a*t+l*c) % 2 at hp
    have : c+A=(c-(a*t+l*c))+2*(3*a^3*c-a*t+l*c) := by unfold A; ring
    unfold y
    omega
  rw [he] at hmain
  exact ⟨x,y,c-y,by linarith only [hmain]⟩

theorem split_base (h : 4*n=4*t^3+c^3-9*a^2*t^2*c)
    (hp : c ≡ a*t [ZMOD 2]) :
    SumOfThreeCubes.IsSumOfThreeCubes n := by
  apply split_shift (t:=t) (c:=c) (a:=a) (d:=1) (l:=0)
  · ring
  · rw [h]
    ring
  · simpa using hp

/-- The split form needs no parity test when the two factors are integral. -/
theorem split_product (hm : m*(m+1)=9*a^3*l+3*l^2)
    (hc : (1+2*m)*c=u+v) (hs : u-v=3*a*t+3*l*c)
    (hn : n=t^3+c*u*v) :
    SumOfThreeCubes.IsSumOfThreeCubes n := by
  apply split_shift (a:=a) (l:=l) (d:=1+2*m) (t:=t) (c:=c)
  · linear_combination 4 * hm
  · rw [hc, ← hs, hn]
    ring
  · change c % 2 = (a*t+l*c) % 2
    have hc' : c+2*(m*c)=u+v := by linear_combination hc
    have hs' : u-v=3*(a*t)+3*(l*c) := by linear_combination hs
    omega

theorem split_simple (hn : n=t^3+u*v*(u+v)) (hs : u-v=3*a*t) :
    SumOfThreeCubes.IsSumOfThreeCubes n := by
  apply split_product (a:=a) (l:=0) (m:=0) (c:=u+v) (t:=t) (u:=u) (v:=v)
  · ring
  · ring
  · simpa using hs
  · rw [hn]
    ring

theorem split_second (hc : (7-36*a^3)*c=u+v)
    (hs : u-v=3*a*t+3*(2-12*a^3)*c)
    (hn : n=t^3+c*u*v) :
    SumOfThreeCubes.IsSumOfThreeCubes n := by
  apply split_product (a:=a) (l:=2-12*a^3) (m:=3-18*a^3) (c:=c)
    (t:=t) (u:=u) (v:=v) _ _ hs hn
  · ring
  · linear_combination hc

#print axioms shift_discriminant
#print axioms split_shift
#print axioms split_base
#print axioms split_product
#print axioms split_simple
#print axioms split_second
end ThreeCubesResearch.ID
