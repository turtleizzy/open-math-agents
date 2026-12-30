import Dec30NXDuoLocal
import Dec30NXTorDensity

/-! At nonzero coordinates the simultaneous conditions at all powers are open on the integral points. -/

namespace ThreeCubesResearch.NX

set_option maxHeartbeats 2000000

namespace Toric

variable {x y m n z : ℤ}

theorem Local.mul (a : Local m x) (b : Local m y) : Local m (x*y) := by
  intro k
  obtain ⟨u,i,hi⟩ := a k
  obtain ⟨v,j,hj⟩ := b k
  exact ⟨u*v,y*i+u^3*j,by linear_combination y*hi+u^3*hj⟩

theorem Local.minus (a : Local m x) : Local (-m) x := by
  intro k
  obtain ⟨u,i,hi⟩ := a k
  refine ⟨u,(-1)^k*i,?_⟩
  rw [hi,← mul_assoc,← mul_pow,show -m * -1=m by ring]

structure Matches (n x : ℤ) : Prop where
  nz : x≠0
  ram : Local 3 x
  tame : Local n (4*x)

theorem Matches.minus (a : Matches n x) : Matches (-n) (-x) := by
  exact ⟨neg_ne_zero.mpr a.nz,a.ram.neg,by rw [mul_neg];exact a.tame.minus.neg⟩

theorem Matches.congr (a : Matches n x) (h : IsCoprime 3 n)
    (u : 9*n*x ∣ y-x) : Matches n y := by
  obtain ⟨t,ht⟩ := u
  let z := 1+9*n*t
  have hy : y=x*z := by unfold z;linear_combination ht
  have zn : z≠0 := by rw [show z=1+9*(n*t) by unfold z;ring]; omega
  have r : Local 3 z := three ⟨n*t,by unfold z;ring⟩
  have l : Local n z := away ⟨9*t,by unfold z;ring⟩ h
  rw [hy]
  exact ⟨mul_ne_zero a.nz zn,a.ram.mul r,by rw [← mul_assoc]; exact a.tame.mul l⟩

def Checked (n : ℤ) : Test :=
  fun a b c _ => Matches n a ∧ Matches n b ∧ Matches n c

theorem checked_stable (hn : n≠0) (h : IsCoprime 3 n) : Stable (Checked n) := by
  constructor
  · exact fun v => ⟨v.2.1,v.1,v.2.2⟩
  · exact fun v => ⟨v.2.2,v.2.1,v.1⟩
  intro a b c _ v
  obtain ⟨i,j,k⟩ := v
  have an := i.nz
  have bn := j.nz
  have cn := k.nz
  refine ⟨9*n*a*b*c,by positivity,?_⟩
  intro A B C _ ha hb hc _
  exact ⟨i.congr h ((show 9*n*a ∣ 9*n*a*b*c from ⟨b*c,by ring⟩).trans ha),
    j.congr h ((show 9*n*b ∣ 9*n*a*b*c from ⟨a*c,by ring⟩).trans hb),
    k.congr h ((show 9*n*c ∣ 9*n*a*b*c from ⟨a*b,by ring⟩).trans hc)⟩

#print axioms Matches.congr
#print axioms checked_stable

end Toric

end ThreeCubesResearch.NX
