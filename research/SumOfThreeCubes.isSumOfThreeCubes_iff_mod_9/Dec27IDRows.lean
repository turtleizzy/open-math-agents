import Dec27GERows
import Dec27IDSplit

/-! Explicit unbalanced rows with small square displacement. -/

namespace ThreeCubesResearch.ID

open ThreeCubesResearch.Dec27GE

variable {n t a c x A j : ℤ}

/-- The shift transports a split cubic defect to the square displacement. -/
theorem shifted_row (hn : 4*n=4*t^3+c^3-9*a^2*t^2*c-12*c*j)
    (hx : x=t-3*a^2*c) (hA : A=6*a^3*c-3*a*t)
    (hp : A ≡ c [ZMOD 2]) :
    Row n x c (A^2-4*j) ∧ ∃ y z : ℤ, y+z=c ∧ y-z=A ∧
      x^3+y^3+z^3=n+3*c*j := by
  have hk : 3*c*(A^2-4*j)=4*(n-x^3)-c^3 := by
    rw [hx,hA]
    linear_combination -hn
  let y := (c+A)/2
  have he : A=2*y-c := by
    change A % 2 = c % 2 at hp
    unfold y
    omega
  refine ⟨⟨?_,hk⟩, y,c-y, by ring, by omega, ?_⟩
  · exact Int.modEq_iff_dvd.mpr ⟨c*y-y^2+j,by rw [he];ring⟩
  rw [he] at hk
  linarith only [hk]

private theorem choose_parameter (n B : ℤ) :
    ∃ t : ℤ, t < -B ∧ t < 0 ∧ t < n ∧
      t%2=n%2 ∧ t%3 ≠ 0 ∧ t%3 ≠ n%3 := by
  let k := 3*n - 6*(|n|+|B|+1)
  have hk : k < -B-3 ∧ k < -3 ∧ k < n-3 := by
    have h1 := le_abs_self n
    have h2 := le_abs_self B
    have h3 := abs_nonneg n
    have h4 := abs_nonneg B
    unfold k
    omega
  by_cases hn : n%3=2
  · exact ⟨k-2, by unfold k;omega⟩
  exact ⟨k+2, by unfold k;omega⟩

private theorem parameter_conditions (ht : t%2=n%2) (hu : t%3≠0) (hv : t%3≠n%3)
    (hc : c=n-t^3) :
    ∃ a j : ℤ, 3*a=1-t^2 ∧ -12*j=(t-n)*(2*c+t-n)+4 ∧
      6*a^3*c-3*a*t ≡ c [ZMOD 2] := by
  have hts : t^2%3=1 := by
    rw [sq,Int.mul_emod]
    rcases (show t%3=1 ∨ t%3=2 by omega) with h|h <;> rw [h] <;> decide
  have htc : t^3%3=t%3 := by
    rw [show t^3=t^2*t by ring,Int.mul_emod,hts,one_mul]
    omega
  have hte : t^3%2=t%2 := by
    rw [show t^3=t*t*t by ring,Int.mul_emod,Int.mul_emod t t]
    rcases (show t%2=0 ∨ t%2=1 by omega) with h|h <;> rw [h] <;> decide
  have hcs : c^2%3=1 := by
    rw [sq,Int.mul_emod]
    rcases (show c%3=1 ∨ c%3=2 by omega) with h|h <;> rw [h] <;> decide
  let a := (1-t^2)/3
  have ha : 3*a=1-t^2 := by unfold a;omega
  have he : (t-n)*(2*c+t-n)+4=9*a^2*t^2-c^2+4 := by
    rw [show 9*a^2*t^2=(3*a*t)^2 by ring,ha,hc]
    ring
  have he4 : ((t-n)*(2*c+t-n)+4)%4=0 := by
    let r := (t-n)/2
    rw [show (t-n)*(2*c+t-n)+4=4*(r*(c+r)+1) by
      rw [show 2*c+t-n=2*c+(t-n) by ring,show t-n=2*r by unfold r;omega]
      ring]
    omega
  have he3 : ((t-n)*(2*c+t-n)+4)%3=0 := by
    rw [he,show 9*a^2*t^2=3*(3*a^2*t^2) by ring]
    omega
  refine ⟨a,-((t-n)*(2*c+t-n)+4)/12,ha,by omega,?_⟩
  change (6*a^3*c-3*a*t)%2=c%2
  rw [ha,show 6*a^3*c-(1-t^2)*t=2*(3*a^3*c)-t+t^3 by ring]
  omega

theorem small_displacement (n B : ℤ) :
    ∃ t a c x A K j : ℤ, t < -B ∧ 3*a=1-t^2 ∧ c=n-t^3 ∧ 0<c ∧
      x=t-3*a^2*c ∧ A=6*a^3*c-3*a*t ∧
      Row n x c K ∧ K+4*j=A^2 ∧ -12*j=(t-n)*(2*c+t-n)+4 ∧
      ∃ y z : ℤ, y+z=c ∧ y-z=A ∧ x^3+y^3+z^3=n+3*c*j := by
  obtain ⟨t,hB,ht,htn,ht2,ht3,htn3⟩ := choose_parameter n B
  let c := n-t^3
  obtain ⟨a,j,ha,hj,hp⟩ := parameter_conditions ht2 ht3 htn3 (rfl : c=n-t^3)
  have hc : 0<c := by
    have h : 0 ≤ (1-t^2)*t :=
      mul_nonneg_of_nonpos_of_nonpos (by nlinarith) ht.le
    unfold c
    nlinarith only [h,htn]
  have he : -12*j=9*a^2*t^2-c^2+4 := by
    rw [hj,show 9*a^2*t^2=(3*a*t)^2 by ring,ha]
    unfold c
    ring
  have hn : 4*n=4*t^3+c^3-9*a^2*t^2*c-12*c*j := by
    unfold c at he ⊢
    linear_combination -(n-t^3)*he
  obtain ⟨hr,hsol⟩ := shifted_row hn rfl rfl hp
  exact ⟨t,a,c,_,_,_,j,hB,ha,rfl,hc,rfl,rfl,hr,by ring,hj,hsol⟩

#print axioms shifted_row
#print axioms small_displacement
end ThreeCubesResearch.ID
