import Dec27CyTwo

/-! No nonzero direction can kill both the cubic and the quadratic terms. -/
namespace ThreeCubesResearch.CycleMatrix
open ThreeFactors NormGrid
noncomputable section

variable {n k l m e d x y z : ℤ} {A B C U V W : Vec ℤ}

def plus3 (P Q R : Vec ℤ) : Vec ℤ :=
  ⟨P.r+Q.r+R.r,P.s+Q.s+R.s,P.t+Q.t+R.t⟩

def mixed (n : ℤ) (A B C U V W : Vec ℤ) :=
  plus3 (triple n U V C) (triple n V W A) (triple n W U B)

def midway (n k l m : ℤ) (A B C U V W : Vec ℤ) :=
  3*(polar n k A U).r+3*(polar n l B V).r+3*(polar n m C W).r

theorem nullL : triple n null A B=null := by
  apply Vec.ext <;> simp [triple,mul,null]

theorem nullR : triple n A null B=null := by
  apply Vec.ext <;> simp [triple,mul,null]

theorem nullPolar : polar n k A null=null := by
  apply Vec.ext <;> simp [polar,mul,adj,sc,null]

theorem nullN : N n null=0 := by simp [N,null]

theorem nullr : null.r=0 := rfl
theorem nulls : null.s=0 := rfl
theorem nullt : null.t=0 := rfl

theorem clear (hn : ReciprocalPlane.Noncube n) (h3 : Once n)
    (hd : d≠0) (hk : k≠0) (hl : l≠0) (hm : m≠0) (he : e^3=3*k*l*m)
    (hx : k*N n A=d*x) (hy : l*N n B=d*y) (hz : m*N n C=d*z)
    (ux : ¬3∣x) (uy : ¬3∣y) (uz : ¬3∣z)
    (p3 : (triple n U V W).s=0) (q3 : (triple n U V W).t=0)
    (r3 : k*N n U+l*N n V+m*N n W=2*(e*(triple n U V W).r))
    (p2 : (mixed n A B C U V W).s=0) (q2 : (mixed n A B C U V W).t=0)
    (r2 : midway n k l m A B C U V W=2*(e*(mixed n A B C U V W).r)) :
    U=null ∧ V=null ∧ W=null := by
  obtain ⟨hh,hz0⟩ := lead_zero (scalar he p3 q3) r3
  rcases hz0 with u|v|w
  · obtain rfl := zero_vec hn hk u
    simp only [mixed,plus3,nullL,nullR,nullPolar,nullr,nulls,nullt,zero_add,add_zero,
      midway,nullN,mul_zero] at p2 q2 r2 hh
    exact ⟨rfl,two_clear hn h3 hd hl hm (by linear_combination he : e^3=3*l*m*k)
      hy hz hx ux hh p2 q2 r2⟩
  · obtain rfl := zero_vec hn hl v
    simp only [mixed,plus3,nullL,nullR,nullPolar,nullr,nulls,nullt,zero_add,add_zero,
      midway,nullN,mul_zero] at p2 q2 r2 hh
    obtain ⟨hW,hU⟩ := two_clear hn h3 hd hm hk (by linear_combination he : e^3=3*m*k*l)
      hz hx hy uy (by linarith only [hh]) p2 q2 (by linarith only [r2])
    exact ⟨hU,rfl,hW⟩
  obtain rfl := zero_vec hn hm w
  simp only [mixed,plus3,nullL,nullR,nullPolar,nullr,nulls,nullt,add_zero,
    midway,nullN,mul_zero] at p2 q2 r2 hh
  obtain ⟨hU,hV⟩ := two_clear hn h3 hd hk hl he hx hy hz uz hh p2 q2 r2
  exact ⟨hU,hV,rfl⟩

#print axioms clear

end
end ThreeCubesResearch.CycleMatrix
