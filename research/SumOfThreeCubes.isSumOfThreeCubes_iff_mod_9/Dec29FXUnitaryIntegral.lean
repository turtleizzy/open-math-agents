import Dec29FXUnitaryBase

/-! Divisibility of the denominator-cleared conjugating matrix.
The two divisibilities of evaluations use the cubic and adjugate
calculations of Dec26GridCubic. -/

namespace ThreeCubesResearch.FX.Unitary

open NormGrid Matrix

variable {R : Type*} [CommRing R]
variable {w z x n b B e : R} {h d : Vec R}

def pick (n : R) (a : Vec R) (j : Fin 3) : Vec R :=
  ⟨C n a 2 j,C n a 0 j,C n a 1 j⟩

theorem pick_mul (n : R) (a d : Vec R) (j : Fin 3) :
    pick n (mul n a d) j = mul n a (pick n d j) := by
  unfold pick
  rw [←comp_C]
  apply Vec.ext <;> simp [C,mul,mul_apply,Fin.sum_univ_three] <;> ring

theorem pick_sc (n k : R) (d : Vec R) (j : Fin 3) :
    pick n (sc k d) j=sc k (pick n d j) := by
  fin_cases j <;> apply Vec.ext <;> simp [C,pick,sc] <;> ring

theorem mul_assoc (n : R) (a d h : Vec R) :
    mul n (mul n a d) h=mul n a (mul n d h) := by
  apply Vec.ext <;> simp only [mul] <;> ring

def block (n ε : R) (h d : Vec R) := sc ε (mul n h (adj n d))

theorem eval_pick (hz : B ∣ n-z^3) (hh : B ∣ ev z h) (ε : R)
    (d : Vec R) (j : Fin 3) :
    B ∣ ev z (pick n (block n ε h d) j) := by
  rw [block,pick_sc,pick_mul]
  have aux (a : Vec R) : ev z (sc ε a) = ε * ev z a := by
    unfold ev sc
    simp only
    ring
  rw [aux,eval_mul]
  exact dvd_mul_of_dvd_right
    (dvd_add (dvd_mul_of_dvd_left hh _) (dvd_mul_of_dvd_left hz _)) _

theorem mod_pick (hw : b ∣ n-w^3) (hd : b ∣ ev w d) (ε : R)
    (h : Vec R) (j : Fin 3) :
    ∃ a, mul n (thetaSub w) (pick n (block n ε h d) j)=sc b a := by
  obtain ⟨a,t⟩ := divides_adjoint hw hd
  refine ⟨sc ε (mul n a (pick n h j)),?_⟩
  rw [block,NormGrid.mul_comm n h (adj n d),pick_sc,pick_mul]
  rw [NormGrid.mul_comm, mul_sc, NormGrid.mul_comm n _ (thetaSub w)]
  rw [←mul_assoc,t,mul_sc]
  apply Vec.ext <;> simp [sc] <;> ring

theorem first_last (s : w+z+1=0) (p : w*z=1)
    {a : Vec R} (f : ∃ r, mul n (thetaSub (w*x)) a=sc b r) :
    b ∣ a.s-w*x*a.t ∧ b ∣ ev (z*x) a := by
  obtain ⟨r,t⟩ := f
  have t₁ := congrArg Vec.s t
  have t₂ := congrArg Vec.t t
  simp [thetaSub,mul,sc] at t₁ t₂
  refine ⟨⟨r.t,by linear_combination t₂⟩,r.s - x*r.t,?_⟩
  have sq : z^2=w := omega_sq (by rw [add_comm z w]; exact s)
       (by rw [_root_.mul_comm]; exact p)
  unfold ev
  linear_combination t₁ - x*t₂ + x*a.s*s + x^2*a.t*sq

theorem divisible (s : w+z+1=0) (p : w*z=1) (eq : x^3+e*b*B=n)
    (cop : IsCoprime b B) (hh : B ∣ ev (z*x) h) (hd : b ∣ ev (w*x) d)
    (ε : R) (i j : Fin 3) :
    b*B ∣ (P w z x b B*C n (block n ε h d)) i j := by
  have wu : b ∣ n-(w*x)^3 := by
    rw [mul_pow,omega_cube s p,one_mul,←eq]
    exact ⟨e*B,by ring⟩
  have zu : B ∣ n-(z*x)^3 := by
    rw [mul_pow,omega_cube (by rw [add_comm z w]; exact s)
      (by rw [_root_.mul_comm]; exact p),one_mul,←eq]
    exact ⟨e*b,by ring⟩
  have u := first_last s p (mod_pick wu hd ε h j)
  have v := eval_pick zu hh ε d j
  let t := block n ε h d
  let a := pick n t j
  have ht : C n t 0 j=a.s := rfl
  have hu : C n t 1 j=a.t := rfl
  have hv : C n t 2 j=a.r := rfl
  change b*B ∣ (P w z x b B*C n t) i j
  fin_cases i <;> simp only [P,mul_apply,Fin.sum_univ_three,ht,hu,hv] <;> simp
  · convert mul_dvd_mul u.1 (dvd_refl B) using 1
    change B*a.s + -(B*w*x*a.t)=(a.s-w*x*a.t)*B
    ring
  · convert cop.mul_dvd u.2 v using 1
    change z*x*a.s+w*x^2*a.t+a.r=ev (z*x) a
    have sq : z^2=w := omega_sq (by rw [add_comm z w]; exact s)
       (by rw [_root_.mul_comm]; exact p)
    unfold ev
    linear_combination -x^2*a.t*sq

#print axioms eval_pick
#print axioms mod_pick
#print axioms first_last
#print axioms divisible

end ThreeCubesResearch.FX.Unitary
