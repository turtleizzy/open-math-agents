import Dec29RootBarrierSlope

/-! The line vector at a product modulus with two projected coordinates. -/
namespace ThreeCubesResearch.RootBarrier

open Stride DyadicCount FX.Mesh Seven Block

def lift (A : Vec) (G m j k : ℤ) : Vec := k • Grad A + G • ![0,m,j]

variable {n D t G m j k L S : ℤ} {A X : Vec} {B E g : ℕ} {T : ℕ → Vec}

theorem left_mod (d : (g:ℤ)∣G) (A : Vec) (m j k : ℤ) (i : Fin 3) :
    (g:ℤ)∣lift A G m j k i-k*A i^2 := by
  change (g:ℤ)∣(k*A i^2+G*![0,m,j] i)-k*A i^2
  rw [add_sub_cancel_left]
  exact dvd_mul_of_dvd_left d _

theorem right_mod (a : (B:ℤ)∣m-t*slope A X 1) (b : (B:ℤ)∣j-t*slope A X 2)
    (f : (B:ℤ)∣k-G*(t*X 0^2)) (i : Fin 3) :
    (B:ℤ)∣lift A G m j k i-G*t*A 0^2*X i^2 := by
  let V : Vec := ![0,m,j]
  have w : (B:ℤ)∣V i-t*slope A X i := by
    fin_cases i
    · simp [V,show slope A X 0=0 by unfold slope;ring]
    · exact a
    · exact b
  rw [show lift A G m j k i-G*t*A 0^2*X i^2=
    (k-G*(t*X 0^2))*A i^2+G*(V i-t*slope A X i) by simp only [lift,Grad,V,slope,Pi.add_apply,Pi.smul_apply,smul_eq_mul];ring]
  exact dvd_add (dvd_mul_of_dvd_left f _) (dvd_mul_of_dvd_right w _)

theorem lift_size (p : 0< G) (s : 0< S) (a : |m|≤ L) (b : |j|≤ L)
    (large : S*G*L≤(2*(E:ℤ)+1)*B) (short : S*|k|≤3*B) (A : Vec) :
    S*sz (lift A G m j k)≤ cost A E*B := by
  have h : sz ![0,m,j]≤ L := by
    have := (abs_nonneg _).trans a
    simp [sz,a,b]
  have v := add_sz (k • Grad A) (G • ![0,m,j])
  rw [sc_sz,sc_sz,abs_of_pos p] at v
  unfold cost lift
  linarith [mul_le_mul_of_nonneg_left v s.le,mul_le_mul_of_nonneg_right short (sz_nonneg (Grad A)),
    mul_le_mul_of_nonneg_left h (by positivity : 0≤ S*G)]

theorem transfer_nonzero {v : Vec} (r : ∀ i, (B:ℤ)∣v i-t*X i^2)
    (w : ¬(B:ℤ)∣t*polar (A-D • X) X) {Y : Vec} (eq : ∀ i, (B:ℤ)∣Y i-X i) :
    dot v (D • Y-A) ≠ 0 := by
  intro e
  have d := mod_dot (A:=A) (D:=D) eq v
  rw [e,zero_sub,dvd_neg] at d
  have g := dot_dvd (D • X-A) (X:=fun i => v i-t*X i^2) r
  rw [show dot (D • X-A) (fun i => v i-t*X i^2)=dot v (D • X-A)+t*polar (A-D • X) X by
    simp [dot,polar];ring] at g
  exact w ((dvd_add_right d).mp g)

#print axioms right_mod
#print axioms lift_size
#print axioms transfer_nonzero

end ThreeCubesResearch.RootBarrier
