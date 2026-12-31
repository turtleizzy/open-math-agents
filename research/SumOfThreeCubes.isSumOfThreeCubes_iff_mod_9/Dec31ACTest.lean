import Dec31ACTouch
import Dec29BlockCancel

/-! A single observed plane at a prime forces reverse contact and the fifth-power identity. -/
namespace ThreeCubesResearch.AC

set_option maxHeartbeats 850000
noncomputable section

open Stride XS FR MeshSharp

variable {m k l s : ℕ} {n a b c d t u v x y z R D H : ℤ} {i j : Fin 3}
  {A B C X Y Z V W N : Vec}
  {P Q : Vec → ℤ → Prop}

open FX.Mesh
variable {p q r h b₀ : ℕ} {U : Vec}

/-- The second batch can depend on the prime. Its normal is a single small vector. -/
structure Test (R n : ℤ) (s : ℕ) (X : Vec) (q : ℕ) (Y W : Vec) (a : ℤ) : Prop
    extends Bridge R n s X Y where
  levelQ : (q:ℤ) ∣ cube Y-n
  nz : W ≠ 0
  dir : Seven.parallel q W Y
  tiny : R^5000*sz W < (q:ℤ)
  small : Bnd R 50000 W
  charge : Cost R 50000 a
  first : (s:ℤ) ∣ dot W X-a
  second : (q:ℤ) ∣ dot W Y-a

theorem commute (A B : Vec) : dot A B = dot B A := by unfold dot;ring

theorem Test.exact (f : Test R n s X q Y W a) (z : Center R n s X A D)
    (h : 2 ≤ R) (l : R^50303 < (s:ℤ)) : dot A W = D*a := by
  have b : Cost R 50303 (dot A W-D*a) :=
    (z.nums.dot h f.small).minus (z.den.mul f.charge) h
  have p : ∀ i, (s:ℤ) ∣ A i-(D • X) i := z.close
  apply sub_eq_zero.mp
  apply zero_of_small_dvd _ (lt_of_le_of_lt b l)
  convert dvd_add (dot_change p W) (dvd_mul_of_dvd_right f.first D) using 1 <;> try rfl
  simp only [dot,Pi.smul_apply,smul_eq_mul]
  ring

theorem Test.reverse (f : Test R n s X q Y W a) (z : Center R n s X A D)
    (h : 2 ≤ R) (l : R^50303 < (s:ℤ)) (i : Fin 3) :
    (q:ℤ) ∣ W i * polar (A - D • Y) Y := by
  let V := A - D • Y
  have e : (q:ℤ) ∣ dot V W := by
    rw [MeshContact.dot_sub, f.exact z h l, commute (D • Y), MeshContact.dot_scale,
      ←mul_sub]
    exact dvd_mul_of_dvd_right (dvd_sub_comm.mp f.second) _
  obtain ⟨c,b⟩ := f.dir
  have t : ∀ j, (q:ℤ) ∣ W j - (c • MeshContact.Square Y) j := b
  have u := dvd_sub e (dot_change t V)
  rw [commute W V,commute (c • MeshContact.Square Y),MeshContact.dot_scale,
    sub_sub_cancel] at u
  change (q:ℤ) ∣ W i * polar V Y
  rw [show W i * polar V Y = (W i-c*Y i^2)*polar V Y +
        (c*dot V (MeshContact.Square Y))*Y i^2 by rw [MeshContact.polar_as_dot];ring]
  exact dvd_add (dvd_mul_of_dvd_left (b i) _) (dvd_mul_of_dvd_left u _)

theorem Test.fifth (f : Test R n s X q Y W a) (z : Center R n s X A D)
    (h : 2 ≤ R) (l : R^50303 < (s:ℤ)) (j i : Fin 3) :
    (q:ℤ) ∣ W j * Block.coeff A i * (A i - D*Y i)^5 :=
  Block.eliminate (W:=A - D • Y) rfl z.eqn (f.touch z) f.levelQ (f.reverse z h l j) i

#print axioms Test.fifth

end
end ThreeCubesResearch.AC
