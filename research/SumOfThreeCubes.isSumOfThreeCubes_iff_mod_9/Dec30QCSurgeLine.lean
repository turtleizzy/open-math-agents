import Dec30QCLeapRecurrence

/-! The two linear congruences put a displacement on the direction of their common line. -/
namespace ThreeCubesResearch.QC

namespace Surge
noncomputable section
open Stride FX.Mesh DyadicCount Return RootBarrier SumOfThreeCubes Filter Band Rim Leap
variable {δ : ℤ} {X Y : Vec} {G Z I : ℕ} {S : Finset ℕ} {C L : ℤ} {B : Vec}
variable {n D E F K H x y z t u w l m : ℤ} {A P M U V W R N v : Vec}
variable {p q a b c d f g h i j k r s : ℕ} {T : ℕ → Vec}

def Pass (T : ℕ → Vec) (H : ℕ) (W : Vec) (t : ℤ) : Prop :=
  ∀ m : ℕ, 0 < m → m ≤ H → (m:ℤ) ∣ t-dot W (T m)

theorem Pass.extend (u : Pass T h W t) (row : Row n T) (j : ℕ) (pos : 0 < j)
    (k : Nat.lcmUpto h ∣ j) : (↑(Nat.lcmUpto h):ℤ) ∣ t-dot W (T j) := by
  rw [Int.natCast_dvd]
  apply Finset.lcm_dvd_iff.mpr
  intro m b
  obtain ⟨p,l⟩ := Finset.mem_Icc.mp b
  have d : m ∣ Nat.lcmUpto h := Finset.dvd_lcm (f:=id) b
  change m ∣ _
  rw [← Int.natCast_dvd]
  have g := FX.Mesh.congr.pairing (row.compatible m j p pos (d.trans k)) W
  exact (show t-dot W (T m)-(dot W (T j)-dot W (T m))=t-dot W (T j) by ring) ▸
    dvd_sub (u m p l) g

theorem difference (h : (q:ℤ) ∣ t-dot W U) (a : dot W P=E*t) :
    (q:ℤ) ∣ dot W (E • U-P) := by
  rw [swap_dot,MeshContact.dot_sub,swap_dot _ W,swap_dot _ W,MeshContact.dot_scale,a,
    show E*dot W U-E*t= -E*(t-dot W U) by ring]
  exact dvd_mul_of_dvd_right h _

theorem param (a : (q:ℤ) ∣ dot W Y) (b : (q:ℤ) ∣ dot V Y) (i j : Fin 3) :
    (q:ℤ) ∣ cross W V i*Y j-Y i*cross W V j := by
  have c := MeshContact.cross_nested (cross W V) Y (axis i)
  rw [axis_dot,axis_dot,MeshContact.cross_nested W] at c
  change (q:ℤ) ∣ (cross W V i • Y-Y i • cross W V) j
  rw [← c]
  let U := dot W Y • V-dot V Y • W
  have u : ∀ l, (q:ℤ) ∣ U l := fun _ =>
    dvd_sub (dvd_mul_of_dvd_left a _) (dvd_mul_of_dvd_left b _)
  change (q:ℤ) ∣ cross U (axis i) j
  fin_cases j <;> exact dvd_sub (dvd_mul_of_dvd_left (u _) _) (dvd_mul_of_dvd_left (u _) _)

theorem det_pass (a : (q:ℤ) ∣ dot W Y) (b : (q:ℤ) ∣ dot V Y)
    (c : dot Y N=0) (i : Fin 3) : (q:ℤ) ∣ dot (cross W V) N*Y i := by
  rw [show dot (cross W V) N*Y i=
    ((cross W V 0*Y i-Y 0*cross W V i)*N 0+
    (cross W V 1*Y i-Y 1*cross W V i)*N 1+
    (cross W V 2*Y i-Y 2*cross W V i)*N 2)+cross W V i*dot Y N by simp [dot];ring,c,mul_zero,add_zero]
  exact dvd_add (dvd_add (dvd_mul_of_dvd_left (param a b 0 i) _)
    (dvd_mul_of_dvd_left (param a b 1 i) _)) (dvd_mul_of_dvd_left (param a b 2 i) _)

#print axioms Pass.extend
#print axioms param
#print axioms det_pass
end
end Surge

end ThreeCubesResearch.QC
