import Dec29RootBarrierGrid
import Dec29RootBarrierSplit
import Dec29FXMeshLevel

/-! A family that reduces to one rational point on a fixed progression of moduli. -/
namespace ThreeCubesResearch.RootBarrier

open Stride DyadicCount FX.Mesh Seven
open Block (coeff)

structure Fixed (n D : ℤ) (A : Vec) (E : ℕ) (T : ℕ → Vec) : Prop where
  row : Row n T
  level : cube A=n*D^3
  pos : 0< E
  close : ∀ r : ℕ, anchored D A T (1+E*r)

def cost (A : Vec) (E : ℕ) := 3*sz (Grad A)+2*(E:ℤ)+1

variable {n D : ℤ} {A X v : Vec} {E B q g : ℕ} {T : ℕ → Vec}

theorem cost_pos (A : Vec) (E : ℕ) : 1≤ cost A E := by
  unfold cost
  have := sz_nonneg (Grad A)
  omega

theorem Fixed.over (f : Fixed n D A E T) (h : 0< q) (l : g∣q)
    (c : ∃ r : ℕ, g=1+E*r) : ∀ i, (g:ℤ)∣D*T q i-A i := by
  obtain ⟨r,rfl⟩ := c
  intro i
  have d := f.row.compatible _ _ (by omega) h l i
  rw [show D*T q i-A i=D*(T q i-T (1+E*r) i)+(D*T (1+E*r) i-A i) by ring]
  exact dvd_add (dvd_mul_of_dvd_right d _) (f.close _ _)

theorem mod_dot {X Y : Vec} (h : ∀ i, (B:ℤ)∣Y i-X i) (v : Vec) :
    (B:ℤ)∣dot v (D • Y-A)-dot v (D • X-A) := by
  rw [show dot v (D • Y-A)-dot v (D • X-A)=D*dot v (Y-X) by simp [dot];ring]
  exact dvd_mul_of_dvd_right (dot_dvd v h) _

theorem Fixed.common (f : Fixed n D A E T) (p : 0< B)
    {u w : ℕ} (a : 0< u) (b : 0< w) (d : B∣u) (e : B∣w) (i : Fin 3) :
    (B:ℤ)∣T u i-T w i := by
  simpa using dvd_sub (f.row.compatible B u p a d i) (f.row.compatible B w p b e i)

theorem Fixed.parallel (f : Fixed n D A E T) (p : 0< B) (w : 0< g)
    (c : ∃ r : ℕ, g=1+E*r) (cop : IsCoprime (g:ℤ) B)
    {a k : ℤ} (left : ∀ i, (g:ℤ)∣v i-k*A i^2)
    (right : ∀ i, (B:ℤ)∣v i-a*X i^2) (eq : ∀ i, (B:ℤ)∣T (g*B) i-X i) :
    Seven.parallel (g*B) v (T (g*B)) := by
  apply line_crt (by simp : (↑(g*B:ℕ):ℤ)=(g:ℤ)*B) cop
    (isCoprime_one_right : IsCoprime (B:ℤ) 1) (c:=k*D^2) (b:=a)
  · intro i
    have e := f.over (by positivity : 0< g*B) (dvd_mul_right g B) c i
    rw [show v i-k*D^2*T (g*B) i^2=
      v i-k*A i^2-k*(D*T (g*B) i-A i)*(D*T (g*B) i+A i) by ring]
    exact dvd_sub (left i) (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right e _) _)
  · intro i
    rw [show 1*v i-a*T (g*B) i^2=v i-a*X i^2-a*(T (g*B) i-X i)*(T (g*B) i+X i) by ring]
    exact dvd_sub (right i) (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (eq i) _) _)

#print axioms Fixed.over
#print axioms Fixed.common
#print axioms Fixed.parallel

end ThreeCubesResearch.RootBarrier
