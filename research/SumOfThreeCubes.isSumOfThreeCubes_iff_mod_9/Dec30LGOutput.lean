import Dec30LGFlat

/-! A family of coplanar shortest directions whose charges persist to a distant multiple reads all small moduli. -/
namespace ThreeCubesResearch.LG

open Stride FX.Mesh DyadicCount
open scoped Classical
set_option maxHeartbeats 900000

noncomputable section

variable {n C K r : ℤ} {b q d t m s j k h Y L : ℕ}
  {U V W X Z : Vec} {T : ℕ → Vec}


open Finset
variable {N : Vec} {a c u v H B R : ℤ} {i : Fin 3}

variable {f g l z o J M D P : ℕ} {A E F G : Vec} {x y w : ℤ}

def Output (T : ℕ → Vec) (b Y L : ℕ) :=
  ∃ m : ℕ, 0 < m ∧ m ≤ L ∧ ∃ V, Least T (b*m) V ∧ Reads T (b*m) V Y

theorem Output.enlarge (e : Output T b Y M) (v : M ≤ L) : Output T b Y L := by
  obtain ⟨m,p,l,k⟩ := e
  exact ⟨m,p,l.trans v,k⟩

theorem Output.base (e : Output T (b*d) Y M) (p : 0 < d) (v : d*M ≤ L) :
    Output T b Y L := by
  obtain ⟨m,z,l,k⟩ := e
  refine ⟨d*m,mul_pos p z,(Nat.mul_le_mul_left d l).trans v,?_⟩
  rwa [←mul_assoc]

theorem Flat.read (a : Flat T b Y J N) (s : Row n T) (p : 0 < b) :
    Output T b Y (Y^4) := by
  have low := a.low
  have yp : 0 < Y := by omega
  have pw (i : ℕ) : 1 ≤ Y^i := one_le_pow₀ yp
  obtain ⟨V,v,vn⟩ := a.get 1 (by decide) (pw 5)
  by_contra bad
  apply bad
  refine ⟨1,by decide,pw 4,V,v.base,?_⟩
  rw [mul_one]
  intro h u l
  rw [Int.natCast_dvd]
  apply (Nat.dvd_iff_prime_pow_dvd_dvd _ _).mpr
  intro d j pd hj
  by_cases zero : j=0
  · simp [zero]
  have c := (Nat.le_of_dvd u hj).trans l
  have b1 := (Nat.le_of_dvd (pow_pos pd.pos j) (dvd_pow_self d zero)).trans c
  obtain ⟨k,f,r⟩ := extra pd b1 c (by omega)
  have jk := pow_pos pd.pos (k+j)
  obtain ⟨U,x,e⟩ := a.get _ jk (r.trans (pow_le_pow_right₀ yp (by decide : 4 ≤ (5:ℕ))))
  rcases a.split s p v vn x e r with t|⟨w,z,g,o⟩
  · exact (bad ⟨_,jk,r,U,x.base,t⟩).elim
  have t := retain_power pd f z g o
  have z1 : d^j ∣ b*d^(k+j) := (pow_dvd_pow d (by omega : j ≤ k+j)).trans (dvd_mul_left _ _)
  have o1 := dot_change s V z1 (mul_pos p jk)
  have o2 := dot_change s V hj u
  rw [←Int.natCast_dvd,show dot V (T b)-dot V (T h) =
    (dot V (T b)-dot V (T (b*d^(k+j))))+(dot V (T (b*d^(k+j)))-dot V (T (d^j)))-
      (dot V (T h)-dot V (T (d^j))) by ring]
  exact dvd_sub (dvd_add t o1) o2

#print axioms Flat.read

end
end ThreeCubesResearch.LG
