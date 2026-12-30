import Dec30NXClip

/-! Simultaneous divisibility of the three entries, allowing shared prime factors. -/

namespace ThreeCubesResearch.NX
open NormGrid

set_option maxHeartbeats 2000000

variable {R : Type*} [CommRing R]
variable {w t x b d n e p : R} {h g : Vec R}

theorem divide_clip (s : w+t+1=0) (r : w*t=1)
    (level : x^3+e*b*d=n) (hg : b ∣ ev (w*x) g) (hh : d ∣ ev (t*x) h) :
    ∃ v : Vec R, clip w t x b d (block n h g) = sc (b*d) v := by
  have u : t^2=w := FX.Unitary.omega_sq (by rw [add_comm t w]; exact s)
    (by rw [_root_.mul_comm]; exact r)
  have hw : b ∣ n-(w*x)^3 := by
    rw [mul_pow,FX.Unitary.omega_cube s r,one_mul,←level]
    exact ⟨e*d,by ring⟩
  have ht : b*d ∣ n-(t*x)^3 := by
    rw [mul_pow,FX.Unitary.omega_cube (by rw [add_comm t w]; exact s)
      (by rw [_root_.mul_comm]; exact r),one_mul,←level]
    exact ⟨e,by ring⟩
  have a := divides_adjoint hw hg
  have a₁ := (FX.Unitary.first_last s r a).2
  have h₁ : b ∣ (block n h g).s-w*x*(block n h g).t := by
    apply (FX.Unitary.first_last (n:=n) s r ?_).1
    obtain ⟨m,hm⟩ := a
    refine ⟨mul n m h,?_⟩
    rw [block,NormGrid.mul_comm n h,←Factors.assoc,hm,mul_sc]
  have h₂ : b*d ∣ ev (t*x) (block n h g) := by
    rw [block,eval_mul]
    exact dvd_add (by rw [_root_.mul_comm (ev _ h)]; exact mul_dvd_mul a₁ hh)
      (dvd_mul_of_dvd_left ht _)
  obtain ⟨u₁,h₁⟩ := h₁
  obtain ⟨u₂,h₂⟩ := h₂
  refine ⟨⟨u₁,(block n h g).t,u₂⟩,?_⟩
  apply Vec.ext <;> simp only [clip,sc]
  · rw [h₁]; ring
  · rw [←h₂,ev,mul_pow,u]; ring

theorem Edge.down [IsDomain R] {x y z A B C a b c : R} (hp : p≠0)
    (hh : Edge w t (p*A) (p*B) (p*C) (p*a) (p*b) (p*c) x y z (e*p)) :
    Edge w t A B C a b c x y z e := by
  constructor <;> apply mul_left_cancel₀ (pow_ne_zero 2 hp)
  · linear_combination hh.f
  · linear_combination hh.g
  · linear_combination hh.h

theorem iso_down [IsDomain R] {A B C a b c : R} (hp : p≠0)
    (hh : p*A*(p*a)+p*B*(p*c)+p*C*(p*b)=0) :
    A*a+B*c+C*b=0 := by
  apply mul_left_cancel₀ (pow_ne_zero 2 hp)
  linear_combination hh

theorem gate_scale (p q w t A B C a b c : R) :
    gate w t (p*A) (p*B) (p*C) (q*a) (q*b) (q*c) =
      (p*q)^2 * gate w t A B C a b c := by
  unfold gate
  ring

#print axioms divide_clip
#print axioms Edge.down
#print axioms iso_down
#print axioms gate_scale

end ThreeCubesResearch.NX
