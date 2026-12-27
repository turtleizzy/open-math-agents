import Dec27ReciprocalBack
import Dec27TurnTame
import Dec27TurnThreeNorm

/-! A point of the normalized divisor test over every completion, keeping
the integer p fixed. Over the integers this system suffices for three cubes. -/
namespace ThreeCubesResearch.ReciprocalPlane.Turn
open Compression

section Ring
variable {D : Type*} [CommRing D]

def Point (d r s t p q f w : D) : Prop :=
  q≠0 ∧ w≠0 ∧
  p*(f^2+f*(f+p*H t s d)+(f+p*H t s d)^2)=d*q^3 ∧
  w^3+f^3=d*(s*q)^3 ∧
  q∣f+p*t*U d r 1 t s ∧ w∣-(f*r+p*s^2*U d r 1 t s)

def Soluble (D : Type*) [CommRing D] (d r s t p : ℤ) : Prop :=
  ∃ q f w : D, IsUnit q ∧ IsUnit w ∧ IsCoprime (p:D) q ∧
    q ∣ (theta d r s t : D) ∧ Point (D:=D) d r s t p q f w

theorem point [IsDomain D] {d s t p c W F G Q : D} (r : D) (hd : d=p*c) (hc : c≠0)
    (hw : IsUnit W) (hq : IsUnit Q)
    (h1 : W^3+F^3=d*s^3) (h2 : W^3+G^3=d^2*t^3) (hj : F^2+F*G+G^2=c*Q) :
    Point d r s t p Q (Q*F) (Q*W) := by
  have e : Q*F+p*H t s d=Q*G := by
    apply mul_left_cancel₀ hc
    unfold H
    linear_combination h1-h2+(G-F)*hj-(d*t^3-s^3)*hd
  refine ⟨hq.ne_zero,(hq.mul hw).ne_zero,?_,?_,hq.dvd,(hq.mul hw).dvd⟩
  · rw [e]
    linear_combination p*Q^2*hj-Q^3*hd
  · linear_combination Q^3*h1

end Ring

variable {d r s t p c : ℤ}

theorem point_iff {q f w : ℤ} : Point d r s t p q f w ↔ test d r s t p q f w := Iff.rfl

theorem soluble_of_pair {D : Type*} [CommRing D] [IsDomain D] [CharZero D]
    (r : ℤ) (hd : d=p*c) (hc : c≠0) {W F G Q : D} (hw : IsUnit W) (hq : IsUnit Q)
    (h1 : W^3+F^3=↑(d*s^3)) (h2 : W^3+G^3=↑(d^2*t^3)) (hj : F^2+F*G+G^2=c*Q) :
    Soluble D d r s t p := by
  have hd' : (d:D)=(p:D)*c := by rw [hd,Int.cast_mul]
  push_cast at h1 h2
  refine ⟨Q,Q*F,Q*W,hq,hq.mul hw,?_,hq.dvd,
    point (D:=D) r hd' (Int.cast_ne_zero.mpr hc) hw hq h1 h2 hj⟩
  obtain ⟨a,ha⟩ := hq.dvd (a:=1)
  exact ⟨0,a,by rw [zero_mul,zero_add,mul_comm,←ha]⟩

theorem everywhere_padic (r : ℤ) (hd : d=p*c) (ha : AtThree (d*s^3) c)
    (h3 : ((d^2*t^3:ℤ):ZMod 9)=0) (h7 : AwaySeven (d*s^3))
    (hs : ∀ l : ℕ, l.Prime → l≤3000012 → l≠3 → ((d^2*t^3:ℤ):ZMod l)=0)
    (l : ℕ) [Fact l.Prime] : Soluble ℤ_[l] d r s t p := by
  have hc : c=1 ∨ c=3 := ha.elim (fun h => .inr h.1) (fun h => .inl h.1)
  have ex : Coupled l (d*s^3) (d^2*t^3) c := by
    by_cases hl : l=3
    · subst l
      exact coupled_three ha h3
    · exact coupled_tame hl (fun h => hs l Fact.out h hl) (fun _ => h7) hc
  obtain ⟨w,f,g,q,hw,hq,h1,h2,hj⟩ := ex
  exact soluble_of_pair r hd (by omega) hw hq h1 h2 hj

#print axioms point_iff
#print axioms everywhere_padic
end ThreeCubesResearch.ReciprocalPlane.Turn
