import Dec27IDBasisTotal

/-! At a level divisible exactly once by three, the possibility of
a three-integral output is determined by the reduction of the cubic algebra. -/

namespace ThreeCubesResearch.ID.Basis.Table

def disc (t : Table) : ℤ :=
  t.a^2*t.d^2-4*t.a^3*t.q-4*t.d^3*t.p-27*t.p^2*t.q^2+18*t.a*t.d*t.p*t.q

def LocalThree (t : Table) : Prop :=
  (t.disc : ZMod 3)= -1 ∨
  ((t.a : ZMod 3)=0 ∧ (t.d : ZMod 3)=0 ∧ (t.p : ZMod 3)=0 ∧ (t.q : ZMod 3)=0)

set_option maxHeartbeats 1000000 in
theorem finite_three :
    ∀ a b c d p q : ZMod 3, b*(-a-2*c-b)=q*(c+p) → c*(-d-2*b-c)=p*(b+q) →
    (p*q+b*c)*(-c-b)+b*p*d+c*q*a-(b+c)*p*q≠0 →
      (b*c≠0 ↔ a^2*d^2-4*a^3*q-4*d^3*p-27*p^2*q^2+18*a*d*p*q = -1 ∨
        (a=0 ∧ d=0 ∧ p=0 ∧ q=0)) := by decide +kernel

theorem test_three {t : Table} {s k : ℤ} (ht : t.Good s k)
    (hs : (s:ZMod 3)=0) (hk : (k:ZMod 3)≠0) :
    ((t.b*t.c : ℤ) : ZMod 3)≠0 ↔ t.LocalThree := by
  have h1 := congrArg (Int.cast : ℤ → ZMod 3) ht.1
  have h2 := congrArg (Int.cast : ℤ → ZMod 3) ht.2.1
  have h3 := congrArg (Int.cast : ℤ → ZMod 3) ht.2.2
  simp only [X,Y,G,P,Q] at h1 h2 h3
  push_cast at h1 h2 h3
  simp only [hs,mul_zero,zero_sub,sub_eq_zero] at h1 h2 h3
  unfold LocalThree disc
  push_cast
  exact finite_three _ _ _ _ _ _ h1 h2 (h3 ▸ hk)

theorem trace_disc (a d p q : ℤ) :
    let u := a^2-2*p*d
    let v := d^2-2*q*a
    let w := 3*p*q
    3*(u*v-w^2)-a*(a*v-d*w)+d*(a*w-d*u)=
      a^2*d^2-4*a^3*q-4*d^3*p-27*p^2*q^2+18*a*d*p*q := by
  dsimp only
  ring

theorem index_form (a d p q x y : ℤ) :
    x*(p*x^2+d*y^2)-y*(a*x^2+q*y^2)=p*x^3-a*x^2*y+d*x*y^2-q*y^3 := by ring

#print axioms finite_three
#print axioms test_three
#print axioms trace_disc
#print axioms index_form
end ThreeCubesResearch.ID.Basis.Table
