import Dec30CBTuneExact

/-! Two norm factors suffice to correct a single cubic character at a split prime. -/

namespace ThreeCubesResearch.Bridge

open NX.Toric NX.Toric.Six Turn

set_option maxHeartbeats 2500000

namespace Tune

section Choice

namespace Choice

open Polynomial

variable {p k : ℕ} [Fact p.Prime]

theorem cube (e : p=3*k+1) {u : ZMod p} (h : u^k=1) :
    ∃ t : ZMod p, t^3=u := by
  have s : ((Polynomial.X:Polynomial (ZMod p))^p-Polynomial.X).Splits := by
    simpa using (FiniteField.splits_X_pow_card_sub_X p (K:=ZMod p))
  have n : (Polynomial.X:Polynomial (ZMod p))^p-Polynomial.X≠0 := by
    intro i
    have a := congrArg natDegree (sub_eq_zero.mp i)
    rw [natDegree_X_pow,natDegree_X] at a
    exact (Fact.out (p:=p.Prime)).ne_one a
  have v : (Polynomial.X:Polynomial (ZMod p))^3-Polynomial.C u∣Polynomial.X^p-Polynomial.X := by
    have g := sub_dvd_pow_sub_pow ((Polynomial.X:Polynomial (ZMod p))^3) (Polynomial.C u) k
    rw [←pow_mul,←map_pow,h,map_one] at g
    rw [show (Polynomial.X:Polynomial (ZMod p))^p-Polynomial.X=(Polynomial.X^(3*k)-1)*Polynomial.X by
      rw [congrArg (fun j : ℕ => (Polynomial.X:Polynomial (ZMod p))^j) e,pow_succ]
      ring]
    exact dvd_mul_of_dvd_left g _
  have d : ((Polynomial.X:Polynomial (ZMod p))^3-Polynomial.C u).degree≠0 := by
    intro i
    have j := congrArg (fun t : WithBot ℕ => t.unbotD 0) i
    change (Polynomial.X^3-Polynomial.C u).natDegree=0 at j
    rw [natDegree_X_pow_sub_C] at j
    contradiction
  obtain ⟨t,l⟩ := (s.of_dvd n v).exists_eval_eq_zero d
  exact ⟨t,by simpa [sub_eq_zero] using l⟩

variable {F : Type*} [Field F]

theorem common {a b c d : F} (i : a^3=1) (j : b^3=1) (k : c^3=1) (l : d^3=1)
    (x : a≠b) (y : c≠d) : a=c ∨ a=d ∨ b=c ∨ b=d := by
  have pair {v w : F} (r : v^3=1) (s : w^3=1) (t : v≠w) : v^2+v*w+w^2=0 := by
    apply mul_left_cancel₀ (sub_ne_zero.mpr t)
    linear_combination r-s
  by_contra! z
  obtain ⟨m,n,o,p⟩ := z
  have u : a+b+c=0 := by
    apply mul_left_cancel₀ (sub_ne_zero.mpr x)
    linear_combination pair i k m-pair j k o
  have v : a+b+d=0 := by
    apply mul_left_cancel₀ (sub_ne_zero.mpr x)
    linear_combination pair i l n-pair j l p
  exact y (by linear_combination u-v)

theorem select (e : p=3*k+1) {z a b c d : ZMod p}
    (nz : z≠0) (na : a≠0) (nb : b≠0) (nc : c≠0) (nd : d≠0)
    (i : a^k≠b^k) (j : c^k≠d^k) :
    ∃ u v : ZMod p, (u=a ∨ u=b) ∧ (v=c ∨ v=d) ∧ ∃ t, t^3=z*u*v := by
  have g {u : ZMod p} (n : u≠0) : (u^k)^3=1 := by
    rw [←pow_mul,show k*3=p-1 by omega]
    exact ZMod.pow_card_sub_one_eq_one n
  have h : (z*a)^k≠(z*b)^k := by
    rw [mul_pow,mul_pow]
    exact fun l => i (mul_left_cancel₀ (pow_ne_zero k nz) l)
  have q : (c⁻¹)^k≠(d⁻¹)^k := by rw [inv_pow,inv_pow];exact fun l => j (inv_injective l)
  have f {u v : ZMod p} (a : v≠0) (b : (z*u)^k=(v⁻¹)^k) :
      ∃ t, t^3=z*u*v := by
    apply cube e
    rw [mul_pow,b,←mul_pow,inv_mul_cancel₀ a,one_pow]
  rcases common (g (mul_ne_zero nz na)) (g (mul_ne_zero nz nb))
      (g (inv_ne_zero nc)) (g (inv_ne_zero nd)) h q with r|r|r|r
  · exact ⟨a,c,.inl rfl,.inl rfl,f nc r⟩
  · exact ⟨a,d,.inl rfl,.inr rfl,f nd r⟩
  · exact ⟨b,c,.inr rfl,.inl rfl,f nc r⟩
  exact ⟨b,d,.inr rfl,.inr rfl,f nd r⟩

#print axioms cube
#print axioms select

end Choice

end Choice

section Product

variable {p : ℕ} [Fact p.Prime] {r : ZMod p} {w x y u v : ℤ}

theorem orient (g : Pair w x y) (e : (p:ℤ)∣w) (b : r^2=6) :
    ∃ a : ℤ, Pair w a y ∧ (a:ZMod p)=r*y ∧ (y:ZMod p)≠0 := by
  have f := congrArg (Int.cast (R:=ZMod p)) g.e
  unfold N at f
  push_cast at f
  rw [(ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr e,mul_zero] at f
  have t : (y:ZMod p)≠0 := by
    intro h
    have l : (x:ZMod p)=0 := by rw [h] at f;simpa using f
    obtain ⟨i,j,u⟩ := g.p
    have m := congrArg (Int.cast (R:=ZMod p)) u
    push_cast at m
    simp [h,l] at m
  have j : (x:ZMod p)^2=(r*y)^2 := by rw [mul_pow,b];exact sub_eq_zero.mp f
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp j with i|i
  · exact ⟨x,g,i,t⟩
  exact ⟨-x,⟨by simpa [N] using g.e,g.p.neg_left⟩,by push_cast;rw [i,neg_neg],t⟩

theorem combine (h : Pair w x y) (i : IsCoprime u v)
    (j : IsCoprime (3*w) (N u v)) :
    Pair (w*N u v) (x*u+6*y*v) (x*v+y*u) := by
  obtain ⟨f,g,k⟩ := h.p
  obtain ⟨a,b,c⟩ := i
  obtain ⟨s,t,l⟩ := j
  have e := h.e
  unfold N at e l
  constructor
  · unfold N
    linear_combination (u^2-6*v^2)*e
  refine ⟨s*(a*x-b*y)+t*(f*u-g*v),s*(b*x-6*a*y)+t*(g*u-6*f*v),?_⟩
  linear_combination s*(x^2-6*y^2)*c+s*e+t*(u^2-6*v^2)*k+l

theorem project (h : (x:ZMod p)=r*y) (e : r^2=6) (u v : ℤ) :
    ((x*u+6*y*v:ℤ):ZMod p)=r*((x*v+y*u:ℤ):ZMod p) ∧
      ((x*v+y*u:ℤ):ZMod p)=y*(u+r*v) := by
  push_cast
  rw [h]
  constructor
  · linear_combination -(y:ZMod p)*v*e
  ring

#print axioms orient
#print axioms combine
#print axioms project

end Product

section Patch

variable {p k : ℕ} [Fact p.Prime] {r : ZMod p} {w x y u v s t z : ℤ}

/-- Flipping the sign of the irrational part gives two different cubic characters. -/
structure Switch (k : ℕ) (r : ZMod p) (u v : ℤ) : Prop where
  cop : IsCoprime u v
  plus : (u:ZMod p)+r*v≠0
  minus : (u:ZMod p)-r*v≠0
  different : ((u:ZMod p)+r*v)^k≠((u:ZMod p)-r*v)^k

theorem Switch.use (d : Switch k r u v) (a : ZMod p)
    (i : a=u+r*v ∨ a=u-r*v) (h : Pair w x y) (c : IsCoprime (3*w) (N u v))
    (m : (x:ZMod p)=r*y) (e : r^2=6) :
    ∃ X Y : ℤ, Pair (w*N u v) X Y ∧ (X:ZMod p)=r*Y ∧ (Y:ZMod p)=y*a := by
  rcases i with j|j
  · rw [j]
    exact ⟨_,_,combine h d.cop c,project m e u v⟩
  have n : N u (-v)=N u v := by unfold N;ring
  rw [j,←n,sub_eq_add_neg,←mul_neg,←Int.cast_neg]
  exact ⟨_,_,combine h d.cop.neg_right (by rwa [n]),project m e u (-v)⟩

theorem of_field (i : ∃ t : ZMod p, t^3=z) : CubeMod (p:ℤ) z := by
  obtain ⟨a,b⟩ := i
  refine ⟨a.val,(ZMod.intCast_eq_intCast_iff _ _ _).mp ?_⟩
  push_cast
  rwa [ZMod.natCast_zmod_val]

theorem patch (h : Pair w x y) (l : (p:ℤ)∣w)
    (e : p=3*k+1) (a : r^2=6) (i : ∃ v : ZMod p, v^3=2*(r+2))
    (d : Switch k r u v) (f : Switch k r s t)
    (b : IsCoprime (3*w) (N u v)) (c : IsCoprime (3*(w*N u v)) (N s t)) :
    ∃ X Y : ℤ, Pair (w*N u v*N s t) X Y ∧
      CubeMod (p:ℤ) (X+2*Y) ∧ CubeMod (p:ℤ) (4*Y) := by
  have hp : p.Prime := Fact.out
  have ne : p≠2 := by omega
  have m : IsCoprime 2 (p:ℤ) := by
    rw [Int.isCoprime_iff_nat_coprime,Int.natAbs_natCast]
    exact (Nat.coprime_primes Nat.prime_two hp).mpr (Ne.symm ne)
  have q : (2:ZMod p)≠0 := by
    intro j
    obtain ⟨i,h,k⟩ := m
    have g := congrArg (Int.cast (R:=ZMod p)) k
    push_cast at g
    simp [j] at g
  obtain ⟨B,H,L,J⟩ := orient h l a
  obtain ⟨g₁,g₂,u₁,u₂,A,U⟩ := Choice.select e
    (show (4:ZMod p)*y≠0 from mul_ne_zero
      (by rw [show (4:ZMod p)=2*2 by ring];exact mul_ne_zero q q) J)
    d.plus d.minus f.plus f.minus d.different f.different
  obtain ⟨B₁,C₁,H₁,L₁,J₁⟩ := d.use g₁ u₁ H b L a
  obtain ⟨B₂,C₂,H₂,L₂,J₂⟩ := f.use g₂ u₂ H₁ c L₁ a
  have V : A^3=4*(C₂:ZMod p) := by rw [J₂,J₁,U];ring
  refine ⟨B₂,C₂,H₂,?_,of_field ⟨A,by push_cast;exact V⟩⟩
  obtain ⟨I,W⟩ := i
  apply cancel m.pow_left (show CubeMod (p:ℤ) (2^3) from ⟨2,.refl _⟩)
  apply of_field (p:=p)
  refine ⟨I*A,?_⟩
  push_cast
  rw [mul_pow,V,W,L₂]
  ring

#print axioms Switch.use
#print axioms patch

end Patch

end Tune

end ThreeCubesResearch.Bridge
