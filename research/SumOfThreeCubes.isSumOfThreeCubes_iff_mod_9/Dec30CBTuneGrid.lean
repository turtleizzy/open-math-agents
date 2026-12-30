import Dec30CBTunePatch
import Dec30NXSixCRT

/-! Allowing one distinguished prime of arbitrary positive exponent in the support of the cofactor of three. -/

namespace ThreeCubesResearch.Bridge

open NX.Toric NX.Toric.Six Turn

set_option maxHeartbeats 2500000

namespace Tune

section Support

variable {p k : ℕ} [Fact p.Prime] {r : ZMod p}

def Allowed (p m : ℕ) : Prop :=
  ∀ q, Nat.Prime q → q∣m → q=p ∨ Classes q

theorem rise {r : ZMod p} (h : r^2=6) (c : IsCoprime 12 (p:ℤ)) (n : ℕ) :
    ∃ x : ℤ, (p:ℤ)^n∣x^2-6 := by
  obtain ⟨s,z,v⟩ := c
  have g : (p:ℤ)∣(r.val:ℤ)^2-6 := by
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
    push_cast
    rw [ZMod.natCast_zmod_val,h,sub_self]
  suffices t : ∀ a : ℕ, ∃ x : ℤ, (p:ℤ)^(a+1)∣x^2-6 by
    obtain ⟨x,q⟩ := t n
    exact ⟨x,(pow_dvd_pow _ (by omega : n≤n+1)).trans q⟩
  intro a
  induction a with
  | zero => exact ⟨r.val,by simpa using g⟩
  | succ a ih =>
    obtain ⟨x,i⟩ := ih
    let u := x^2-6
    have l : (p:ℤ)∣u := (dvd_pow_self _ (by omega : a+1≠0)).trans i
    have b : (p:ℤ)∣1-2*s*x^2+s^2*x^2*u := by
      obtain ⟨m,e⟩ := l
      refine ⟨z+(s^2*x^2-2*s)*m,?_⟩
      unfold u at e ⊢
      linear_combination -v+(s^2*x^2-2*s)*e
    refine ⟨x-s*x*u,?_⟩
    rw [pow_succ,show (x-s*x*u)^2-6=(x^2-6)*(1-2*s*x^2+s^2*x^2*u) by unfold u;ring]
    exact mul_dvd_mul i b

omit [Fact p.Prime] in
theorem not_two (h : p=3*k+1) : p≠2 := by omega

theorem supported (h : p=3*k+1) (e : r^2=6) : ∀ m : ℕ, Allowed p m →
    (∃ x : ℤ, (m:ℤ)∣x^2-6) ∧ (∀ z : ℤ, IsCoprime z (m:ℤ) →
       CubeMod (p:ℤ) z → Local (m:ℤ) z) := by
  have hp : p.Prime := Fact.out
  have c3 : IsCoprime 3 (p:ℤ) := ⟨-k,1,by omega⟩
  have c2 : IsCoprime 2 (p:ℤ) := by
    rw [Int.isCoprime_iff_nat_coprime,Int.natAbs_natCast]
    exact (Nat.coprime_primes Nat.prime_two hp).mpr (Ne.symm (not_two h))
  refine Nat.recOnPosPrimePosCoprime ?_ ?_ ?_ ?_
  · intro q n hq hn i
    have j := i q hq (dvd_pow_self _ hn.ne')
    rw [Nat.cast_pow]
    rcases j with rfl|j
    · refine ⟨rise e (by rw [show (12:ℤ)=2^2*3 by decide];exact c2.pow_left.mul_left c3) _,?_⟩
      intro z u v a
      rw [←pow_mul]
      exact v.lift c3 (u.of_isCoprime_of_dvd_right (dvd_pow_self _ hn.ne')) _
    refine ⟨Six.lift hq j n,?_⟩
    intro z u _ a
    have f : ¬3∣q-1 := by unfold Classes at j;omega
    have c : IsCoprime 3 (q:ℤ) := by
      unfold Classes at j
      exact ⟨(q:ℤ)/3+1,-1,by omega⟩
    have g : ¬3∣(q:ℤ).natAbs.totient := by rw [Int.natAbs_natCast,Nat.totient_prime hq];exact f
    obtain ⟨y,b,d⟩ := every_unit g (u.of_isCoprime_of_dvd_right (dvd_pow_self _ hn.ne'))
    rw [←pow_mul]
    exact away_cube b d c _
  · intro s
    exact False.elim ((s 2 Nat.prime_two (dvd_zero _)).elim (Ne.symm (not_two h))
      (show ¬Classes 2 by unfold Classes;decide))
  · intro _
    exact ⟨⟨0,by simp⟩,fun _ _ _ _ => ⟨0,by simp⟩⟩
  intro a b _ _ c i j u
  obtain ⟨⟨x,l⟩,v⟩ := i (fun q hq d => u q hq (dvd_mul_of_dvd_left d b))
  obtain ⟨⟨y,g⟩,w⟩ := j (fun q hq d => u q hq (dvd_mul_of_dvd_right d a))
  have t : IsCoprime (a:ℤ) b := Int.isCoprime_iff_nat_coprime.mpr (by simpa using c)
  rw [Nat.cast_mul]
  exact ⟨Six.combine t l g,fun z f g => (v z f.of_mul_right_left g).crt
    (w z f.of_mul_right_right g) t⟩

#print axioms rise
#print axioms supported

end Support

section Switch

variable {p k : ℕ} [Fact p.Prime] {r : ZMod p} {w m x y u v s t : ℤ}

theorem primitive {z : ℤ} (h : (m:ZMod 3)=1) (j : m∣z^2-6) :
    ∃ x y : ℤ, Pair m x y := by
  have mn : m≠0 := by intro i;rw [i] at h;norm_num at h
  obtain ⟨x,y,b⟩ := exists_min mn z
  obtain ⟨i,l⟩ := b.det j
  have e : |N x y|=|m| :=
    Int.dvd_antisymm (abs_nonneg _) (abs_nonneg _) (by simpa using i)
      (by simpa using b.mem.norm j)
  have a : N x y=m := by
    rcases abs_eq_abs.mp e with a|a
    · exact a
    unfold N at a
    have f := congrArg (Int.cast (R:=ZMod 3)) a
    push_cast at f
    rw [h,show (6:ZMod 3)=0 by decide,zero_mul,sub_zero] at f
    exact False.elim ((show ∀ t : ZMod 3, t^2≠ -1 by decide) _ f)
  have z : m≡1 [ZMOD 3] := (ZMod.intCast_eq_intCast_iff _ _ _).mp (by push_cast;exact h)
  unfold Int.ModEq at z
  unfold N at a
  have c : IsCoprime x 3 := by
    obtain ⟨g,q⟩ : 3∣x^2-1 := by omega
    exact ⟨x,-g,by linear_combination q⟩
  obtain ⟨i,j,k⟩ := c.mul_right l
  exact ⟨3*x+6*y,x+3*y,by unfold N;linear_combination 3*a,
    i-j,-2*i+3*j,by linear_combination k⟩

theorem extend (h : p=3*k+1) (e : r^2=6) (i : Allowed p w.natAbs)
    (a : Pair w x y) (b : CubeMod (p:ℤ) (x+2*y)) (c : CubeMod (p:ℤ) (4*y)) :
    Ready w x y := by
  have f : w%2=1 := by
    have u : ¬2∣w.natAbs := fun d => (i 2 Nat.prime_two d).elim (Ne.symm (not_two h))
      (show ¬Classes 2 by unfold Classes;decide)
    omega
  have g {z : ℤ} (q : IsCoprime z w) (u : CubeMod (p:ℤ) z) : CubeMod w z := by
    obtain ⟨l,t⟩ := (supported h e _ i).2 z
      (Int.isCoprime_iff_nat_coprime.mpr (by rw [Int.natAbs_natCast];exact Int.isCoprime_iff_nat_coprime.mp q)) u 1
    rw [pow_one] at t
    exact ⟨l,Int.modEq_of_dvd (Int.natAbs_dvd.mp t)⟩
  obtain ⟨j,-,l⟩ := a.coprime f
  exact ⟨a,f,g (j.of_isCoprime_of_dvd_left (dvd_pow_self _ (by decide))) b,
    g (l.of_isCoprime_of_dvd_left ⟨-(x+2*y),by unfold C;ring⟩) c⟩

theorem switched (h : p=3*k+1) (e : r^2=6) (i : ∃ v : ZMod p, v^3=2*(r+2))
    (d : Switch k r u v) (f : Switch k r s t) (l : (p:ℤ)∣m)
    (b : IsCoprime (3*m) (N u v)) (c : IsCoprime (3*(m*N u v)) (N s t))
    (a : Allowed p w.natAbs) (z : w=m*N u v*N s t) (j : w%9=4) : Seed w := by
  have g : (m:ZMod 3)=1 := by
    have x : (w:ZMod 3)=1 := by
      rw [←Int.cast_one,ZMod.intCast_eq_intCast_iff']
      norm_num
      omega
    rw [z] at x
    unfold N at x
    push_cast at x
    exact (show ∀ m u v s t : ZMod 3, m*(u^2-6*v^2)*(s^2-6*t^2)=1 → m=1
      by decide +kernel) m u v s t x
  obtain ⟨q,y⟩ := (supported h e _ a).1
  have v : m∣w := ⟨N u v*N s t,by linear_combination z⟩
  obtain ⟨x,y,q⟩ := primitive g (dvd_trans v (Int.natAbs_dvd.mp y))
  obtain ⟨X,Y,A,B,C⟩ := patch q l h e i d f b c
  rw [←z] at A
  exact (extend h e a A B C).seed j

#check switched
#print axioms primitive
#print axioms switched

end Switch

section Grid

def Chosen (p : ℕ) : Prop :=
  ∃ hp : p.Prime, ∃ k : ℕ, p=3*k+1 ∧ ∃ r : ZMod p, r^2=6 ∧
    (∃ z : ZMod p, z^3=2*(r+2)) ∧ @Switch p ⟨hp⟩ k r 1 2 ∧ @Switch p ⟨hp⟩ k r 5 3

local instance prime211 : Fact (Nat.Prime 211) := ⟨by norm_num⟩

theorem example211 : Chosen 211 :=
  ⟨prime211.out,70,by decide,46,by decide,⟨9,by decide⟩,
    ⟨⟨1,0,by decide⟩,by decide,by decide,by decide +kernel⟩,
    ⟨⟨-1,2,by decide⟩,by decide,by decide,by decide +kernel⟩⟩

variable {p : ℕ} {w m n : ℤ}

theorem class667 : Supports 667 := by
  intro q h d
  rw [show (667:ℕ)=23*29 by decide] at d
  rcases h.dvd_mul.mp d with i|i
  · rw [(Nat.prime_dvd_prime_iff_eq h (by norm_num : Nat.Prime 23)).mp i]
    unfold Classes;decide
  rw [(Nat.prime_dvd_prime_iff_eq h (by norm_num : Nat.Prime 29)).mp i]
  unfold Classes;decide

theorem Chosen.seed (h : Chosen p) (g : (p:ℤ)∣m) (b : IsCoprime m 667)
    (a : Allowed p m.natAbs) (j : m%9=4) : Seed (667*m) := by
  obtain ⟨hp,k,e,r,z,i,d,f⟩ := h
  have : Fact p.Prime := ⟨hp⟩
  have u : N 1 2= -23 := by decide
  have v : N 5 3= -29 := by decide
  have B : IsCoprime (3*m) (N 1 2) := by
    rw [u]
    exact ((show IsCoprime (3:ℤ) 23 from ⟨8,-1,by decide⟩).mul_left
      (b.of_isCoprime_of_dvd_right (by decide))).neg_right
  have C : IsCoprime (3*(m*N 1 2)) (N 5 3) := by
    rw [u,v]
    exact ((show IsCoprime (3:ℤ) 29 from ⟨10,-1,by decide⟩).mul_left
      ((b.of_isCoprime_of_dvd_right (by decide)).mul_left ⟨5,4,by decide⟩)).neg_right
  have t : Allowed p (667*m).natAbs := by
    intro q l g
    rw [Int.natAbs_mul] at g
    rcases l.dvd_mul.mp g with b|b
    · exact .inr (class667 q l b)
    exact a q l b
  exact switched e z i d f g B C t (by rw [u,v];ring) (by omega)

theorem Chosen.grid (h : Chosen p) (g : (p:ℤ)∣m) (b : IsCoprime m 667)
    (a : Allowed p m.natAbs) (j : m%9=4) (e : n=2001*m ∨ n= -(2001*m)) :
    Grid n (Full (3*n)) ∧ ∀ bad : Finset ℚ,
      Grid n (fun a b c d => Full (3*n) a b c d ∧ Free bad a c) :=
  (h.seed g b a j).grid (by omega) (by omega)

#check Chosen.grid
#print axioms example211
#print axioms Chosen.seed
#print axioms Chosen.grid

end Grid

end Tune

end ThreeCubesResearch.Bridge
