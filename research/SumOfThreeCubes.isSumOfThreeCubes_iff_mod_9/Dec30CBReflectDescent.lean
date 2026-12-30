import Dec30NXTorPrimitive

/-! Two integral reflections reduce every primitive row with nonzero integral A/D. -/

noncomputable section
namespace ThreeCubesResearch.Bridge.Reflect

open NX.Toric
open scoped Classical

set_option maxHeartbeats 2500000

section Base

structure Entry (n k a b c : ℤ) : Prop where
  level : a+b+c=n
  conic : a^2=k^3*b*c
  prim : Primitive a b c

variable {n k a b c d : ℤ}

theorem of_row (p : Row n a b c d) (i : Primitive a b c) (v : d≠0) (e : a=k*d) :
    Entry n k a b c := by
  refine ⟨p.level,?_,i⟩
  have j : k*b*c=d^2 := by apply mul_right_cancel₀ v;linear_combination p.cube-b*c*e
  linear_combination (a+k*d)*e-k^2*j

theorem Entry.swap (p : Entry n k a b c) : Entry n k a c b :=
  ⟨by linear_combination p.level,by linear_combination p.conic,by
    obtain ⟨u,v,w,j⟩ := p.prim
    exact ⟨u,w,v,by linear_combination j⟩⟩

theorem Entry.flip (p : Entry n k a b c) :
    Entry n k (-a-k^3*b) b (c+2*a+k^3*b) := by
  refine ⟨by linear_combination p.level,by linear_combination p.conic,?_⟩
  obtain ⟨u,v,w,j⟩ := p.prim
  exact ⟨2*w-u,v+(w-u)*k^3,w,by linear_combination j⟩

theorem Entry.product (p : Entry n k a b c) :
    (c+2*a+k^3*b)*c=(n-b)^2 := by
  rw [←p.level]
  linear_combination -p.conic

theorem Entry.cop (p : Entry n k a b c) : IsCoprime b c := by
  obtain ⟨u,v,w,j⟩ := p.prim
  refine ⟨v*(1+u*a)+u^2*k^3*c,w*(1+u*a),?_⟩
  linear_combination (1+u*a)*j-u^2*p.conic

theorem Entry.unit (p : Entry n k a b c) : IsCoprime b n := by
  obtain ⟨u,v,j⟩ := p.cop.pow_right (n:=2)
  refine ⟨u-v*(b+2*c-k^3*c),v*(n-2*a),?_⟩
  linear_combination j-v*p.conic-v*(n-a+b+c)*p.level

theorem Entry.ne (p : Entry n k a b c) (v : |n|≠1) : b≠0 := by
  intro e
  obtain ⟨u,w,j⟩ := p.unit
  have q : n∣1 := ⟨w,by rw [e] at j;linear_combination -j⟩
  rcases Int.isUnit_iff.mp (isUnit_of_dvd_one q) with l|l <;> rw [l] at v <;> norm_num at v

theorem Entry.an (p : Entry n k a b c) (v : |n|≠1) (i : k≠0) : a≠0 := by
  intro t
  have j := p.conic
  rw [t,zero_pow (by decide : (2:ℕ)≠0)] at j
  exact mul_ne_zero (mul_ne_zero (pow_ne_zero _ i) (p.ne v)) (p.swap.ne v) j.symm

#print axioms of_row
#print axioms Entry.flip
#print axioms Entry.unit

end Base

section Reduce

variable {n k a b c : ℤ}

structure Box (n k a b c : ℤ) : Prop extends Entry n k a b c where
  ordered : |b|≤|c|
  minimal : |c|≤|n|+|b|

theorem reduce {P : ℤ → ℤ → Prop} (s : ∀ b c, P b c → P c b)
    (f : ∀ a b c, Entry n k a b c → P b c → P b (c+2*a+k^3*b))
    (p : Entry n k a b c) (q : P b c) :
    ∃ A B C, Box n k A B C ∧ P B C := by
  let U (m : ℕ) := ∃ a b c, Entry n k a b c ∧ P b c ∧ |b|+|c|=m
  have i : ∃ m, U m := ⟨b.natAbs+c.natAbs,_,_,_,p,q,by simp⟩
  obtain ⟨a,b,c,g,t,j⟩ := Nat.find_spec i
  have h : ∃ a b c, Entry n k a b c ∧ P b c ∧ |b|+|c|=Nat.find i ∧ |b|≤|c| := by
    rcases le_total |b| |c| with l|l
    · exact ⟨a,b,c,g,t,j,l⟩
    exact ⟨_,_,_,g.swap,s b c t,by omega,l⟩
  obtain ⟨A,B,C,e,r,l,w⟩ := h
  have y := Nat.find_min' i (m:=B.natAbs+(C+2*A+k^3*B).natAbs)
    ⟨_,_,_,e.flip,f _ _ _ e r,by simp⟩
  refine ⟨_,_,_,⟨e,w,?_⟩,r⟩
  have u := congrArg abs e.product
  rw [abs_mul,abs_pow] at u
  have o : |C|≤|C+2*A+k^3*B| := by
    have k0 := (show (Nat.find i:ℤ)≤(B.natAbs:ℤ)+((C+2*A+k^3*B).natAbs:ℤ) by exact_mod_cast y)
    rw [Int.natCast_natAbs,Int.natCast_natAbs] at k0
    omega
  have z := mul_le_mul_of_nonneg_right o (abs_nonneg C)
  apply le_trans _ (abs_sub n B)
  nlinarith [abs_nonneg (n-B)]

theorem Box.bounds (g : Box n k a b c) (i : k≠0) :
    |a|≤8*|n| ∧ |b|≤3*|n| ∧ |c|≤4*|n| := by
  have r := g.ordered
  have s := g.minimal
  have t := g.level
  have l := congrArg abs g.conic
  rw [abs_pow,abs_mul,abs_mul,abs_pow] at l
  have x := abs_sub n b
  have y : |a|≤|n|+|b|+|c| := by rw [show a=n-b-c by omega]; exact (abs_sub _ _).trans (by omega)
  suffices |b|≤3*|n| by omega
  by_cases h : k=1
  · have u := g.conic
    rw [h,one_pow,one_mul] at u
    have p : |b|≤|a| := by
      rw [h,abs_one,one_pow,one_mul] at l
      nlinarith [abs_nonneg a,mul_le_mul_of_nonneg_left r (abs_nonneg b)]
    have q : 2*|a|≤|b+c| := by
      nlinarith [sq_abs a,sq_abs (b+c),sq_nonneg (b-c),abs_nonneg (b+c)]
    rw [show b+c=n-a by omega] at q
    have := abs_sub n a
    omega
  by_cases gk : k= -1
  · have u := g.conic
    rw [gk] at u
    rw [gk,abs_neg,abs_one,one_pow,one_mul] at l
    have p : |b|≤|a| := by
      nlinarith [abs_nonneg a,mul_le_mul_of_nonneg_left r (abs_nonneg b)]
    have q : |b+c|=|c|-|b| := by
      have eq : |b+c|^2=(|c|-|b|)^2 := by
        rw [sq_abs]
        nlinarith [sq_abs a,sq_abs b,sq_abs c]
      nlinarith [abs_nonneg (b+c)]
    have v := abs_sub n (b+c)
    rw [show n-(b+c)=a by omega] at v
    omega
  have p : 8≤|k|^3 := by
    have z : 2≤|k| := by rw [←Int.natCast_natAbs];omega
    exact (show (8:ℤ)=2^3 by decide).le.trans (pow_le_pow_left₀ (by decide) z _)
  have u : 8*|b|^2≤|a|^2 := by
    rw [l,sq,←mul_assoc]
    exact mul_le_mul (mul_le_mul_of_nonneg_right p (abs_nonneg b)) r
      (abs_nonneg b) (by positivity)
  have q : 8*|b|≤3*|a| := by nlinarith [abs_nonneg a]
  omega

#print axioms reduce
#print axioms Box.bounds

end Reduce

section Parts

variable {a b c k n : ℕ}

theorem squares {x y z : ℕ} (i : Squarefree x) (j : Squarefree y)
    (e : z^2=x*y) : x=y := by
  have u : z*z∣x*y := by rw [←sq,e]
  have p : x∣z := (i.dvd_pow_iff_dvd (by decide : 2≠0)).mp (by rw [e];exact dvd_mul_right _ _)
  have q : y∣z := (j.dvd_pow_iff_dvd (by decide : 2≠0)).mp (by rw [e];exact dvd_mul_left _ _)
  exact Nat.dvd_antisymm (p.trans (i.dvd_of_squarefree_of_mul_dvd_mul_right u))
    (q.trans (j.dvd_of_squarefree_of_mul_dvd_mul_left u))

theorem decompose (v : 0<k) (j : 0<b) (l : 0<c) (q : b.Coprime c)
    (e : a^2=k^3*b*c) :
    ∃ r s h x y : ℕ, 0<r ∧ 0<s ∧ 0<h ∧ 0<x ∧ 0<y ∧
      k=r*s*h^2 ∧ b=r*x^2 ∧ c=s*y^2 ∧ a=r^2*s^2*h^3*x*y := by
  obtain ⟨r,x,p,i,m,R⟩ := Nat.sq_mul_squarefree_of_pos j
  obtain ⟨s,y,t,g,u,S⟩ := Nat.sq_mul_squarefree_of_pos l
  obtain ⟨w,h,b₀,h₀,f,W⟩ := Nat.sq_mul_squarefree_of_pos v
  have C : r.Coprime s := q.coprime_dvd_left (show r∣b by rw [←m];exact dvd_mul_left _ _)
    |>.coprime_dvd_right (by rw [←u];exact dvd_mul_left _ _)
  let M := h^3*w*x*y
  have L : 0<M := by unfold M;positivity
  have E : a^2=M^2*(w*(r*s)) := by
    rw [e,←m,←u,←f]
    unfold M
    ring
  obtain ⟨z,y₀⟩ := (Nat.pow_dvd_pow_iff (by decide : 2≠0) (a:=M) (b:=a)).mp
    ⟨w*(r*s),E⟩
  rw [y₀,mul_pow] at E
  have r₀ := squares W ((Nat.squarefree_mul C).mpr ⟨R,S⟩)
    (Nat.eq_of_mul_eq_mul_left (pow_pos L 2) E)
  refine ⟨r,s,h,x,y,p,t,h₀,i,g,by rw [←f,r₀,mul_comm],by rw [←m,mul_comm],
    by rw [←u,mul_comm],?_⟩
  apply (Nat.pow_left_injective (by decide : 2≠0))
  dsimp only
  rw [e,←m,←u,←f,r₀]
  ring

/-- Indices are the squarefree coefficients of the two outer entries
and the square root left after removing them from the integral ratio. -/
abbrev Key := ℕ × ℕ × ℕ

def Site (I : Key) (n x y : ℕ) : Prop :=
  let r := I.1
  let s := I.2.1
  let h := I.2.2
  0<r ∧ 0<s ∧ 0<h ∧ 0<x ∧ 0<y ∧
  ∃ k a b c : ℤ, k≠0 ∧ Box (n:ℤ) k a b c ∧
    k.natAbs=r*s*h^2 ∧ b.natAbs=r*x^2 ∧ c.natAbs=s*y^2 ∧
    a.natAbs=r^2*s^2*h^3*x*y

def Slice (I : Key) (n : ℕ) := ∃ x y, Site I n x y

def Family (n : ℕ) : Prop :=
  ∃ k a b c : ℤ, k≠0 ∧ Entry (n:ℤ) k a b c

theorem partition (v : Family n) : ∃ I : Key, Slice I n := by
  by_cases t : n=1
  · subst n
    refine ⟨(1,1,1),1,1,by decide,by decide,by decide,by decide,by decide,1,-1,1,1,by decide,
      ⟨⟨by decide,by decide,⟨0,0,1,by decide⟩⟩,by decide,by decide⟩,by decide⟩
  have u : |(n:ℤ)|≠1 := by rw [Int.abs_natCast];omega
  obtain ⟨k,a,b,c,i,p⟩ := v
  obtain ⟨A,B,C,g,-⟩ := reduce (P:=fun _ _ => True) (fun _ _ h => h)
    (fun _ _ _ _ h => h) p trivial
  have f := congrArg Int.natAbs g.conic
  rw [Int.natAbs_pow,Int.natAbs_mul,Int.natAbs_mul,Int.natAbs_pow] at f
  obtain ⟨r,s,h,x,y,R,S,H,X,Y,l⟩ := decompose
    (Int.natAbs_pos.mpr (by omega : k≠0))
    (Int.natAbs_pos.mpr (g.ne u)) (Int.natAbs_pos.mpr (g.swap.ne u))
    (Int.isCoprime_iff_nat_coprime.mp g.cop) f
  exact ⟨(r,s,h),x,y,R,S,H,X,Y,k,A,B,C,i,g,l⟩

#print axioms decompose
#print axioms partition

end Parts

end ThreeCubesResearch.Bridge.Reflect
end
